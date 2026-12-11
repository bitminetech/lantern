#!/usr/bin/env python3
"""Tests for built-code artifact binding, Lean image extraction, and check_proofs --function.

Usage:
  python3 -I tests/runner/test_artifact_checks.py [--build BUILD_DIR]
"""

import argparse
import io
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac  # noqa: E402
import check_proofs as cp  # noqa: E402
import extract_fn_image as extract  # noqa: E402
import proof_registration as reg_mod  # noqa: E402


def _make_ar(members):
    """Build a standard GNU ar archive in memory."""
    buf = bytearray(b"!<arch>\n")
    for name, body in members:
        hdr = f"{name + '/':<16}{'0':<12}{'0':<6}{'0':<6}{'100644':<8}{len(body):<10}`\n".encode("ascii")
        buf += hdr
        buf += body
        if len(body) % 2:
            buf += b"\n"
    return bytes(buf)


def test_archive_parsing():
    raw = _make_ar([("common.o", b"\x7fELFabc"), ("gloas.o", b"\x7fELF1234")])
    parsed = ac.parse_archive(raw)
    assert parsed == {"common.o": b"\x7fELFabc", "gloas.o": b"\x7fELF1234"}, parsed

    # Also test BSD `#1/<len>` long member names (macOS darwin archive format)
    name = b"very_long_object_name.o\x00"
    payload = b"ABCD"
    size = len(name) + len(payload)
    bsd_hdr = f"{'#1/' + str(len(name)):<16}{'0':<12}{'0':<6}{'0':<6}{'100644':<8}{size:<10}`\n".encode("ascii")
    bsd_ar = b"!<arch>\n" + bsd_hdr + name + payload
    parsed_bsd = ac.parse_archive(bsd_ar)
    assert parsed_bsd == {"very_long_object_name.o": payload}, parsed_bsd
    print("PASS archive parsing (GNU + BSD/macOS)")


def test_lean_image_roundtrip():
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        for isa, relocs in (
            ("x86_64", [(0x9, "lantern_api_dec", "rel32")]),
            ("arm64", [(0xC, "lantern_api_dec", "call"), (0x18, "api_nines", "adrp")]),
            ("riscv64", [(0x6, "lantern_api_dec", "R_RISCV_CALL_PLT")]),
        ):
            data = b"\x01\x02\x03\x04\x05\x06\x07\x08"
            nslice = ac.NormalizedSlice(bytes=data, relocations=relocs, span=len(data))
            rendered = ac.render_lean_image(
                isa,
                "lantern_test_fn",
                "common",
                [(None, "mainnet", None, nslice), (None, "minimal", None, nslice)],
            )
            p = tmp_path / f"{isa}.lean"
            p.write_text(rendered, encoding="utf-8")
            fn_name, source, bytes_map, relocs_map, variants = ac.parse_lean_image(p, isa)
            assert fn_name == "lantern_test_fn"
            assert source == "common"
            assert bytes_map == {0: data}
            assert relocs_map == {0: relocs}
            assert variants == [(None, "mainnet", None, 0), (None, "minimal", None, 0)]

        # Also test OS-differentiated variant roundtrip (e.g., ELF rel8 vs COFF/Mach-O rel32)
        linux_slice = ac.NormalizedSlice(bytes=b"\x48\x83\xc7\x30\xeb\xea", relocations=[], span=6)
        win_mac_slice = ac.NormalizedSlice(
            bytes=b"\x48\x83\xc7\x30\xe9\x00\x00\x00\x00",
            relocations=[(0x5, "lantern_is_compounding_withdrawal_credential", "rel32")],
            span=9,
        )
        rendered_os = ac.render_lean_image(
            "x86_64",
            "lantern_test_relaxed_fn",
            "fork",
            [
                ("linux", "mainnet", "electra", linux_slice),
                ("windows", "mainnet", "electra", win_mac_slice),
                ("macos", "mainnet", "electra", win_mac_slice),
            ],
        )
        p_os = tmp_path / "x86_64_relaxed.lean"
        p_os.write_text(rendered_os, encoding="utf-8")
        fn_name, source, bytes_map, relocs_map, variants = ac.parse_lean_image(p_os, "x86_64")
        assert fn_name == "lantern_test_relaxed_fn"
        assert source == "fork"
        assert bytes_map == {0: linux_slice.bytes, 1: win_mac_slice.bytes}
        assert relocs_map == {0: [], 1: win_mac_slice.relocations}
        assert variants == [
            ("linux", "mainnet", "electra", 0),
            ("windows", "mainnet", "electra", 1),
            ("macos", "mainnet", "electra", 1),
        ]
    print("PASS Lean CodeImage render/parse roundtrip (x86_64, arm64, riscv64 + OS-differentiated)")


def test_check_proofs_unknown_function_rejected():
    res = subprocess.run(
        [sys.executable, "-I", "tests/runner/check_proofs.py", "check", "--function", "lantern_nonexistent_fn"],
        cwd=ac.ROOT,
        text=True,
        capture_output=True,
    )
    assert res.returncode != 0, "expected non-zero exit for unregistered --function"
    assert "not registered" in res.stderr or "not registered" in res.stdout
    print("PASS check_proofs --function rejects unregistered function")


def test_needed_external_callees():
    ext = {"crypto_sha256": {"theorem": "t"}}
    calls = {
        "lantern_leaf": set(),
        "lantern_caller_internal": {"lantern_leaf"},
        "lantern_hasher": {"crypto_sha256", "lantern_leaf"},
    }
    assert cp.needed_external_callees(ext, calls, {"lantern_leaf": {}}, None) == {"crypto_sha256"}
    assert cp.needed_external_callees(ext, calls, {"lantern_leaf": {}}, {"lantern_leaf"}) == set()
    assert cp.needed_external_callees(ext, calls, {"lantern_caller_internal": {}}, {"lantern_caller_internal"}) == set()
    assert cp.needed_external_callees(ext, calls, {"lantern_hasher": {}}, {"lantern_hasher"}) == {"crypto_sha256"}
    assert cp.needed_external_callees(ext, calls, {"lantern_leaf": {}, "lantern_hasher": {}}, {"lantern_leaf", "lantern_hasher"}) == {"crypto_sha256"}
    assert cp.needed_external_callees({}, calls, {"lantern_hasher": {}}, None) == set()
    print("PASS needed_external_callees filtering")


def test_built_targets(build_dir):
    # Verify all 3 checkers pass cleanly when 0 functions are registered.
    for isa in reg_mod.ISAS:
        rep = ac.verify_isa_artifacts(isa, build_dir=build_dir)
        assert rep["checked_targets"] == list(reg_mod.TARGETS[isa]), rep

    # Verify extraction + negative mismatch detection on real built objects across all 3 ISAs.
    samples = [
        ("x86_64", "lantern_zero"),
        ("x86_64", "lantern_compute_epoch_at_slot"),
        ("x86_64", "lantern_compute_shuffled_index"),
        ("x86_64", "lantern_api_wei"),
        ("x86_64", "lantern_has_compounding_withdrawal_credential"),
        ("x86_64", "lantern_checkpoint_block"),
        ("x86_64", "lantern_get_domain"),
        ("arm64", "lantern_zero"),
        ("arm64", "lantern_compute_epoch_at_slot"),
        ("arm64", "lantern_compute_shuffled_index"),
        ("riscv64", "lantern_zero"),
        ("riscv64", "lantern_compute_shuffled_index"),
    ]
    for isa, fn in samples:
        src, variants = extract.extract_function(build_dir, isa, fn)
        assert src in ("common", "fork"), (isa, fn, src)
        assert len(variants) >= 2

    # Negative tests in a temporary root (with symlinked `build` + `docs`):
    with tempfile.TemporaryDirectory() as tmp:
        tmp_root = Path(tmp)
        (tmp_root / "build").symlink_to(build_dir.resolve())
        (tmp_root / "docs").symlink_to((ac.ROOT / "docs").resolve())
        (tmp_root / "lean/Models/LanternModels/X86_64").mkdir(parents=True)
        (tmp_root / "lean/Proofs/LanternProofs/X86_64/lantern_zero").mkdir(parents=True)

        scope = json.loads((ac.ROOT / "lean/verification-scope.json").read_text(encoding="utf-8"))
        scope["equal"]["functions"] = {
            "lantern_zero": {
                "contract": "Lantern.Reference.Zero",
                "x86_64": {
                    "theorem": "Lantern.X86_64.lantern_zero.equal",
                    "step_bound": "Lantern.Proofs.X86_64.lantern_zero.steps",
                    "machine": "Lantern.Proofs.X86_64.lantern_zero.machine",
                    "public_trace": "Lantern.Proofs.X86_64.lantern_zero.publicTrace",
                    "modules": ["LanternProofs.X86_64.lantern_zero.Equal"],
                },
            }
        }
        (tmp_root / "lean/verification-scope.json").write_text(json.dumps(scope), encoding="utf-8")

        src, variants = extract.extract_function(build_dir, "x86_64", "lantern_zero")
        img_text = ac.render_lean_image("x86_64", "lantern_zero", src, variants)
        img_path = tmp_root / "lean/Models/LanternModels/X86_64/lantern_zeroImage.lean"
        img_path.write_text(img_text, encoding="utf-8")
        eq_path = tmp_root / "lean/Proofs/LanternProofs/X86_64/lantern_zero/Equal.lean"

        # 1. Missing transitive import of LanternModels.X86_64.lantern_zeroImage must fail
        eq_path.write_text("-- empty\n", encoding="utf-8")
        try:
            ac.verify_isa_artifacts("x86_64", build_dir=tmp_root / "build", root=tmp_root)
            raise AssertionError("expected missing image import failure")
        except ac.ArtifactError as exc:
            assert "do not transitively import" in str(exc), exc

        # 2. Valid import + valid image must pass across all 3 OSes x 2 presets
        eq_path.write_text("import LanternModels.X86_64.lantern_zeroImage\n", encoding="utf-8")
        rep = ac.verify_isa_artifacts("x86_64", build_dir=tmp_root / "build", root=tmp_root)
        assert rep["functions"] == 1 and rep["checked_targets"] == ["linux-x86_64", "windows-x86_64", "macos-x86_64"], rep

        # 3. Single flipped byte in Image must fail
        tampered = img_text.replace("0x48,", "0x49,", 1)
        assert tampered != img_text
        img_path.write_text(tampered, encoding="utf-8")
        try:
            ac.verify_isa_artifacts("x86_64", build_dir=tmp_root / "build", root=tmp_root)
            raise AssertionError("expected byte mismatch failure")
        except ac.ArtifactError as exc:
            assert "object bytes differ" in str(exc), exc

        # 4. Cross-OS x86_64 local-jump relaxation: lantern_has_compounding_withdrawal_credential
        #    (Linux ELF 2-byte `eb ea` vs Windows COFF / macOS Mach-O 5-byte `e9 00000000`)
        (tmp_root / "lean/Proofs/LanternProofs/X86_64/lantern_has_compounding_withdrawal_credential").mkdir(parents=True)
        scope2 = json.loads((ac.ROOT / "lean/verification-scope.json").read_text(encoding="utf-8"))
        scope2["equal"]["functions"] = {
            "lantern_has_compounding_withdrawal_credential": {
                "contract": "Lantern.Reference.HasCompoundingWithdrawalCredential",
                "x86_64": {
                    "theorem": "Lantern.X86_64.lantern_has_compounding_withdrawal_credential.equal",
                    "step_bound": "Lantern.X86_64.lantern_has_compounding_withdrawal_credential.stepBound",
                    "machine": "Lantern.X86_64.lantern_has_compounding_withdrawal_credential.machine",
                    "public_trace": "Lantern.X86_64.lantern_has_compounding_withdrawal_credential.publicTrace",
                    "modules": ["LanternProofs.X86_64.lantern_has_compounding_withdrawal_credential.Equal"],
                },
            }
        }
        (tmp_root / "lean/verification-scope.json").write_text(json.dumps(scope2), encoding="utf-8")

        c_src, c_vars = extract.extract_function(build_dir, "x86_64", "lantern_has_compounding_withdrawal_credential")
        assert c_src == "fork", c_src
        c_text = ac.render_lean_image("x86_64", "lantern_has_compounding_withdrawal_credential", c_src, c_vars)
        c_img = tmp_root / "lean/Models/LanternModels/X86_64/lantern_has_compounding_withdrawal_credentialImage.lean"
        c_img.write_text(c_text, encoding="utf-8")
        c_eq = tmp_root / "lean/Proofs/LanternProofs/X86_64/lantern_has_compounding_withdrawal_credential/Equal.lean"
        c_eq.write_text("import LanternModels.X86_64.lantern_has_compounding_withdrawal_credentialImage\n", encoding="utf-8")

        _, _, c_bytes, c_relocs, c_parsed_vars = ac.parse_lean_image(c_img, "x86_64")
        assert len(c_bytes) == 2 and len(c_bytes[0]) == 6 and len(c_bytes[1]) == 9, (c_bytes, c_relocs)
        assert c_relocs[0] == [] and c_relocs[1] == [(0x5, "lantern_is_compounding_withdrawal_credential", "rel32")]
        assert any(o == "linux" and idx == 0 for o, _, _, idx in c_parsed_vars)
        assert any(o == "windows" and idx == 1 for o, _, _, idx in c_parsed_vars)
        assert any(o == "macos" and idx == 1 for o, _, _, idx in c_parsed_vars)

        rep2 = ac.verify_isa_artifacts(
            "x86_64",
            build_dir=tmp_root / "build",
            only_fn="lantern_has_compounding_withdrawal_credential",
            root=tmp_root,
        )
        assert rep2["functions"] == 1 and rep2["records"][0]["unique_images"] == 2, rep2

        # Tampering Linux's rel8 offset (`0xea` -> `0xeb`) must fail
        tampered_linux = c_text.replace("0xeb, 0xea", "0xeb, 0xeb", 1)
        assert tampered_linux != c_text
        c_img.write_text(tampered_linux, encoding="utf-8")
        try:
            ac.verify_isa_artifacts(
                "x86_64",
                build_dir=tmp_root / "build",
                only_fn="lantern_has_compounding_withdrawal_credential",
                root=tmp_root,
            )
            raise AssertionError("expected Linux rel8 byte mismatch failure")
        except ac.ArtifactError as exc:
            assert "object bytes differ" in str(exc), exc

        # Tampering Windows/macOS's rel32 target must fail
        c_img.write_text(
            c_text.replace("lantern_is_compounding_withdrawal_credential", "lantern_zero"),
            encoding="utf-8",
        )
        try:
            ac.verify_isa_artifacts(
                "x86_64",
                build_dir=tmp_root / "build",
                only_fn="lantern_has_compounding_withdrawal_credential",
                root=tmp_root,
            )
            raise AssertionError("expected Windows/macOS relocation mismatch failure")
        except ac.ArtifactError as exc:
            assert "relocations differ" in str(exc), exc

    print(f"PASS built-object verification, extraction & negative checks ({len(samples)} cross-target samples)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="optional prebuilt objects dir to verify against")
    args = parser.parse_args()

    test_archive_parsing()
    test_lean_image_roundtrip()
    test_check_proofs_unknown_function_rejected()
    test_needed_external_callees()
    if args.build is not None:
        test_built_targets(args.build)
    elif (ac.ROOT / "build/linux-x86_64/mainnet/gloas.o").is_file():
        test_built_targets(ac.ROOT / "build")


if __name__ == "__main__":
    main()
