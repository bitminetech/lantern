#!/usr/bin/env python3
"""Extract a single function's CodeImage + relocations from built objects into Lean.

Usage:
  python3 -I tests/runner/extract_fn_image.py --isa <x86_64|arm64|riscv64> --fn <name> [--write] [--check]

By default prints the generated Lean module to stdout. With `--write`, writes
`lean/Models/LanternModels/<NS>/<fn>Image.lean`. With `--check`, exits non-zero
if the existing file differs.
"""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac  # noqa: E402
import proof_registration as reg_mod  # noqa: E402


def extract_function(build_dir, isa, fn_name, source_override=None):
    """Extract normalized `(source, variants)` for `fn_name` on `isa`."""
    detected_src, forks, oses = ac.find_function_source(build_dir, isa, fn_name)
    source = source_override or detected_src
    if source == "fork" and detected_src != "fork":
        forks = [fk for fk in ac.FORKS if fn_name in ac.parse_object(
            ac.object_path(build_dir, "linux", isa, "mainnet", "fork", fk).read_bytes(), "linux", isa
        ).functions]
        ac.require(forks, f"{fn_name}: not found in any fork object")
    elif source in ("common", "app"):
        forks = [None]
        oses = list(ac.OSES[isa])

    presets = ("mainnet",) if source == "entry" else ac.PRESETS
    variants = []

    if source in ("common", "app", "fork"):
        for preset in presets:
            for fk in forks:
                # On x86_64 and arm64, inspect Windows COFF first (when available) so local
                # calls resolved inline on Linux/macOS are cross-checked and normalized identically.
                os_order = [o for o in ("windows", "linux", "macos") if o in oses]
                ref_slice = None
                for os_n in os_order:
                    obj_p = ac.object_path(build_dir, os_n, isa, preset, source, fk)
                    ac.require(obj_p.is_file(), f"missing built object: {obj_p}")
                    obj = ac.parse_object(obj_p.read_bytes(), os_n, isa)
                    if ref_slice is None:
                        # Get exact instruction length from Linux ELF if available (COFF may have trailing NOPs).
                        if os_n != "linux" and "linux" in oses:
                            linux_obj = ac.parse_object(
                                ac.object_path(build_dir, "linux", isa, preset, source, fk).read_bytes(),
                                "linux",
                                isa,
                            )
                            exp_len = linux_obj.functions[fn_name].size
                        else:
                            exp_len = None
                        ref_slice = ac.normalize_slice(obj, fn_name, expected_len=exp_len)
                        if isa == "riscv64":
                            ac.check_riscv_instruction_boundaries(ref_slice.bytes)
                    else:
                        other_slice = ac.normalize_slice(
                            obj,
                            fn_name,
                            ref_reloc_offsets=ref_slice.relocations,
                            expected_len=len(ref_slice.bytes),
                        )
                        ac.require(
                            other_slice.bytes == ref_slice.bytes,
                            f"{fn_name} ({preset}, {fk}): {os_n} bytes differ from {os_order[0]}",
                        )
                        ac.require(
                            other_slice.relocations == ref_slice.relocations,
                            f"{fn_name} ({preset}, {fk}): {os_n} relocations differ from {os_order[0]}",
                        )
                variants.append((None, preset, fk, ref_slice))
    else:
        for os_n in oses:
            for preset in presets:
                obj_p = ac.object_path(build_dir, os_n, isa, preset, source, None)
                ac.require(obj_p.is_file(), f"missing built object: {obj_p}")
                obj = ac.parse_object(obj_p.read_bytes(), os_n, isa)
                nslice = ac.normalize_slice(obj, fn_name)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(nslice.bytes)
                variants.append((os_n, preset, None, nslice))

    return source, variants


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isa", required=True, choices=reg_mod.ISAS)
    parser.add_argument("--fn", required=True, help="function symbol name (e.g. lantern_zero)")
    parser.add_argument("--source", choices=("common", "app", "fork", "shell", "entry"))
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--write", action="store_true", help="write Lean image module under lean/Models/LanternModels/")
    parser.add_argument("--check", action="store_true", help="check existing Lean image module matches")
    args = parser.parse_args(argv)

    source, variants = extract_function(args.build, args.isa, args.fn, args.source)
    rendered = ac.render_lean_image(args.isa, args.fn, source, variants)
    out_path = ac.lean_image_path(ac.ROOT, args.isa, args.fn)

    if args.check:
        if not out_path.is_file() or out_path.read_text(encoding="utf-8") != rendered:
            sys.exit(f"stale or missing Lean image: {out_path.relative_to(ac.ROOT)}")
        print(f"OK {out_path.relative_to(ac.ROOT)}")
        return 0
    if args.write:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        print(f"wrote {out_path.relative_to(ac.ROOT)}")
        return 0
    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
