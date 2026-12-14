#!/usr/bin/env python3
"""Generate starter `Equal.lean` proof scaffolds from extracted `<fn>Image.lean` models.

Usage:
  python3 -I tests/runner/scaffold_proof.py --fn <fn> --ref <RefModule> [--isa x86_64|arm64|riscv64] [--write] [--force]

Reads `lean/Models/LanternModels/{X86_64,ARM64,RISCV64}/<fn>Image.lean` when present,
or falls back to in-memory extraction via `extract_fn_image.py` from `build/` (without
writing any files). Prints starter `Equal.lean` scaffolds to stdout by default, or
writes `lean/Proofs/LanternProofs/{X86_64,ARM64,RISCV64}/<fn>/Equal.lean` with `--write`.
"""

import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac  # noqa: E402
import extract_fn_image as ext_mod  # noqa: E402
import proof_registration as reg_mod  # noqa: E402

ROOT = reg_mod.ROOT


def _strip_ref_prefix(ref_mod):
    if ref_mod.startswith("LanternReference."):
        return ref_mod[len("LanternReference.") :]
    if ref_mod.startswith("Lantern.Reference."):
        return ref_mod[len("Lantern.Reference.") :]
    return ref_mod


def _parse_image_lean(path, isa):
    text = path.read_text(encoding="utf-8")
    m_src = re.search(r'def objectSource : String := "([^"]+)"', text)
    source = m_src.group(1) if m_src else "common"

    bytes_map = {}
    for m in re.finditer(r"def bytes(\d+) : ByteArray := ByteArray\.mk #\[(.*?)\]", text, re.S):
        idx = int(m.group(1))
        vals = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", m.group(2))]
        bytes_map[idx] = vals

    words_map = {}
    for m in re.finditer(r"def words(\d+) : Array \(BitVec 32\) := #\[(.*?)\]", text, re.S):
        idx = int(m.group(1))
        vals = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
        words_map[idx] = vals

    relocs_map = {}
    for m in re.finditer(r"def relocations(\d+) : List Relocation := \[(.*?)\]", text, re.S):
        idx = int(m.group(1))
        relocs = []
        for rm in re.finditer(r'⟨0x([0-9a-fA-F]+),\s*"([^"]+)",\s*"([^"]+)"⟩', m.group(2)):
            relocs.append((int(rm.group(1), 16), rm.group(2), rm.group(3)))
        relocs_map[idx] = relocs

    variants = []
    m_var = re.search(r"def variants : List Variant := \[(.*?)\]", text, re.S)
    if m_var:
        for vm in re.finditer(r"⟨([^,]+),\s*\.([^,]+),\s*([^,]+),\s*(\d+)⟩", m_var.group(1)):
            variants.append((vm.group(1).strip(), vm.group(2).strip(), vm.group(3).strip(), int(vm.group(4))))

    images = []
    for idx in sorted(bytes_map):
        images.append(
            {
                "idx": idx,
                "bytes": bytes_map[idx],
                "words": words_map.get(idx, []),
                "relocations": relocs_map.get(idx, []),
            }
        )
    return {"source": source, "images": images, "variants": variants}


def _load_image_info(build_dir, isa, fn_name):
    img_path = ac.lean_image_path(ROOT, isa, fn_name)
    if img_path.is_file():
        return _parse_image_lean(img_path, isa), True

    source, raw_variants = ext_mod.extract_function(build_dir, isa, fn_name)
    images = []
    key_to_idx = {}
    variants = []
    for os_n, preset, fk, nslice in raw_variants:
        key = (nslice.bytes, tuple(nslice.relocations))
        if key not in key_to_idx:
            idx = len(images)
            key_to_idx[key] = idx
            b_list = list(nslice.bytes)
            words = []
            if isa == "arm64":
                words = [int.from_bytes(nslice.bytes[i : i + 4], "little") for i in range(0, len(nslice.bytes), 4)]
            images.append({"idx": idx, "bytes": b_list, "words": words, "relocations": list(nslice.relocations)})
        idx = key_to_idx[key]
        os_str = "none" if os_n is None else f"some .{os_n}"
        fk_str = "none" if fk is None else f"some .{fk}"
        variants.append((os_str, preset, fk_str, idx))
    return {"source": source, "images": images, "variants": variants}, False


def _variant_summary(info):
    n_img = len(info["images"])
    n_var = len(info["variants"])
    presets = sorted({v[1] for v in info["variants"]})
    return n_img, n_var, presets


def _render_x86_64(fn_name, ref_mod, info):
    n_img, n_var, presets = _variant_summary(info)
    img0 = info["images"][0]
    b0_len = len(img0["bytes"])
    relocs0 = img0["relocations"]

    if n_img == 1:
        img_defs = (
            "def HasImage (e : Env) : Prop :=\n"
            "  e.textSize = bytes0.size ∧\n"
            "  e.fetch = fetchAt bytes0 instrAt e.base ∧\n"
            "  e.loaded = bytesLoaded bytes0 e.base ∧\n"
            "  e.entryOffset = 0 ∧\n"
            "  e.valid = True\n\n"
            "def fixEnv (e : Env) : Prop :=\n"
            "  HasImage e\n"
        )
        nv_bytes = "bytes0"
        nv_load = "mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)"
    else:
        img_defs = (
            "def variantBytes : Variant → ByteArray\n"
            + "".join(
                f"  | ⟨{os_s}, .{pr}, {fk_s}, _⟩ => bytes{idx}\n"
                for os_s, pr, fk_s, idx in info["variants"]
            )
            + "\n"
            "def HasImage (e : Env) (v : Variant) : Prop :=\n"
            "  e.textSize = (variantBytes v).size ∧\n"
            "  e.fetch = fetchAt (variantBytes v) (instrAt v) e.base ∧\n"
            "  e.loaded = bytesLoaded (variantBytes v) e.base ∧\n"
            "  e.entryOffset = 0 ∧\n"
            "  e.valid = True\n\n"
            "def fixEnv (e : Env) : Prop :=\n"
            "  ∃ v ∈ variants, HasImage e v\n"
        )
        nv_bytes = "bytes0"
        nv_load = "mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)"

    reloc_note = ""
    if relocs0:
        reloc_note = f"-- Relocations in bytes0: {relocs0}\n"

    return f"""import LanternReference.{ref_mod}
import LanternModels.X86_64.{fn_name}Image
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`) starter proof scaffold for `{fn_name}` (`{info["source"]}` object, {b0_len} bytes, {n_img} image(s), {n_var} variant(s), presets {presets}).
Generated by `tests/runner/scaffold_proof.py --fn {fn_name} --ref {ref_mod}`.
-/
namespace Lantern.X86_64.{fn_name}

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.{fn_name}
open Lantern.Reference
open Lantern.Reference.{ref_mod}
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.{ref_mod}.spec

{reloc_note}-- TODO: replace with exact argument list matching `Lantern.Reference.{ref_mod}.Args`
def argsList (a : Args) : List Nat := []

-- TODO: decode instructions at byte offsets in `bytes0` ({b0_len} bytes)
def instrAt {"(v : Variant) " if n_img > 1 else ""}(off : Nat) : Option Instr :=
  match off with
  | _ => none

{img_defs}
def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

-- TODO: set exact modeled step bound
def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 1

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  sorry

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hnonsec hex1 hex2
  -- TODO: prove `reads`, `writes`, `calls`, `effects`, `steps` depend only on public data using `closes_unique`
  sorry

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base {nv_bytes}
  let cpu : Cpu := {{ (default : Cpu) with rip := base, regs := default, mem := mem }}
  let auth : Authority := ⟨fun _ => true, fun _ => true, fun _ => true⟩
  -- TODO: supply concrete `a : Args` and populate `cpu.regs` / `mem` with entry values
  have hload : bytesLoaded {nv_bytes} base mem := {nv_load}
  sorry

end Lantern.X86_64.{fn_name}
"""


def _render_arm64(fn_name, ref_mod, info):
    n_img, n_var, presets = _variant_summary(info)
    img0 = info["images"][0]
    words0 = img0["words"]
    n_words = len(words0)
    relocs0 = img0["relocations"]

    inst_decls = "\n".join(
        f"-- 0x{4 * idx:02x}: 0x{w:08x}#32\nprivate def i{idx} : Arm64.Instr := sorry"
        for idx, w in enumerate(words0)
    )
    dec_decls = "\n".join(
        f"private theorem dec{idx} : Arm64.decode words0[{idx}] = some i{idx} := by decide"
        for idx in range(n_words)
    )

    if n_img == 1:
        img_defs = (
            "def HasImage (e : Env) : Prop :=\n"
            "  e.prog = Arm64.Program.ofWords e.base words0.toList ∧\n"
            "  e.textBytes = 4 * words0.size ∧\n"
            "  e.mkEvent = mkEv ∧\n"
            "  e.entryOffset = 0\n\n"
            "def fixEnv (e : Env) : Prop :=\n"
            "  HasImage e\n"
        )
    else:
        img_defs = (
            "def variantWords : Variant → Array (BitVec 32)\n"
            + "".join(
                f"  | ⟨{os_s}, .{pr}, {fk_s}, _⟩ => words{idx}\n"
                for os_s, pr, fk_s, idx in info["variants"]
            )
            + "\n"
            "def HasImage (e : Env) (v : Variant) : Prop :=\n"
            "  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧\n"
            "  e.textBytes = 4 * (variantWords v).size ∧\n"
            "  e.mkEvent = mkEv ∧\n"
            "  e.entryOffset = 0\n\n"
            "def fixEnv (e : Env) : Prop :=\n"
            "  ∃ v ∈ variants, HasImage e v\n"
        )

    reloc_note = ""
    if relocs0:
        reloc_note = f"-- Relocations in words0: {relocs0}\n"

    return f"""import LanternReference.{ref_mod}
import LanternModels.ARM64.{fn_name}Image
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) starter proof scaffold for `{fn_name}` (`{info["source"]}` object, {n_words} words / {4 * n_words} bytes, {n_img} image(s), {n_var} variant(s), presets {presets}).
Generated by `tests/runner/scaffold_proof.py --fn {fn_name} --ref {ref_mod}`.
-/
namespace Lantern.ARM64.{fn_name}

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.{fn_name}
open Lantern.Reference
open Lantern.Reference.{ref_mod}
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.{ref_mod}.spec

-- TODO: replace with exact argument list matching `Lantern.Reference.{ref_mod}.Args`
def argsList (a : Args) : List Nat := []

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

{reloc_note}{inst_decls}

{dec_decls}

{img_defs}
def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

-- TODO: set exact modeled step bound
def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := {n_words}

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  sorry

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  -- TODO: prove `reads`, `writes`, `calls`, `effects`, `steps` depend only on public data using `DWalk.unique`
  sorry

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem := mkCodeMem base prog
  have hload : prog.CodeLoaded mem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  -- TODO: construct concrete `Arm64.State`, `Args`, and writable memory regions
  sorry

end Lantern.ARM64.{fn_name}
"""


def _render_riscv64(fn_name, ref_mod, info):
    n_img, n_var, presets = _variant_summary(info)
    img0 = info["images"][0]
    b0_len = len(img0["bytes"])
    relocs0 = img0["relocations"]

    if relocs0:
        reloc_comments = "\n".join(
            f"-- Relocation at +0x{off:x}: target={tgt!r}, kind={kind!r}"
            for off, tgt, kind in relocs0
        )
        linked_def = (
            f"{reloc_comments}\n"
            "def linkedByte (i : Nat) : BitVec 8 :=\n"
            "  -- TODO: patch relocation bytes in `bytes0` as needed\n"
            "  BitVec.ofNat 8 bytes0[i]!.toNat\n"
        )
    else:
        linked_def = (
            "def linkedByte (i : Nat) : BitVec 8 :=\n"
            "  BitVec.ofNat 8 bytes0[i]!.toNat\n"
        )

    return f"""import LanternReference.{ref_mod}
import LanternModels.RISCV64
import LanternModels.RISCV64.{fn_name}Image
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) starter proof scaffold for `{fn_name}` (`{info["source"]}` object, {b0_len} bytes, {n_img} image(s), {n_var} variant(s), presets {presets}).
Generated by `tests/runner/scaffold_proof.py --fn {fn_name} --ref {ref_mod}`.
-/
noncomputable section

namespace Lantern.RISCV64.{fn_name}

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.{fn_name}
open Lantern.Reference
open Lantern.Reference.{ref_mod}
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.{ref_mod}.spec

-- TODO: replace with exact argument list matching `Lantern.Reference.{ref_mod}.Args`
def argsList (a : Args) : List Nat := []

{linked_def}
def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base bytes0.size ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (_s : CPU) (_ins : instruction) : List DataAccess :=
  -- TODO: declare memory accesses per instruction
  []

def cpuStep (s : CPU) (_ins : instruction) : CPU :=
  -- TODO: define symbolic CPU transition per instruction
  s

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {{canRead : Addr → Nat → Bool}}
    {{m m₁' m₂' : SailMachine}} {{s s₁' s₂' : CPU}} {{evs₁ evs₂ : List Event}}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

-- TODO: set exact modeled step bound
def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 1

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  sorry

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hfix.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj]
    refine ⟨?_, ?_⟩
    · simpa [hcpu] using hguar
    · simpa [hcpu] using hret

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  -- TODO: prove `reads`, `writes`, `calls`, `effects`, `steps` depend only on public data using `SailWalk.unique`
  sorry

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let nvBase : Addr := 0x80000000#64
  -- TODO: construct concrete `nvCpu : CPU` with `bytes0` loaded at `nvBase`, `nvSail := scalarStateInit nvCpu.pc nvCpu.reg nvMem`, using `scalarStateInit_board` and `scalarStateInit_regsAgree`
  sorry

end Lantern.RISCV64.{fn_name}
"""


RENDERERS = {
    "x86_64": _render_x86_64,
    "arm64": _render_arm64,
    "riscv64": _render_riscv64,
}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fn", required=True, help="function symbol name (e.g. lantern_get_index_for_new_validator)")
    parser.add_argument("--ref", required=True, help="LanternReference module name (e.g. GetIndexForNewValidator)")
    parser.add_argument("--isa", action="append", choices=reg_mod.ISAS, help="target ISA (repeatable; defaults to all 3)")
    parser.add_argument("--build", type=Path, default=ROOT / "build", help="built objects directory if <fn>Image.lean is not yet extracted")
    parser.add_argument("--write", action="store_true", help="write Equal.lean files under lean/Proofs/LanternProofs/")
    parser.add_argument("--force", action="store_true", help="overwrite existing Equal.lean when used with --write")
    args = parser.parse_args(argv)

    isas = args.isa or list(reg_mod.ISAS)
    ref_mod = _strip_ref_prefix(args.ref)

    outputs = []
    for isa in isas:
        ns = reg_mod.NAMESPACE[isa]
        info, from_lean = _load_image_info(args.build, isa, args.fn)
        rendered = RENDERERS[isa](args.fn, ref_mod, info)
        out_path = ROOT / "lean/Proofs/LanternProofs" / ns / args.fn / "Equal.lean"
        outputs.append((isa, out_path, rendered, from_lean))

    if args.write:
        for _, out_path, _, _ in outputs:
            if out_path.exists() and not args.force:
                sys.exit(f"refusing to overwrite existing {out_path.relative_to(ROOT)} (pass --force to overwrite)")
        for _, out_path, rendered, _ in outputs:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(rendered, encoding="utf-8")
            print(f"wrote {out_path.relative_to(ROOT)}")
        return 0

    for idx, (isa, out_path, rendered, from_lean) in enumerate(outputs):
        if idx:
            print()
        src_note = "from Image.lean" if from_lean else "from build/"
        print(f"-- === {out_path.relative_to(ROOT)} ({isa}, {src_note}) ===")
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
