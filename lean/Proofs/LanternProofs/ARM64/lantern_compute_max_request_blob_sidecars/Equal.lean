import LanternReference.ComputeMaxRequestBlobSidecars
import LanternModels.ARM64.lantern_compute_max_request_blob_sidecarsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_max_request_blob_sidecars` on ARM64
(`Armv8.0-A`, AAPCS64 2026Q3) across `deneb` (`words0`) and `electra` (`words1`)
and both presets (`mainnet`, `minimal`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_compute_max_request_blob_sidecars

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_max_request_blob_sidecars
open Lantern.Reference
open Lantern.Reference.ComputeMaxRequestBlobSidecars
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMaxRequestBlobSidecars.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .deneb, _⟩ => words0
  | ⟨none, .mainnet, some .electra, _⟩ => words1
  | ⟨none, .minimal, some .deneb, _⟩ => words0
  | ⟨none, .minimal, some .electra, _⟩ => words1
  | _ => words0

def forkWords : Fork → Array (BitVec 32)
  | .electra => words1
  | _ => words0

private theorem variantWords_eq_forkWords {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantWords v = forkWords fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) : decide (v.imageIdx ≠ 0) = decide (fk = .electra) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> decide

private theorem forkWords_size (fk : Fork) : (forkWords fk).size = 10 := by
  cases fk <;> decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 40 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def ForkMatch (e : Env) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ ForkMatch e a.fork }

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 320#64)
private def i1 (isElectra : Bool) : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) (if isElectra then 208#64 else 920#64))
private def i2 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 4#5) (.gpr 2#5) (.gpr 3#5) .xzr
private def i3 : Arm64.Instr := .cbz .W64 true (.gpr 4#5) 20#64
private def i4 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .xzr
private def i5 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i7 : Arm64.Instr := .ret (.gpr 30#5)
private def i8 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i9 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_words0_0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec_words0_1 : Arm64.decode words0[1] = some (i1 false) := by decide
private theorem dec_words0_2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec_words0_3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec_words0_4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec_words0_5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec_words0_6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec_words0_7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec_words0_8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec_words0_9 : Arm64.decode words0[9] = some i9 := by decide

private theorem dec_words1_0 : Arm64.decode words1[0] = some i0 := by decide
private theorem dec_words1_1 : Arm64.decode words1[1] = some (i1 true) := by decide
private theorem dec_words1_2 : Arm64.decode words1[2] = some i2 := by decide
private theorem dec_words1_3 : Arm64.decode words1[3] = some i3 := by decide
private theorem dec_words1_4 : Arm64.decode words1[4] = some i4 := by decide
private theorem dec_words1_5 : Arm64.decode words1[5] = some i5 := by decide
private theorem dec_words1_6 : Arm64.decode words1[6] = some i6 := by decide
private theorem dec_words1_7 : Arm64.decode words1[7] = some i7 := by decide
private theorem dec_words1_8 : Arm64.decode words1[8] = some i8 := by decide
private theorem dec_words1_9 : Arm64.decode words1[9] = some i9 := by decide

/-! ## Step Lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr 0#5) + 320#64 = ea) (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i1 (prog : Arm64.Program) (isElectra : Bool) (s : Arm64.State) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr 0#5) + (if isElectra then 208#64 else 920#64) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (i1 isElectra) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 2#5)).toNat * (s.readReg64 (.gpr 3#5)).toNat) / 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, umulh_val]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = (if s.readReg64 (.gpr 4#5) ≠ 0#64 then s.pc + 20#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr 4#5) = 0#64
  · have hcond : ((s.readReg64 (.gpr 4#5) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst i3 s = s.advancePC := by
      simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr 4#5) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst i3 s = s.setPC (s.pc + 20#64) := by
      simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.setPC, hz]

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 2#5)).toNat * (s.readReg64 (.gpr 3#5)).toNat) % 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hmul : s.readReg64 (.gpr 2#5) * s.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 2#5)).toNat * (s.readReg64 (.gpr 3#5)).toNat) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execDataProc3, hxzr,
    BitVec.zero_add, hmul, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, hx1, hx2, BitVec.add_zero,
    Arm64.MemWidth.bytes, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i8 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i8 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i8, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i7 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem disp_eq_limitOffset {fk : Fork} (hfk : fk = .deneb ∨ fk = .electra) :
    (if decide (fk = .electra) then (208#64 : BitVec 64) else 920#64) =
      BitVec.ofNat 64 (limitOffset fk) := by
  rcases hfk with rfl | rfl <;> rfl

private theorem decode_forkWords (fk : Fork) (hfk : fk = .deneb ∨ fk = .electra) (k : Fin 10) :
    Arm64.decode ((forkWords fk)[k.val]'(by rw [forkWords_size]; exact k.isLt)) =
      some (match k.val with
        | 0 => i0
        | 1 => i1 (decide (fk = .electra))
        | 2 => i2
        | 3 => i3
        | 4 => i4
        | 5 => i5
        | 6 => i6
        | 7 => i7
        | 8 => i8
        | _ => i9) := by
  rcases hfk with rfl | rfl
  · rcases k with ⟨idx, hidx⟩
    match idx with
    | 0 => exact dec_words0_0
    | 1 => exact dec_words0_1
    | 2 => exact dec_words0_2
    | 3 => exact dec_words0_3
    | 4 => exact dec_words0_4
    | 5 => exact dec_words0_5
    | 6 => exact dec_words0_6
    | 7 => exact dec_words0_7
    | 8 => exact dec_words0_8
    | 9 => exact dec_words0_9
    | _ + 10 => omega
  · rcases k with ⟨idx, hidx⟩
    match idx with
    | 0 => exact dec_words1_0
    | 1 => exact dec_words1_1
    | 2 => exact dec_words1_2
    | 3 => exact dec_words1_3
    | 4 => exact dec_words1_4
    | 5 => exact dec_words1_5
    | 6 => exact dec_words1_6
    | 7 => exact dec_words1_7
    | 8 => exact dec_words1_8
    | 9 => exact dec_words1_9
    | _ + 10 => omega

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x * y < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  constructor
  · intro h
    have hnat : (BitVec.ofNat 64 ((x * y) / 2 ^ 64)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at hnat
    rcases Nat.lt_or_ge (x * y) (2 ^ 64) with hlt | hge
    · exact hlt
    · have : 1 ≤ (x * y) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (noOv : Bool)
    (hno_spec : if noOv = true then prodNat m a < 2 ^ 64 else 2 ^ 64 ≤ prodNat m a)
    (hentry : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if noOv = true then
          [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
           ⟨false, addr (a.config + limitOffset a.fork), 8⟩,
           ⟨true, addr a.out, 8⟩]
         else
          [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
           ⟨false, addr (a.config + limitOffset a.fork), 8⟩]) ∧
      project e f evs =
        { status := if noOv = true then Status.OK else Status.INVALID_OVERFLOW
          after := fun p => f.mem.read8 p
          reads := dataBytes e false evs
          writes := dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if noOv = true then 8 else 6 } ∧
      evs.length = (if noOv = true then 8 else 6) ∧
      (noOv = true → ∀ p, f.mem.read8 p =
        (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (prodNat m a))).read8 p) ∧
      (noOv = false → ∀ p, f.mem.read8 p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      Returned e f := by
  obtain ⟨hfk_or, _, hcfg_fit, _, hout_fit, _⟩ := hentry
  obtain ⟨v, hv_mem, hv_fk, hprog, htb, heoff, hmk⟩ := hfmatch
  have hwords_eq : variantWords v = forkWords a.fork :=
    variantWords_eq_forkWords hv_mem a.fork hv_fk
  have helec_eq : decide (v.imageIdx ≠ 0) = decide (a.fork = .electra) :=
    variant_imageIdx_eq hv_mem hv_fk
  let isEl := decide (a.fork = .electra)
  let s0 := e.state
  have hload := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.config := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have hreq_fit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
  have hlim_fit : Fits (a.config + limitOffset a.fork) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit
    unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hadd_req : addr a.config + 320#64 = addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    simpa [CONFIG_MAX_REQUEST_BLOCKS_DENEB] using
      addr_add_nat a.config 320 (by unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB at hreq_fit; omega)
  have hadd_lim : addr a.config + (if isEl then 208#64 else 920#64) =
      addr (a.config + limitOffset a.fork) := by
    dsimp only [isEl]; rw [disp_eq_limitOffset hfk_or]
    exact addr_add_nat a.config (limitOffset a.fork) (by unfold Fits at hlim_fit; omega)
  have hcanR_req : s0.mem.canRead (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
    unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
  have hcanR_lim : s0.mem.canRead (addr (a.config + limitOffset a.fork)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
    unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    refine (hadm.writePerm _ ?_).2
    rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
    change Within a.out 8 (addr (a.out + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
    omega
  have dec_w (k : Fin 10) :
      Arm64.decode ((variantWords v)[k.val]'(by rw [hwords_eq, forkWords_size]; exact k.isLt)) =
        some (match k.val with
          | 0 => i0
          | 1 => i1 isEl
          | 2 => i2
          | 3 => i3
          | 4 => i4
          | 5 => i5
          | 6 => i6
          | 7 => i7
          | 8 => i8
          | _ => i9) := by
    have hdk := decode_forkWords a.fork hfk_or k
    generalize hws : variantWords v = ws at hwords_eq ⊢
    subst hwords_eq
    exact hdk
  -- Step 0: ldr x2, [x0, #320]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    have hd := dec_w ⟨0, by decide⟩
    change Arm64.decode ((variantWords v)[0]'_) = some i0 at hd
    rw [← hd, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
        ⟨0, by rw [hwords_eq, forkWords_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_i0 e.prog s0 (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB))
    (by rw [hx0, hadd_req]) hcanR_req
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x2_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rw [hs1_x2_0]
    apply BitVec.eq_of_toNat_eq
    dsimp only [maxRequestBlocksDeneb]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.config := by
    rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs1_regs 1#5 (by decide), hx1]
  -- Step 1: ldr x3, [x0, #(208 or 920)]
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some (i1 isEl) := by
    have hd := dec_w ⟨1, by decide⟩
    change Arm64.decode ((variantWords v)[1]'_) = some (i1 isEl) at hd
    rw [← hd, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
      ⟨1, by rw [hwords_eq, forkWords_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst (i1 isEl) s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog isEl s1 (addr (a.config + limitOffset a.fork))
    (by rw [hs1_x0, hadd_lim]) (by rw [hs1_mem]; exact hcanR_lim)
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x3_0, hs2_regs0⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rw [hs2_regs0 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (maxBlobsPerBlock m a) := by
    rw [hs2_x3_0, hs1_mem]
    apply BitVec.eq_of_toNat_eq
    dsimp only [maxBlobsPerBlock]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + limitOffset a.fork),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs2_regs0 1#5 (by decide), hs1_x1]
  -- Step 2: umulh x4, x2, x3
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    have hd := dec_w ⟨2, by decide⟩
    change Arm64.decode ((variantWords v)[2]'_) = some i2 at hd
    rw [← hd, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
      ⟨2, by rw [hwords_eq, forkWords_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs0⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hreq_nat : (BitVec.ofNat 64 (maxRequestBlocksDeneb m a)).toNat = maxRequestBlocksDeneb m a := by
    dsimp only [maxRequestBlocksDeneb]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hlim_nat : (BitVec.ofNat 64 (maxBlobsPerBlock m a)).toNat = maxBlobsPerBlock m a := by
    dsimp only [maxBlobsPerBlock]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (prodNat m a / 2 ^ 64) := by
    rw [hs3_x4_0, hs2_x2, hs2_x3, hreq_nat, hlim_nat]; rfl
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rw [hs3_regs0 2#5 (by decide), hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (maxBlobsPerBlock m a) := by
    rw [hs3_regs0 3#5 (by decide), hs2_x3]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs3_regs0 1#5 (by decide), hs2_x1]
  -- Step 3: cbnz x4, #20
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    have hd := dec_w ⟨3, by decide⟩
    change Arm64.decode ((variantWords v)[3]'_) = some i3 at hd
    rw [← hd, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
      ⟨3, by rw [hwords_eq, forkWords_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs0⟩ := hst3
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩] := by
    rw [hmk]; simp [mkEv, i0, dataAccesses, evalAddrMode, hx0, hadd_req]
  have hev1 : (e.mkEvent (i1 isEl) s1).accesses = [⟨false, addr (a.config + limitOffset a.fork), 8⟩] := by
    rw [hmk]; simp [mkEv, i1, dataAccesses, evalAddrMode, hs1_x0, hadd_lim]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; simp [mkEv, i2, dataAccesses]
  have hev3 : (e.mkEvent i3 s3).accesses = [] := by rw [hmk]; simp [mkEv, i3, dataAccesses]
  have hzero_iff := high_zero_iff (maxRequestBlocksDeneb m a) (maxBlobsPerBlock m a)
    (ComputeMaxRequestBlobSidecars.u64At_lt m _) (ComputeMaxRequestBlobSidecars.u64At_lt m _)
  cases noOv
  · -- Overflow path: x4 ≠ 0 -> pc = 4 * 8
    simp only [Bool.false_eq_true, ↓reduceIte] at hno_spec
    have hne0 : s3.readReg64 (.gpr 4#5) ≠ 0#64 := by
      rw [hs3_x4]; intro heq; have := hzero_iff.mp heq; unfold prodNat at hno_spec; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs4_pc0, ite_eq_left hne0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- Step 4 (ov): mov x0, #4
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i8 := by
      have hd := dec_w ⟨8, by decide⟩
      change Arm64.decode ((variantWords v)[8]'_) = some i8 at hd
      rw [← hd, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
        ⟨8, by rw [hwords_eq, forkWords_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i8 s4 := ⟨_, rfl⟩
    have hst4 := step_i8 e.prog s4
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x0, hs5_regs0⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    -- Step 5 (ov): ret
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i7 := by
      have hd := dec_w ⟨9, by decide⟩
      dsimp only at hd
      change Arm64.decode ((variantWords v)[9]'_) = some i7 at hd
      rw [← hd, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
        ⟨9, by rw [hwords_eq, forkWords_size]; decide⟩
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = ret e := by
      rw [hs5_regs0 30#5 (by decide), hs4_regs0 30#5, hs3_regs0 30#5 (by decide),
        hs2_regs0 30#5 (by decide), hs1_regs 30#5 (by decide)]; rfl
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i7 s5 := ⟨_, rfl⟩
    have hst5 := step_ret e.prog s5 (ret e) hs5_x30
    rw [← hf_eq] at hst5
    obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst5
    have hf_mem : f.mem = s0.mem := by rw [hf_mem0, hs5_mem]
    have hev4 : (e.mkEvent i8 s4).accesses = [] := by rw [hmk]; simp [mkEv, i8, dataAccesses]
    have hev5 : (e.mkEvent i7 s5).accesses = [] := by rw [hmk]; simp [mkEv, i7, dataAccesses]
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent (i1 isEl) s1, e.mkEvent i2 s2,
       e.mkEvent i3 s3, e.mkEvent i8 s4, e.mkEvent i7 s5]
    have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      rw [hf_eq]; exact DWalk.last hs5_run hfetch5 rfl (by rw [← hf_eq, hf_run0, hs5_run])
    have hflat : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
         ⟨false, addr (a.config + limitOffset a.fork), 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mkEv, isCall, i0, i1, i2, i3, i8, i7]
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hs1_sp
      · rw [hmk]; exact hs2_sp
      · rw [hmk]; exact hs3_sp
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
    have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp only [dataBytes, hflat, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_filter, List.mem_append] at hp
      rcases hp.1 with hp1 | hp2
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
        rcases hp1 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
        rcases hfk_or with h | h <;> simp [h] <;> omega
    have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp [dataBytes, hflat] at hp
    refine ⟨f, evs, hdwalk, hflat, ?_, rfl, fun h => by simp at h, fun _ p => by rw [hf_mem, hadm.memory p],
      fun p _ => by rw [hf_mem, hadm.memory p], hreads_in, hwrites_in, ?_⟩
    · have hst0 : (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW := by
        dsimp only [argReg]
        rw [hf_regs 0#5, hs5_x0]; decide
      dsimp only [project]
      rw [hst0, hcalls, hstk]; rfl
    · refine ⟨hf_pc, by rw [hf_sp0, hs5_sp], fun k hk1 hk2 => ?_, ?_⟩
      · dsimp only [argReg]
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 0 at this; omega
        rw [hf_regs _, hs5_regs0 _ hne0, hs4_regs0 _, hs3_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 4 at this; omega),
          hs2_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 3 at this; omega),
          hs1_regs _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega)]
      · dsimp only [argReg]
        rw [hf_regs _, hs5_regs0 _ (by decide), hs4_regs0 _, hs3_regs0 _ (by decide),
          hs2_regs0 _ (by decide), hs1_regs _ (by decide)]
  · -- Non-overflow path: x4 = 0 -> pc = 4 * 4
    simp only [↓reduceIte] at hno_spec
    have heq0 : s3.readReg64 (.gpr 4#5) = 0#64 := by
      rw [hs3_x4]; exact hzero_iff.mpr hno_spec
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, ite_eq_right (by simp [heq0]), hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 4 (ok): mul x2, x2, x3
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      have hd := dec_w ⟨4, by decide⟩
      change Arm64.decode ((variantWords v)[4]'_) = some i4 at hd
      rw [← hd, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
        ⟨4, by rw [hwords_eq, forkWords_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_i4 e.prog s4
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x2_0, hs5_regs0⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prodNat m a) := by
      rw [hs5_x2_0, hs4_regs0 2#5, hs4_regs0 3#5, hs3_x2, hs3_x3, hreq_nat, hlim_nat]
      change BitVec.ofNat 64 (prodNat m a % 2 ^ 64) = _
      rw [Nat.mod_eq_of_lt hno_spec]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs5_regs0 1#5 (by decide), hs4_regs0 1#5, hs3_x1]
    -- Step 5 (ok): str x2, [x1]
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      have hd := dec_w ⟨5, by decide⟩
      change Arm64.decode ((variantWords v)[5]'_) = some i5 at hd
      rw [← hd, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base (variantWords v) s0.mem (by rw [← hprog]; exact hload)
        ⟨5, by rw [hwords_eq, forkWords_size]; decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s5 (addr a.out) (BitVec.ofNat 64 (prodNat m a))
      hs5_x1 hs5_x2 (by rw [hs5_mem]; exact hcanW_o)
    rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs0⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (prodNat m a)) := by
      rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
    have hload6 : e.prog.CodeLoaded s6.mem := by
      rw [hs6_mem, Arm64.Program.CodeLoaded]
      have hcl := hload
      rw [Arm64.Program.CodeLoaded] at hcl
      rcases hcl with ⟨h1, h2, hcode⟩
      refine ⟨h1, h2, fun i hi => ?_⟩
      obtain ⟨hr, hp, hl⟩ := hcode i hi
      have hlen : e.prog.code.length = 40 := by
        rw [hprog, ofWords_code_length, Array.length_toList, hwords_eq, forkWords_size]
      have hi40 : i < 40 := by rw [← hlen]; exact hi
      have hcode_in : image e (e.prog.base + BitVec.ofNat 64 i) := by
        unfold image Within
        have hbase_eq : e.prog.base = e.base := by rw [hprog]; rfl
        have hsub : (e.prog.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [hbase_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hbase_eq] at h2; rw [hlen] at h2; omega)]
        rw [hsub, htb]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi40 _⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [read8_write64_outside s0.mem a.out hout_fit
          (BitVec.ofNat 64 (prodNat m a)) _ (fun hw => hadm.dataApart _ hw hcode_in)]
        exact hr
      · rw [perm_write64]; exact hp
      · exact isLazyFree_write64_false s0.mem (addr a.out) _ (BitVec.ofNat 64 (prodNat m a)) hl
    -- Step 6 (ok): mov x0, #0
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      have hd := dec_w ⟨6, by decide⟩
      change Arm64.decode ((variantWords v)[6]'_) = some i6 at hd
      rw [← hd, hs6_pc, hprog]
      exact fetch_word_at e.base (variantWords v) s6.mem (by rw [← hprog]; exact hload6)
        ⟨6, by rw [hwords_eq, forkWords_size]; decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s6
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x0, hs7_regs0⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s6.mem := hs7_mem0
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    -- Step 7 (ok): ret
    have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      have hd := dec_w ⟨7, by decide⟩
      change Arm64.decode ((variantWords v)[7]'_) = some i7 at hd
      rw [← hd, hs7_pc, hs7_mem, hprog]
      exact fetch_word_at e.base (variantWords v) s6.mem (by rw [← hprog]; exact hload6)
        ⟨7, by rw [hwords_eq, forkWords_size]; decide⟩
    have hs7_x30 : s7.readReg64 (.gpr 30#5) = ret e := by
      rw [hs7_regs0 30#5 (by decide), hs6_regs0 30#5, hs5_regs0 30#5 (by decide),
        hs4_regs0 30#5, hs3_regs0 30#5 (by decide), hs2_regs0 30#5 (by decide),
        hs1_regs 30#5 (by decide)]; rfl
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hst7 := step_ret e.prog s7 (ret e) hs7_x30
    rw [← hf_eq] at hst7
    obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst7
    have hf_mem : f.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (prodNat m a)) := by
      rw [hf_mem0, hs7_mem, hs6_mem]
    have hev4 : (e.mkEvent i4 s4).accesses = [] := by rw [hmk]; simp [mkEv, i4, dataAccesses]
    have hev5 : (e.mkEvent i5 s5).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk]; simp [mkEv, i5, dataAccesses, evalAddrMode, hs5_x1]
    have hev6 : (e.mkEvent i6 s6).accesses = [] := by rw [hmk]; simp [mkEv, i6, dataAccesses]
    have hev7 : (e.mkEvent i7 s7).accesses = [] := by rw [hmk]; simp [mkEv, i7, dataAccesses]
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent (i1 isEl) s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7]
    have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
      rw [hf_eq]; exact DWalk.last hs7_run hfetch7 rfl (by rw [← hf_eq, hf_run0, hs7_run])
    have hflat : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
         ⟨false, addr (a.config + limitOffset a.fork), 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mkEv, isCall, i0, i1, i2, i3, i4, i5, i6, i7]
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hs1_sp
      · rw [hmk]; exact hs2_sp
      · rw [hmk]; exact hs3_sp
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
      · rw [hmk]; exact hs6_sp
      · rw [hmk]; exact hs7_sp
    have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp only [dataBytes, hflat, List.mem_filter] at hp
      have hp' := hp.1
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
        show (true == false) = false from rfl, Bool.false_eq_true,
        List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hp'
      rcases hp' with hp1 | hp2
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
        rcases hp1 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
        rcases hfk_or with h | h <;> simp [h] <;> omega
    have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp only [dataBytes, hflat, List.mem_filter] at hp
      have hp1 := hp.1
      simp only [List.filter_cons, show (false == true) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
      change Within a.out 8 (addr (a.out + j))
      unfold Within Lantern.Reference.addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
      omega
    have hunch : ∀ p, ¬spec.writable m a p → f.mem.read8 p = m p := by
      intro p hnw
      rw [hf_mem, read8_write64_outside s0.mem a.out hout_fit _ p hnw]
      exact hadm.memory p
    refine ⟨f, evs, hdwalk, hflat, ?_, rfl, fun _ p => by rw [hf_mem], fun h => by simp at h,
      hunch, hreads_in, hwrites_in, ?_⟩
    · have hst0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
        dsimp only [argReg]
        rw [hf_regs 0#5, hs7_x0]; decide
      dsimp only [project]
      rw [hst0, hcalls, hstk]; rfl
    · refine ⟨hf_pc, by rw [hf_sp0, hs7_sp], fun k hk1 hk2 => ?_, ?_⟩
      · dsimp only [argReg]
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 0 at this; omega
        rw [hf_regs _, hs7_regs0 _ hne0, hs6_regs0 _, hs5_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega),
          hs4_regs0 _, hs3_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 4 at this; omega),
          hs2_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 3 at this; omega),
          hs1_regs _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega)]
      · dsimp only [argReg]
        rw [hf_regs _, hs7_regs0 _ (by decide), hs6_regs0 _, hs5_regs0 _ (by decide),
          hs4_regs0 _, hs3_regs0 _ (by decide), hs2_regs0 _ (by decide), hs1_regs _ (by decide)]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry ⟨⟨hfix, hadm⟩, hfmatch⟩
  by_cases hlt : prodNat m a < 2 ^ 64
  · obtain ⟨f, evs, hdw, _, hproj, hlen, hmem_ok, _, hunch, hr, hw, hret⟩ :=
      eval_fn e m a true hlt hentry hfix hadm hfmatch
    refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hdw', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
    rw [hproj', hproj]
    refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
      fun p hnw _ _ => hunch p hnw,
      fun hne => by simp [Status.OK] at hne, fun _ => rfl,
      (fun c hc => by cases hc), by dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]; exact Nat.le_refl _,
      by simp [stepBound], rfl⟩, hret⟩
    dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]
    rw [result_no_overflow hentry.1 hlt]
    refine ⟨rfl, hlt, ?_⟩
    have hm : (fun q => f.mem.read8 q) =
        (fun q => (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (prodNat m a))).read8 q) :=
      funext (hmem_ok rfl)
    rw [hm, readLE_write64 e.state.mem a.out (BitVec.ofNat 64 (prodNat m a)) hentry.2.2.2.2.1,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · have hge : 2 ^ 64 ≤ prodNat m a := by omega
    obtain ⟨f, evs, hdw, _, hproj, hlen, _, hmem_ov, hunch, hr, hw, hret⟩ :=
      eval_fn e m a false hge hentry hfix hadm hfmatch
    refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hdw', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
    rw [hproj', hproj]
    refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
      fun p hnw _ _ => hunch p hnw,
      (fun _ p hs => by cases hs), fun _ => rfl,
      (fun c hc => by cases hc), by dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]; exact Nat.le_refl _,
      by simp [stepBound], rfl⟩, hret⟩
    dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]
    rw [result_overflow hge]; rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨hfix₁, hadm₁⟩, hfmatch₁⟩ ⟨⟨hfix₂, hadm₂⟩, hfmatch₂⟩
    hsame hpub ⟨evs₁, hdw₁, hr₁⟩ ⟨evs₂, hdw₂, hr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq, hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [hstk, himg]
  have hreq_eq : u64At m₁ (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) =
      u64At m₂ (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    have hfit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
      have := hent₁.2.2.1; unfold Fits CONFIG_SIZE at this; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j)) =
        m₂ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j)) := by
      intro j hj
      apply hpub
      · change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        dsimp only [Within, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 from rfl, h1]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 2 from rfl, h2]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 2 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 3 from rfl, h3]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 3 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 4 from rfl, h4]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 4 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 5 from rfl, h5]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 5 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 6 from rfl, h6]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 6 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 7 from rfl, h7]
  have hlim_eq : u64At m₁ (a.config + limitOffset a.fork) =
      u64At m₂ (a.config + limitOffset a.fork) := by
    have hfit : Fits (a.config + limitOffset a.fork) 8 := by
      have := hent₁.2.2.1; unfold Fits CONFIG_SIZE at this
      unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
      rcases hent₁.1 with h | h <;> simp [h] <;> omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + limitOffset a.fork + j)) =
        m₂ (addr (a.config + limitOffset a.fork + j)) := by
      intro j hj
      apply hpub
      · change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        dsimp only [Within, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
        rcases hent₁.1 with h | h <;> simp [h] <;> omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + limitOffset a.fork + 1 = a.config + limitOffset a.fork + 1 from rfl, h1]
    rw [show a.config + limitOffset a.fork + 1 + 1 = a.config + limitOffset a.fork + 2 from rfl, h2]
    rw [show a.config + limitOffset a.fork + 2 + 1 = a.config + limitOffset a.fork + 3 from rfl, h3]
    rw [show a.config + limitOffset a.fork + 3 + 1 = a.config + limitOffset a.fork + 4 from rfl, h4]
    rw [show a.config + limitOffset a.fork + 4 + 1 = a.config + limitOffset a.fork + 5 from rfl, h5]
    rw [show a.config + limitOffset a.fork + 5 + 1 = a.config + limitOffset a.fork + 6 from rfl, h6]
    rw [show a.config + limitOffset a.fork + 6 + 1 = a.config + limitOffset a.fork + 7 from rfl, h7]
  have hprod_eq : prodNat m₁ a = prodNat m₂ a := by
    unfold prodNat maxRequestBlocksDeneb maxBlobsPerBlock
    rw [hreq_eq, hlim_eq]
  by_cases hlt : prodNat m₁ a < 2 ^ 64
  · have hlt₂ : prodNat m₂ a < 2 ^ 64 := hprod_eq ▸ hlt
    obtain ⟨f₁', evs₁', hdw₁', hflat₁, hproj₁, _⟩ := eval_fn e₁ m₁ a true hlt hent₁ hfix₁ hadm₁ hfmatch₁
    obtain ⟨f₂', evs₂', hdw₂', hflat₂, hproj₂, _⟩ := eval_fn e₂ m₂ a true hlt₂ hent₂ hfix₂ hadm₂ hfmatch₂
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
    rw [hr₁, hr₂, hproj₁, hproj₂]
    simp only [dataBytes, hflat₁, hflat₂, hfilt_eq, and_self]
  · have hge₁ : 2 ^ 64 ≤ prodNat m₁ a := by omega
    have hge₂ : 2 ^ 64 ≤ prodNat m₂ a := hprod_eq ▸ hge₁
    obtain ⟨f₁', evs₁', hdw₁', hflat₁, hproj₁, _⟩ := eval_fn e₁ m₁ a false hge₁ hent₁ hfix₁ hadm₁ hfmatch₁
    obtain ⟨f₂', evs₂', hdw₂', hflat₂, hproj₂, _⟩ := eval_fn e₂ m₂ a false hge₂ hent₂ hfix₂ hadm₂ hfmatch₂
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
    rw [hr₁, hr₂, hproj₁, hproj₂]
    simp only [dataBytes, hflat₁, hflat₂, hfilt_eq, Bool.false_eq_true, ↓reduceIte, List.filter_cons, beq_self_eq_true, List.filter_nil, and_self]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.deneb, 0x20000, 0x30000⟩
  let base : BitVec 64 := 0x1000#64
  let prog : Arm64.Program := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + CONFIG_SIZE then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let sp : BitVec 64 := 0x40000#64
  let regs0 := (((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.config)).write
    1#5 (addr a.out)).write 30#5 0x50000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := sp
      pc := base
      pstate := {}
      mem := mem
      status := .Running }
  let e : Env :=
    { base := base
      prog := prog
      textBytes := 40
      calleeName := fun _ => ""
      state := s
      stackBytes := 0
      mkEvent := mkEv
      entryOffset := 0 }
  have hlen : prog.code.length = 40 := by decide
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi40 : i < 40 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi40 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hv : ⟨none, .mainnet, some .deneb, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a, ⟨Or.inl rfl, by decide,
    by unfold Fits CONFIG_SIZE; decide, by decide, by unfold Fits; decide,
    by unfold Apart CONFIG_SIZE; simp only [a]; omega⟩,
    ⟨⟨⟨_, hv, him⟩, ?_⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, a, addr, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
        unfold image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40 at hc
        omega
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 1928 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40); omega
        have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hp, CONFIG_SIZE]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40); omega
        have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + CONFIG_SIZE) := by
          unfold CONFIG_SIZE; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hnot_ro, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_compute_max_request_blob_sidecars