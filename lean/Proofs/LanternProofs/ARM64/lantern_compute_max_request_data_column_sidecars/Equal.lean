import LanternReference.ComputeMaxRequestDataColumnSidecars
import LanternModels.ARM64.lantern_compute_max_request_data_column_sidecarsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_max_request_data_column_sidecars` on ARM64
(`Armv8.0-A`, AAPCS64) across both presets (`mainnet`, `minimal`) and `fulu`/`gloas` forks,
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_max_request_data_column_sidecars
open Lantern.Reference
open Lantern.Reference.ComputeMaxRequestDataColumnSidecars
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

private theorem words0_size : words0.size = 10 := by decide
private theorem bytes0_size : bytes0.size = 40 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Contract.Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Contract.Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 320#64)
private def i1 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 128#16 0
private def i2 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 4#5) (.gpr 2#5) (.gpr 3#5) .xzr
private def i3 : Arm64.Instr := .cbz .W64 true (.gpr 4#5) 20#64
private def i4 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .xzr
private def i5 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i7 : Arm64.Instr := .ret (.gpr 30#5)
private def i8 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i9 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec9 : Arm64.decode words0[9] = some i9 := by decide

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (a : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = a) (hcan : s.mem.canRead (a + 320#64) 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.mem.read64 (a + 320#64) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
    hx0, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = 128#64 ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    let n128 := (s.readReg64 (.gpr 2#5)).zeroExtend 128
    let m128 := (s.readReg64 (.gpr 3#5)).zeroExtend 128
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = ((n128 * m128) >>> 64).truncate 64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (v : BitVec 64)
    (hx4 : s.readReg64 (.gpr 4#5) = v) :
    let s' := prog.evalInst i3 s
    s'.pc = (if v != 0#64 then s.pc + 20#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg,
    hx4, Arm64.State.setPC, Arm64.State.advancePC]
  by_cases hv : v = 0#64
  · subst hv; simp; exact fun _ => rfl
  · simp [hv]; exact fun _ => rfl

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) * s.readReg64 (.gpr 3#5) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC]
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  rw [hxzr, BitVec.zero_add]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) (a v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = a) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite a 8 = true) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 a v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    hx1, hx2, BitVec.add_zero, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_mov0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_mov4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i8 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i8, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (i : Arm64.Instr) (hi : i = i7 ∨ i = i9) (prog : Arm64.Program)
    (s : Arm64.State) (target : BitVec 64) (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  rcases hi with rfl | rfl <;>
  · simp only [Arm64.Program.evalInst, i7, i9, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem umulh_128_eq_zero_iff (x : BitVec 64) :
    ((x.zeroExtend 128 * (128#64).zeroExtend 128) >>> 64).truncate 64 = 0#64 ↔
      x.toNat * 128 < 2 ^ 64 := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hm : x.toNat * 128 < 2 ^ 128 := by
    have h1 : x.toNat * 128 < 2 ^ 64 * 128 := Nat.mul_lt_mul_of_pos_right hx (by decide)
    have h2 : 2 ^ 64 * 128 ≤ 2 ^ 128 := by decide
    omega
  have heq : (((x.zeroExtend 128 * (128#64).zeroExtend 128) >>> 64).truncate 64).toNat =
      (x.toNat * 128) / 2 ^ 64 := by
    change (((x.setWidth 128 * (128#64).setWidth 128) >>> 64).setWidth 64).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega),
      Nat.mod_eq_of_lt (show (128 : Nat) < 2 ^ 128 by decide),
      Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow]
    have hdiv : (x.toNat * 128) / 2 ^ 64 < 2 ^ 64 := by
      have h1 : x.toNat * 128 < 2 ^ 64 * 128 := Nat.mul_lt_mul_of_pos_right hx (by decide)
      omega
    exact Nat.mod_eq_of_lt hdiv
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [heq] at ht
    change (x.toNat * 128) / 2 ^ 64 = 0 at ht
    rcases Nat.div_eq_zero_iff.mp ht with h0 | hlt
    · simp at h0
    · exact hlt
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [heq]
    exact Nat.div_eq_of_lt h

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          [⟨false, addr (a.config + 320), 8⟩, ⟨true, addr a.out, 8⟩]
        else
          [⟨false, addr (a.config + 320), 8⟩]) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).stack = 0 ∧
      (Contract.project e f evs).steps =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 8 else 6) ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e f := by
  rcases hadm with ⟨⟨hprog_eq, htb_eq, heoff, hmk⟩, hadm_base⟩
  rcases hentry with ⟨_, _, hfit_cfg, hfit_out, _hapart⟩
  let s0 := e.state
  have hload := hadm_base.loaded
  have hmem0 := hadm_base.memory
  have hrun0 := hadm_base.running
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm_base.pc, heoff]
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.config := by
    simpa [s0, argReg, argsList, addr] using hadm_base.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := by
    simpa [s0, argReg, argsList, addr] using hadm_base.argRegs 1 (by simp [argsList])
  have hx30 : s0.readReg64 (.gpr 30#5) = Contract.ret e := rfl
  have hcfg_add : addr a.config + 320#64 = addr (a.config + 320) :=
    addr_add_nat a.config 320 (by unfold Fits configSize at hfit_cfg; omega)
  have hfit_field : Fits (a.config + 320) 8 := by
    unfold Fits at hfit_cfg ⊢; unfold configSize at hfit_cfg; omega
  have hcan_read : s0.mem.canRead (addr a.config + 320#64) 8 = true := by
    rw [hcfg_add]
    apply canRead8_of_canRead1
    intro j hj
    apply hadm_base.readPerm
    change Within a.config configSize (addr (a.config + 320) + BitVec.ofNat 64 j)
    exact addr_within_sub hfit_cfg (off := 320) (by unfold configSize; omega) hj
  have hcan_write : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    refine (hadm_base.writePerm _ ?_).2
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa only [Nat.add_zero] using addr_within_sub hfit_out (off := 0) (by omega) hj
  have hf_at : ∀ s : Arm64.State, ∀ k : Nat, ∀ ins : Arm64.Instr,
      s.mem = s0.mem → s.pc = e.base + BitVec.ofNat 64 (4 * k) →
      (hk : k < words0.size) → Arm64.decode words0[k] = some ins →
      e.prog.fetchMem s.mem s.pc = some ins := by
    intro s k ins hsm hsp hk hdec
    rw [hsm, hsp, hprog_eq, fetch_word_at e.base words0 s0.mem (hprog_eq ▸ hload) ⟨k, hk⟩, hdec]
  -- Step 0: ldr x2, [x0, #320]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := hf_at s0 0 i0 rfl hpc0 (by decide) dec0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hs1 := hs1_eq ▸ step_i0 e.prog s0 (addr a.config) hx0 hcan_read
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1.1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs1.2.2.2.2.1, hcfg_add]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hmem0 (a.config + 320), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m (a.config + 320))]
  -- Step 1: mov x3, #128
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := hf_at s1 1 i1 hs1.2.1 hs1_pc (by decide) dec1
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2 := hs2_eq ▸ step_i1 e.prog s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2.1, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem2 : s2.mem = s0.mem := hs2.2.1.trans hs1.2.1
  have hst2 : s2.status = .Running := hs2.2.2.1.trans (hs1.2.2.1.trans hrun0)
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs2.2.2.2.2.2 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = 128#64 := hs2.2.2.2.2.1
  -- Step 2: umulh x4, x2, x3
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := hf_at s2 2 i2 hmem2 hs2_pc (by decide) dec2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3 := hs3_eq ▸ step_i2 e.prog s2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3.1, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem3 : s3.mem = s0.mem := hs3.2.1.trans hmem2
  have hst3 : s3.status = .Running := hs3.2.2.1.trans hst2
  have hs3_x4_eq : s3.readReg64 (.gpr 4#5) = 0#64 ↔ u64At m (a.config + 320) * 128 < 2 ^ 64 := by
    rw [hs3.2.2.2.2.1, hs2_x2, hs2_x3, umulh_128_eq_zero_iff]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m (a.config + 320))]
  -- Step 3: cbnz x4, #20
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := hf_at s3 3 i3 hmem3 hs3_pc (by decide) dec3
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4 := hs4_eq ▸ step_i3 e.prog s3 (s3.readReg64 (.gpr 4#5)) rfl
  have hmem4 : s4.mem = s0.mem := hs4.2.1.trans hmem3
  have hst4 : s4.status = .Running := hs4.2.2.1.trans hst3
  have hs4_sp : s4.sp = s0.sp :=
    hs4.2.2.2.1.trans (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hs1.2.2.2.1))
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs4.2.2.2.2, hs3.2.2.2.2.2 1#5 (by decide), hs2.2.2.2.2.2 1#5 (by decide),
      hs1.2.2.2.2.2 1#5 (by decide), hx1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs4.2.2.2.2, hs3.2.2.2.2.2 2#5 (by decide), hs2_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = 128#64 := by
    rw [hs4.2.2.2.2, hs3.2.2.2.2.2 3#5 (by decide), hs2_x3]
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = Contract.ret e := by
    rw [hs4.2.2.2.2, hs3.2.2.2.2.2 30#5 (by decide), hs2.2.2.2.2.2 30#5 (by decide),
      hs1.2.2.2.2.2 30#5 (by decide), hx30]
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr (a.config + 320), 8⟩] := by
    rw [hmk]; simp [mkEv, dataAccesses, i0, evalAddrMode, hx0, hcfg_add, Arm64.MemWidth.bytes]
  have hev1 : (e.mkEvent i1 s1).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i1]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i2]
  have hev3 : (e.mkEvent i3 s3).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i3]
  have hcall0 : (e.mkEvent i0 s0).target = none := by rw [hmk]; simp [mkEv, isCall, i0]
  have hcall1 : (e.mkEvent i1 s1).target = none := by rw [hmk]; simp [mkEv, isCall, i1]
  have hcall2 : (e.mkEvent i2 s2).target = none := by rw [hmk]; simp [mkEv, isCall, i2]
  have hcall3 : (e.mkEvent i3 s3).target = none := by rw [hmk]; simp [mkEv, isCall, i3]
  have hsp1 : s1.sp = s0.sp := hs1.2.2.2.1
  have hsp2 : s2.sp = s0.sp := hs2.2.2.2.1.trans hsp1
  have hsp3 : s3.sp = s0.sp := hs3.2.2.2.1.trans hsp2
  have hread_ok : ∀ p ∈ ([⟨false, addr (a.config + 320), 8⟩] : List DataAccess).flatMap DataAccess.addresses,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    left
    exact addr_within_sub hfit_cfg (off := 320) (by unfold configSize; omega) hj
  by_cases hlt : u64At m (a.config + 320) * 128 < 2 ^ 64
  · -- Branch: no overflow (8 steps)
    have hx4_zero : s3.readReg64 (.gpr 4#5) = 0#64 := hs3_x4_eq.mpr hlt
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4.1, hx4_zero, bne_self_eq_false, ite_eq_right Bool.false_ne_true,
        hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := hf_at s4 4 i4 hmem4 hs4_pc (by decide) dec4
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hs5 := hs5_eq ▸ step_i4 e.prog s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5.1, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem5 : s5.mem = s0.mem := hs5.2.1.trans hmem4
    have hst5 : s5.status = .Running := hs5.2.2.1.trans hst4
    have hs5_sp : s5.sp = s0.sp := hs5.2.2.2.1.trans hs4_sp
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + 320) * 128) := by
      rw [hs5.2.2.2.2.1, hs4_x2, hs4_x3]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (u64At_lt m (a.config + 320)), Nat.mod_eq_of_lt hlt]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs5.2.2.2.2.2 1#5 (by decide), hs4_x1]
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = Contract.ret e := by
      rw [hs5.2.2.2.2.2 30#5 (by decide), hs4_x30]
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := hf_at s5 5 i5 hmem5 hs5_pc (by decide) dec5
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hs6 := hs6_eq ▸ step_i5 e.prog s5 (addr a.out)
      (BitVec.ofNat 64 (u64At m (a.config + 320) * 128)) hs5_x1 hs5_x2 (hmem5 ▸ hcan_write)
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6.1, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem6 : s6.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128)) := by
      rw [hs6.2.1, hmem5]
    have hst6 : s6.status = .Running := hs6.2.2.1.trans hst5
    have hs6_sp : s6.sp = s0.sp := hs6.2.2.2.1.trans hs5_sp
    have hs6_x30 : s6.readReg64 (.gpr 30#5) = Contract.ret e := by
      rw [hs6.2.2.2.2 30#5, hs5_x30]
    have hcl6 : e.prog.CodeLoaded s6.mem := by
      have hload'' := hload
      rw [Arm64.Program.CodeLoaded] at hload'' ⊢
      refine ⟨hload''.1, hload''.2.1, fun i hi => ?_⟩
      have hli := hload''.2.2 i hi
      have hlen : e.prog.code.length = bytes0.size := by
        rw [hprog_eq, ofWords_code_length, Array.length_toList, words0_size, bytes0_size]
      have hi40 : i < bytes0.size := by rw [← hlen]; exact hi
      have hnw : ¬Within a.out 8 (e.prog.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hadm_base.dataApart (e.prog.base + BitVec.ofNat 64 i) hw
        change Within e.base.toNat e.textBytes (e.prog.base + BitVec.ofNat 64 i)
        have hpb : e.prog.base = e.base := by rw [hprog_eq]; rfl
        have hpl : e.base.toNat + bytes0.size ≤ 2 ^ 64 := by rw [← htb_eq]; exact hadm_base.placed
        have hsum : (e.prog.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [hpb, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        rw [htb_eq]; unfold Within; rw [hsum]; omega
      rw [hmem6, read8_write64_outside s0.mem a.out hfit_out _ _ hnw, perm_write64,
        isLazyFree_write64_false _ _ _ _ hli.2.2]
      exact ⟨hli.1, hli.2.1, rfl⟩
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [hs6_pc, hprog_eq, fetch_word_at e.base words0 s6.mem (hprog_eq ▸ hcl6) ⟨6, by decide⟩, dec6]
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hs7 := hs7_eq ▸ step_mov0 e.prog s6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7.1, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem7 : s7.mem = s6.mem := hs7.2.1
    have hst7 : s7.status = .Running := hs7.2.2.1.trans hst6
    have hs7_sp : s7.sp = s0.sp := hs7.2.2.2.1.trans hs6_sp
    have hs7_x30 : s7.readReg64 (.gpr 30#5) = Contract.ret e := by
      rw [hs7.2.2.2.2.2 30#5 (by decide), hs6_x30]
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      rw [hs7_pc, hmem7, hprog_eq, fetch_word_at e.base words0 s6.mem (hprog_eq ▸ hcl6) ⟨7, by decide⟩, dec7]
    obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hs8 := hs8_eq ▸ step_ret i7 (Or.inl rfl) e.prog s7 (Contract.ret e) hs7_x30
    have hst8 : s8.status = .Running := hs8.2.2.1.trans hst7
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 s8 evs := by
      refine dwalk_flat_step hrun0 hf0 (by rfl) (by rfl) ?_
      rw [← hs1_eq]; refine dwalk_flat_step (hs1.2.2.1.trans hrun0) hf1 (by rfl) (by rfl) ?_
      rw [← hs2_eq]; refine dwalk_flat_step hst2 hf2 (by rfl) (by rfl) ?_
      rw [← hs3_eq]; refine dwalk_flat_step hst3 hf3 (by rfl) (by rfl) ?_
      rw [← hs4_eq]; refine dwalk_flat_step hst4 hf4 (by rfl) (by rfl) ?_
      rw [← hs5_eq]; refine dwalk_flat_step hst5 hf5 (by rfl) (by rfl) ?_
      rw [← hs6_eq]; refine dwalk_flat_step hst6 hf6 (by rfl) (by rfl) ?_
      rw [← hs7_eq, hs8_eq]; exact DWalk.last hst7 hf7 rfl (hs8_eq ▸ hst8)
    have hev4 : (e.mkEvent i4 s4).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i4]
    have hev5 : (e.mkEvent i5 s5).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk]; simp [mkEv, dataAccesses, i5, evalAddrMode, hs5_x1, Arm64.MemWidth.bytes]
    have hev6 : (e.mkEvent i6 s6).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i6]
    have hev7 : (e.mkEvent i7 s7).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i7]
    have hacc : evs.flatMap Event.accesses =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          [⟨false, addr (a.config + 320), 8⟩, ⟨true, addr a.out, 8⟩]
        else [⟨false, addr (a.config + 320), 8⟩]) := by
      simp only [hlt, ↓reduceIte, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
      rfl
    have hcalls : (Contract.project e s8 evs).calls = [] := by
      apply calls_eq_nil_of_all
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hcall0 | exact hcall1 | exact hcall2 | exact hcall3 |
          (rw [hmk]; simp [mkEv, isCall, i4, i5, i6, i7])
    have hstk : (Contract.project e s8 evs).stack = 0 := by
      apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hsp1
      · rw [hmk]; exact hsp2
      · rw [hmk]; exact hsp3
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
      · rw [hmk]; exact hs6_sp
      · rw [hmk]; exact hs7_sp
    have hsteps : (Contract.project e s8 evs).steps =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 8 else 6) := by
      simp [Contract.project, evs, hlt]
    have hmem8 : s8.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128)) := by
      rw [hs8.2.1, hmem7, hmem6]
    have hstatus : (s8.readReg64 (argReg 0)).toNat = Status.OK := by
      dsimp only [argReg]; rw [hs8.2.2.2.2 0#5, hs7.2.2.2.2.1]; decide
    have hholds : HoldsU64 (Contract.project e s8 evs).after a.out (u64At m (a.config + 320) * 128) := by
      refine ⟨hlt, ?_⟩
      change u64At (fun p => s8.mem.read8 p) a.out = u64At m (a.config + 320) * 128
      rw [hmem8, readLE_write64 s0.mem a.out _ hfit_out, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hguar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e s8 evs) :=
      { result := (result_no_overflow hlt).mpr ⟨hstatus, hholds⟩
        writes := fun p hp => by
          change p ∈ Contract.dataBytes e true evs at hp
          unfold Contract.dataBytes at hp
          simp only [List.mem_filter, List.mem_flatMap] at hp
          rcases hp with ⟨⟨acc, ha, hp_addr⟩, _⟩
          have ha' : acc ∈ evs.flatMap Event.accesses ∧ acc.write = true := by
            simpa [List.mem_filter] using ha
          rw [hacc, ite_eq_left hlt] at ha'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with ⟨rfl | rfl, hw⟩
          · cases hw
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨j, hj, rfl⟩
            left
            change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
            simpa only [Nat.add_zero] using addr_within_sub hfit_out (off := 0) (by omega) hj
        reads := fun p hp => by
          change p ∈ Contract.dataBytes e false evs at hp
          unfold Contract.dataBytes at hp
          simp only [List.mem_filter, List.mem_flatMap] at hp
          rcases hp with ⟨⟨acc, ha, hp_addr⟩, _⟩
          have ha' : acc ∈ evs.flatMap Event.accesses ∧ acc.write = false := by
            simpa [List.mem_filter] using ha
          rw [hacc, ite_eq_left hlt] at ha'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with ⟨rfl | rfl, hw⟩
          · exact hread_ok p (by simpa using hp_addr)
          · cases hw
        unchanged := fun p hnw _ _ => by
          change s8.mem.read8 p = m p
          rw [hmem8, read8_write64_outside s0.mem a.out hfit_out _ p hnw, hmem0 p]
        rollback := fun hne => absurd hstatus hne
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; exact Nat.zero_le _
        steps := by rw [hsteps, ite_eq_left hlt]; change 8 ≤ 8; decide
        effects := rfl }
    have hret : Contract.Returned e s8 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs8.1]
      · rw [hs8.2.2.2.1, hs7_sp]
      · intro k hk1 hk2
        have hk32 : k < 32 := by omega
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        dsimp only [argReg]
        rw [hs8.2.2.2.2 _, hs7.2.2.2.2.2 _ hk0, hs6.2.2.2.2 _, hs5.2.2.2.2.2 _ hk2',
          hs4.2.2.2.2 _, hs3.2.2.2.2.2 _ hk4, hs2.2.2.2.2.2 _ hk3, hs1.2.2.2.2.2 _ hk2']
      · dsimp only [argReg]
        rw [hs8.2.2.2.2 _, hs7.2.2.2.2.2 _ (by decide), hs6.2.2.2.2 _, hs5.2.2.2.2.2 _ (by decide),
          hs4.2.2.2.2 _, hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide),
          hs1.2.2.2.2.2 _ (by decide)]
    exact ⟨s8, evs, hwalk, hacc, hcalls, hstk, hsteps, hguar, hret⟩
  · -- Branch: overflow (6 steps)
    have hge : 2 ^ 64 ≤ u64At m (a.config + 320) * 128 := by omega
    have hx4_nz : s3.readReg64 (.gpr 4#5) ≠ 0#64 := fun hz => hlt (hs3_x4_eq.mp hz)
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs4.1, bne_iff_ne.mpr hx4_nz]; simp only [↓reduceIte]; rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf8 : e.prog.fetchMem s4.mem s4.pc = some i8 := hf_at s4 8 i8 hmem4 hs4_pc (by decide) dec8
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i8 s4 := ⟨_, rfl⟩
    have hs5 := hs5_eq ▸ step_mov4 e.prog s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs5.1, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem5 : s5.mem = s0.mem := hs5.2.1.trans hmem4
    have hst5 : s5.status = .Running := hs5.2.2.1.trans hst4
    have hs5_sp : s5.sp = s0.sp := hs5.2.2.2.1.trans hs4_sp
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = Contract.ret e := by
      rw [hs5.2.2.2.2.2 30#5 (by decide), hs4_x30]
    have hf9 : e.prog.fetchMem s5.mem s5.pc = some i9 := hf_at s5 9 i9 hmem5 hs5_pc (by decide) dec9
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i9 s5 := ⟨_, rfl⟩
    have hs6 := hs6_eq ▸ step_ret i9 (Or.inr rfl) e.prog s5 (Contract.ret e) hs5_x30
    have hst6 : s6.status = .Running := hs6.2.2.1.trans hst5
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i8 s4, e.mkEvent i9 s5]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 s6 evs := by
      refine dwalk_flat_step hrun0 hf0 (by rfl) (by rfl) ?_
      rw [← hs1_eq]; refine dwalk_flat_step (hs1.2.2.1.trans hrun0) hf1 (by rfl) (by rfl) ?_
      rw [← hs2_eq]; refine dwalk_flat_step hst2 hf2 (by rfl) (by rfl) ?_
      rw [← hs3_eq]; refine dwalk_flat_step hst3 hf3 (by rfl) (by rfl) ?_
      rw [← hs4_eq]; refine dwalk_flat_step hst4 hf8 (by rfl) (by rfl) ?_
      rw [← hs5_eq, hs6_eq]; exact DWalk.last hst5 hf9 rfl (hs6_eq ▸ hst6)
    have hev8 : (e.mkEvent i8 s4).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i8]
    have hev9 : (e.mkEvent i9 s5).accesses = [] := by rw [hmk]; simp [mkEv, dataAccesses, i9]
    have hacc : evs.flatMap Event.accesses =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          [⟨false, addr (a.config + 320), 8⟩, ⟨true, addr a.out, 8⟩]
        else [⟨false, addr (a.config + 320), 8⟩]) := by
      simp only [hlt, ↓reduceIte, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hev0, hev1, hev2, hev3, hev8, hev9]
      rfl
    have hcalls : (Contract.project e s6 evs).calls = [] := by
      apply calls_eq_nil_of_all
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hcall0 | exact hcall1 | exact hcall2 | exact hcall3 |
          (rw [hmk]; simp [mkEv, isCall, i8, i9])
    have hstk : (Contract.project e s6 evs).stack = 0 := by
      apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hsp1
      · rw [hmk]; exact hsp2
      · rw [hmk]; exact hsp3
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
    have hsteps : (Contract.project e s6 evs).steps =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 8 else 6) := by
      simp [Contract.project, evs, hlt]
    have hmem6 : s6.mem = s0.mem := hs6.2.1.trans hmem5
    have hafter : ∀ p, s6.mem.read8 p = m p := fun p => by rw [hmem6, hmem0 p]
    have hstatus : (s6.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW := by
      dsimp only [argReg]; rw [hs6.2.2.2.2 0#5, hs5.2.2.2.2.1]; decide
    have hguar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e s6 evs) :=
      { result := (result_overflow hge).mpr ⟨hstatus, hafter⟩
        writes := fun p hp => by
          change p ∈ Contract.dataBytes e true evs at hp
          unfold Contract.dataBytes at hp
          simp only [List.mem_filter, List.mem_flatMap] at hp
          rcases hp with ⟨⟨acc, ha, _⟩, _⟩
          have ha' : acc ∈ evs.flatMap Event.accesses ∧ acc.write = true := by
            simpa [List.mem_filter] using ha
          rw [hacc, ite_eq_right hlt] at ha'
          simp only [List.mem_singleton] at ha'
          rcases ha' with ⟨rfl, hw⟩; cases hw
        reads := fun p hp => by
          change p ∈ Contract.dataBytes e false evs at hp
          unfold Contract.dataBytes at hp
          simp only [List.mem_filter, List.mem_flatMap] at hp
          rcases hp with ⟨⟨acc, ha, hp_addr⟩, _⟩
          have ha' : acc ∈ evs.flatMap Event.accesses ∧ acc.write = false := by
            simpa [List.mem_filter] using ha
          rw [hacc, ite_eq_right hlt] at ha'
          simp only [List.mem_singleton] at ha'
          rcases ha' with ⟨rfl, _⟩
          exact hread_ok p (by simpa using hp_addr)
        unchanged := fun p _ _ _ => hafter p
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; exact Nat.zero_le _
        steps := by rw [hsteps, ite_eq_right hlt]; change 6 ≤ 8; decide
        effects := rfl }
    have hret : Contract.Returned e s6 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs6.1]
      · rw [hs6.2.2.2.1, hs5_sp]
      · intro k hk1 hk2
        have hk32 : k < 32 := by omega
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; omega
        dsimp only [argReg]
        rw [hs6.2.2.2.2 _, hs5.2.2.2.2.2 _ hk0, hs4.2.2.2.2 _,
          hs3.2.2.2.2.2 _ hk4, hs2.2.2.2.2.2 _ hk3, hs1.2.2.2.2.2 _ hk2']
      · dsimp only [argReg]
        rw [hs6.2.2.2.2 _, hs5.2.2.2.2.2 _ (by decide), hs4.2.2.2.2 _,
          hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide),
          hs1.2.2.2.2.2 _ (by decide)]
    exact ⟨s6, evs, hwalk, hacc, hcalls, hstk, hsteps, hguar, hret⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent ⟨hfix, hadm⟩
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  rcases hpub with ⟨hbase, htext, hentry_off, hsbytes, hpc, hsp, _hregs⟩
  obtain ⟨f₁', evs₁', hw1, hacc1, hc1, _, hst1, _, _⟩ := eval_fn e₁ m₁ a hent1 ⟨hfix1, hadm1⟩
  obtain ⟨f₂', evs₂', hw2, hacc2, hc2, _, hst2, _, _⟩ := eval_fn e₂ m₂ a hent2 ⟨hfix2, hadm2⟩
  rcases hex1 with ⟨ev1, hev1, hp1⟩
  rcases hex2 with ⟨ev2, hev2, hp2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hev1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hev2
  rw [hp1, hp2]
  have hfit_cfg := hent1.2.2.1
  have hu64_eq : u64At m₁ (a.config + 320) = u64At m₂ (a.config + 320) := by
    unfold u64At
    have hbyte : ∀ j < 8, byteAt m₁ (a.config + 320 + j) = byteAt m₂ (a.config + 320 + j) := by
      intro j hj
      unfold byteAt
      congr 1
      apply hnonsec
      · change Within a.config configSize (addr (a.config + 320 + j))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hfit_cfg; omega)]
        unfold configSize; omega
      · exact id
    have hb0 := hbyte 0 (by omega); have hb1_ := hbyte 1 (by omega)
    have hb2_ := hbyte 2 (by omega); have hb3_ := hbyte 3 (by omega)
    have hb4_ := hbyte 4 (by omega); have hb5_ := hbyte 5 (by omega)
    have hb6_ := hbyte 6 (by omega); have hb7_ := hbyte 7 (by omega)
    simp only [Nat.add_zero] at hb0
    simp only [readLE, Nat.add_assoc, hb0, hb1_, hb2_, hb3_, hb4_, hb5_, hb6_, hb7_]
  let e1 : Contract.Env := e₁
  let e2 : Contract.Env := e₂
  have hfilter_eq : ∀ q : Lantern.Reference.Address,
      (!decide (Contract.stack e1 q) && !decide (Contract.image e1 q)) =
      (!decide (Contract.stack e2 q) && !decide (Contract.image e2 q)) := by
    intro q
    have hstk : decide (Contract.stack e1 q) = decide (Contract.stack e2 q) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [Contract.stack, e1, e2, hsp, hsbytes]
    have himg : decide (Contract.image e1 q) = decide (Contract.image e2 q) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [Contract.image, e1, e2, hbase, htext]
    rw [hstk, himg]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change Contract.dataBytes e1 false evs₁' = Contract.dataBytes e2 false evs₂'
    unfold Contract.dataBytes
    rw [hacc1, hacc2, hu64_eq]
    split
    · exact List.filter_congr fun q _ => hfilter_eq q
    · exact List.filter_congr fun q _ => hfilter_eq q
  · change Contract.dataBytes e1 true evs₁' = Contract.dataBytes e2 true evs₂'
    unfold Contract.dataBytes
    rw [hacc1, hacc2, hu64_eq]
    split
    · exact List.filter_congr fun q _ => hfilter_eq q
    · rfl
  · rw [hc1, hc2]
  · rw [hst1, hst2, hu64_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x21000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + configSize then some (some Perm.ro, 0#8)
        else if 0x21000 ≤ p.toNat ∧ p.toNat < 0x21000 + 8 then some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs0 := (RegFile.empty.write 0#5 (addr a.config)).write 1#5 (addr a.out)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := bytes0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 40 := by
    simpa [prog, Array.length_toList, words0_size] using ofWords_code_length base words0.toList
  have hcode_loaded := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  rw [Arm64.Program.CodeLoaded] at hcode_loaded
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨hcode_loaded.1, hcode_loaded.2.1, fun i hi => ?_⟩
    have hci := hcode_loaded.2.2 i hi
    have haddr : 0x1000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x1000 + 40 := by
      have hi40 : i < 40 := by rw [hlen] at hi; exact hi
      have hpb : prog.base = 0x1000#64 := rfl
      rw [hpb, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h40 : 0x1000 + i < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h40]; omega
    have hnot1 : ¬(0x20000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x20000 + configSize) := by
      unfold configSize; omega
    have hnot2 : ¬(0x21000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x21000 + 8) := by omega
    have hnot1' : ¬(0x20000 ≤ (prog.base.toNat + i) % 2 ^ 64 ∧
        (prog.base.toNat + i) % 2 ^ 64 < 0x20000 + configSize) := by
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] using hnot1
    have hnot2' : ¬(0x21000 ≤ (prog.base.toNat + i) % 2 ^ 64 ∧
        (prog.base.toNat + i) % 2 ^ 64 < 0x21000 + 8) := by
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] using hnot2
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]
      simp only [hnot1, hnot2, ↓reduceIte]
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hci
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by decide, by unfold Fits configSize a; decide, by unfold Fits a; decide,
      by unfold Apart configSize a; decide⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 40 from rfl]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, a, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x21000 ≤ p.toNat ∧ p.toNat < 0x21000 + 8 at hw
        unfold Contract.image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + configSize at hp
        have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
          dsimp only [mem]
          simp [hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]
        decide
      writePerm := fun p hp => by
        change 0x21000 ≤ p.toNat ∧ p.toNat < 0x21000 + 8 at hp
        have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + configSize) := by
          unfold configSize; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]
          simp [hnot_ro, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]
        decide }

end Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars

namespace Lantern.ARM64.lantern_compute_max_request_data_column_sidecars

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeMaxRequestDataColumnSidecars.Args :=
  Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.ComputeMaxRequestDataColumnSidecars.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars.stepBound

theorem equal :
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars.equal

theorem publicTrace :
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compute_max_request_data_column_sidecars.nonVacuity

end Lantern.ARM64.lantern_compute_max_request_data_column_sidecars
