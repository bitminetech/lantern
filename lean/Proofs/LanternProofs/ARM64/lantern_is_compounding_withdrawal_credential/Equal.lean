import LanternReference.IsCompoundingWithdrawalCredential
import LanternModels.ARM64.lantern_is_compounding_withdrawal_credentialImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_compounding_withdrawal_credential`.
-/
namespace Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.IsCompoundingWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 6

def imageWords : List (BitVec 32) := words0.toList

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.prog = Arm64.Program.ofWords e.base imageWords ∧
  e.mkEvent = mkEvent

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false
private def i2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE
private def i3 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode words0[0] = some i0 := by decide
private theorem dec1 : decode words0[1] = some i1 := by decide
private theorem dec2 : decode words0[2] = some i2 := by decide
private theorem dec3 : decode words0[3] = some i3 := by decide
private theorem dec4 : decode words0[4] = some i4 := by decide
private theorem dec5 : decode words0[5] = some i5 := by decide

private theorem addr_within_sub {base n off k : Nat} (hfit : Fits base n)
    (hoff : off + k ≤ n) {j : Nat} (hj : j < k) :
    Within base n (addr base + BitVec.ofNat 64 (off + j)) := by
  unfold Within
  have hbase64 : base < 2 ^ 64 := by unfold Fits at hfit; omega
  have hoj64 : off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  have hsum64 : base + (off + j) < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbase64, Nat.mod_eq_of_lt hoj64, Nat.mod_eq_of_lt hsum64]
  omega

private theorem allPerm_of_forall {m : Arm64.Memory} {p : Option Perm → Bool} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, p (m.perm (base + BitVec.ofNat 64 j)) = true) →
      m.allPerm p base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  simp only [Arm64.Memory.canWrite]
  apply allPerm_of_forall 8
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem perm_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.perm, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simp [Arm64.Memory.perm, Arm64.Memory.write8, hpa]

private theorem isLazyFree_write8_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (hf : m.isLazyFree p = false) : (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa, ite_false]
    exact hf

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp [Arm64.Memory.write64, perm_write8]

private theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (hf : m.isLazyFree p = false) : (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
      (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
        (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ hf)))))))

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8]

private theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (hne : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8, hne]

private theorem read8_write64_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (p : BitVec 64) (hOut : ¬Within base 8 p) :
    (m.write64 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hOut
    rw [heq]
    have hsub := addr_within_sub hFits (off := 0) (by omega) hj
    simpa [Nat.zero_add] using hsub
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hNe 7 (by omega)), read8_write8_ne _ _ (hNe 6 (by omega)),
    read8_write8_ne _ _ (hNe 5 (by omega)), read8_write8_ne _ _ (hNe 4 (by omega)),
    read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (hNe 0 (by omega))]

private theorem read8_write64_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hAddr : ∀ k : Nat, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hInj : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [hAddr k] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
    omega
  simp only [Arm64.Memory.write64]
  have h01234567 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h01234567 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      BitVec.add_zero, show addr (base + 0) = addr base from rfl,
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr base + 1#64 = addr (base + 1) from hAddr 1,
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr base + 2#64 = addr (base + 2) from hAddr 2,
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      show addr base + 3#64 = addr (base + 3) from hAddr 3,
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      show addr base + 4#64 = addr (base + 4) from hAddr 4,
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      show addr base + 5#64 = addr (base + 5) from hAddr 5,
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      show addr base + 6#64 = addr (base + 6) from hAddr 6,
      read8_write8_eq]
  · rw [show addr base + 7#64 = addr (base + 7) from hAddr 7,
      read8_write8_eq]

private theorem readLE_write64 (m : Arm64.Memory) (a : Nat) (ha : Fits a 8) (v : BitVec 64) :
    readLE (fun p => (m.write64 (addr a) v).read8 p) a 8 = v.toNat := by
  have b (i : Nat) (hi : i < 8) :
      (byteAt (fun p => (m.write64 (addr a) v).read8 p) (a + i)).toNat =
        (v.toNat / 256 ^ i) % 256 := by
    have hr := read8_write64_byte m a ha v i hi
    show ((m.write64 (addr a) v).read8 (addr (a + i))).toNat = _
    rw [hr]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ (8 * i) : Nat) = 256 ^ i by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have b0 := b 0 (by omega); have b1 := b 1 (by omega)
  have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega)
  have b6 := b 6 (by omega); have b7 := b 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  omega

private theorem addWithCarry32_sub2_z (b : BitVec 8) :
    (AddWithCarry32 (b.zeroExtend 32) (~~~2#32) true).2.z = decide (b = 2#8) := by
  unfold AddWithCarry32
  dsimp only
  by_cases h : b = 2#8
  · subst h; decide
  · have hne : (1#33 + (4294967293#33 + b.setWidth 33)).truncate 32 ≠ 0#32 := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      have hb : b.toNat < 256 := b.isLt
      have h1 := congrArg BitVec.toNat heq
      change ((1#33 + (4294967293#33 + b.setWidth 33)).setWidth 32).toNat = (0#32).toNat at h1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 33)] at h1
      rw [show (2#8 : BitVec 8).toNat = 2 from rfl]
      omega
    simp [hne, h]

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State)
    (hcan : s.mem.canRead (s.readReg64 (.gpr 0#5)) 1 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 2#5) = (s.mem.read8 (s.readReg64 (.gpr 0#5))).zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i0 s =
      (s.writeReg .W32 (.gpr 2#5) ((s.mem.read8 (s.readReg64 (.gpr 0#5))).zeroExtend 64)).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Arm64.Memory.readSized]
    simp only [BitVec.add_zero, hcan, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [heq]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 2#5)
      (((s.mem.read8 (s.readReg64 (.gpr 0#5))).zeroExtend 64).truncate 32 |>.zeroExtend 64)).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    have hb : (s.mem.read8 (s.readReg64 (.gpr 0#5))).toNat < 256 := (s.mem.read8 _).isLt
    change ((((s.mem.read8 (s.readReg64 (.gpr 0#5))).setWidth 64).setWidth 32).setWidth 64).toNat = _
    simp only [BitVec.toNat_setWidth]
    omega
  · intro k hk
    change (s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) (b : BitVec 8)
    (hx2 : s.readReg64 (.gpr 2#5) = b.zeroExtend 64) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧
    s'.pstate.z = decide (b = 2#8) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i1 s =
      (s.setPState (AddWithCarry32 (b.zeroExtend 32) (~~~2#32) true).2).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm, evalAddSub,
      Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC]
    rw [hx2]
    have hx32 : (BitVec.zeroExtend 64 ((b.zeroExtend 64).truncate 32)).truncate 32 = b.zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      have hb : b.toNat < 256 := b.isLt
      change (((b.setWidth 64).setWidth 32).setWidth 64 |>.setWidth 32).toNat = (b.setWidth 32).toNat
      simp only [BitVec.toNat_setWidth]
      omega
    have hy32 : ((2#12 : BitVec 12).zeroExtend 64).truncate 32 = 2#32 := by decide
    have hif : (if false then (2#12 : BitVec 12).zeroExtend 64 <<< 12 else (2#12 : BitVec 12).zeroExtend 64) =
        (2#12 : BitVec 12).zeroExtend 64 := rfl
    rw [hif, hx32, hy32]
    simp only [ite_true]
  rw [heq]
  refine ⟨rfl, ?_, fun _ => rfl, rfl, rfl, rfl⟩
  exact addWithCarry32_sub2_z b

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 3#5) = (if s.pstate.z then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i2 s =
      (s.writeReg64 (.gpr 3#5) (if s.pstate.z then 1#64 else 0#64)).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execCondSelect, ConditionHolds,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC]
    by_cases hz : s.pstate.z <;> simp [hz] <;> rfl
  rw [heq]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State)
    (hcan : s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem.write64 (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 3#5)) ∧
    s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i3 s =
      { s with
        mem := s.mem.write64 (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 3#5))
        pc := s.pc + 4#64 } := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Arm64.Memory.writeSized,
      Arm64.State.advancePC, Arm64.State.setMem]
    simp only [BitVec.add_zero, hcan, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [heq]
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i4 s = (s.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i4, execMoveWide, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC]
    rfl
  rw [heq]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
  · intro k hk
    change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i5 s = s.setPC (s.readReg64 (.gpr 30#5)) := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5]
  rw [heq]
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hentry : spec.entry m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length = 6 ∧
      f.mem = e.state.mem.write64 (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      Returned e f ∧
      dataBytes e false evs =
        [e.state.readReg64 (argReg 0)].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun k => e.state.readReg64 (argReg 1) + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 := by
  rcases hfix with ⟨htext, hentryOff, hprog, hmkEv⟩
  have hloaded : e.prog.CodeLoaded e.state.mem := hadm.loaded
  have hcode_len : e.prog.code.length = 24 := by
    rw [hprog]; exact ofWords_code_length e.base imageWords
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hentryOff]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.withdrawal_credentials := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg] using h
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg] using h
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hprog, hpc0]
    exact (fetch_word_at e.base words0 e.state.mem (hprog ▸ hloaded) ⟨0, by decide⟩).trans
      (by simp [dec0])
  have hcan0 : e.state.mem.canRead (e.state.readReg64 (.gpr 0#5)) 1 = true := by
    rw [hx0]
    exact hadm.readPerm (addr a.withdrawal_credentials) (by
      show Within a.withdrawal_credentials 32 (addr a.withdrawal_credentials)
      have h := addr_within_sub hentry.2.1 (off := 0) (by omega) (show 0 < 32 by omega)
      simpa using h)
  -- Step 0
  let s1 := e.prog.evalInst i0 e.state
  obtain ⟨hpc1_rel, hx2_1, hother1, hmem1, hsp1, hst1⟩ := step_i0 e.prog e.state hcan0
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    change (e.prog.evalInst i0 e.state).pc = _
    rw [hpc1_rel, hpc0, BitVec.add_assoc]; rfl
  have hload1 : e.prog.CodeLoaded s1.mem := by
    change e.prog.CodeLoaded (e.prog.evalInst i0 e.state).mem
    rw [hmem1]; exact hloaded
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog, hpc1]
    exact (fetch_word_at e.base words0 s1.mem (hprog ▸ hload1) ⟨1, by decide⟩).trans
      (by simp [dec1])
  have hx2_1' : s1.readReg64 (.gpr 2#5) = (m (addr a.withdrawal_credentials)).zeroExtend 64 := by
    change (e.prog.evalInst i0 e.state).readReg64 (.gpr 2#5) = _
    rw [hx2_1, hx0, hadm.memory]
  have hx1_1 : s1.readReg64 (.gpr 1#5) = addr a.out := by
    change (e.prog.evalInst i0 e.state).readReg64 (.gpr 1#5) = _
    rw [hother1 1#5 (by decide), hx1]
  -- Step 1
  let s2 := e.prog.evalInst i1 s1
  obtain ⟨hpc2_rel, hz2, hother2, hmem2, hsp2, hst2⟩ := step_i1 e.prog s1 (m (addr a.withdrawal_credentials)) hx2_1'
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    change (e.prog.evalInst i1 s1).pc = _
    rw [hpc2_rel, hpc1, BitVec.add_assoc]; rfl
  have hload2 : e.prog.CodeLoaded s2.mem := by
    change e.prog.CodeLoaded (e.prog.evalInst i1 s1).mem
    rw [hmem2]; exact hload1
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog, hpc2]
    exact (fetch_word_at e.base words0 s2.mem (hprog ▸ hload2) ⟨2, by decide⟩).trans
      (by simp [dec2])
  have hz2' : s2.pstate.z = isCompoundingBool m a := by
    change (e.prog.evalInst i1 s1).pstate.z = _
    rw [hz2, isCompoundingBool_eq]
  have hx1_2 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    change (e.prog.evalInst i1 s1).readReg64 (.gpr 1#5) = _
    rw [hother2 1#5, hx1_1]
  -- Step 2
  let s3 := e.prog.evalInst i2 s2
  obtain ⟨hpc3_rel, hx3_3, hother3, hmem3, hsp3, hst3⟩ := step_i2 e.prog s2
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    change (e.prog.evalInst i2 s2).pc = _
    rw [hpc3_rel, hpc2, BitVec.add_assoc]; rfl
  have hload3 : e.prog.CodeLoaded s3.mem := by
    change e.prog.CodeLoaded (e.prog.evalInst i2 s2).mem
    rw [hmem3]; exact hload2
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hprog, hpc3]
    exact (fetch_word_at e.base words0 s3.mem (hprog ▸ hload3) ⟨3, by decide⟩).trans
      (by simp [dec3])
  have hx3_3' : s3.readReg64 (.gpr 3#5) = (if isCompoundingBool m a then 1#64 else 0#64) := by
    change (e.prog.evalInst i2 s2).readReg64 (.gpr 3#5) = _
    rw [hx3_3, hz2']
  have hx1_3 : s3.readReg64 (.gpr 1#5) = addr a.out := by
    change (e.prog.evalInst i2 s2).readReg64 (.gpr 1#5) = _
    rw [hother3 1#5 (by decide), hx1_2]
  have hmem3_eq : s3.mem = e.state.mem := by
    change (e.prog.evalInst i2 s2).mem = _
    rw [hmem3, show s2.mem = s1.mem from hmem2]; exact hmem1
  have hcan3 : s3.mem.canWrite (s3.readReg64 (.gpr 1#5)) 8 = true := by
    rw [hx1_3, hmem3_eq]
    apply canWrite8_of_canWrite1
    intro j hj
    have hsub := addr_within_sub hentry.2.2.2.1 (off := 0) (by omega) hj
    simp only [Nat.zero_add] at hsub
    exact (hadm.writePerm _ hsub).2
  -- Step 3
  let s4 := e.prog.evalInst i3 s3
  obtain ⟨hpc4_rel, hother4, hmem4, hsp4, hst4⟩ := step_i3 e.prog s3 hcan3
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    change (e.prog.evalInst i3 s3).pc = _
    rw [hpc4_rel, hpc3, BitVec.add_assoc]; rfl
  have hmem4_eq : s4.mem = e.state.mem.write64 (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) := by
    change (e.prog.evalInst i3 s3).mem = _
    rw [hmem4, hmem3_eq, hx1_3, hx3_3']
  have hload4 : e.prog.CodeLoaded s4.mem := by
    unfold Arm64.Program.CodeLoaded at hloaded ⊢
    rcases hloaded with ⟨hb4, hwrap, hbytes⟩
    refine ⟨hb4, hwrap, fun idx hidx => ?_⟩
    have hidx24 : idx < 24 := by rwa [hcode_len] at hidx
    have hbase_eq : e.prog.base = e.base := by rw [hprog]; rfl
    have hnotw : ¬Within a.out 8 (e.prog.base + BitVec.ofNat 64 idx) := by
      intro hwin
      apply hadm.dataApart (e.prog.base + BitVec.ofNat 64 idx) hwin
      show image e (e.prog.base + BitVec.ofNat 64 idx)
      unfold image Within
      rw [hbase_eq, htext]
      have hwrap' : e.base.toNat + 24 ≤ 2 ^ 64 := by
        rw [hbase_eq, hcode_len] at hwrap
        exact hwrap
      have hidx64 : idx < 2 ^ 64 := by omega
      have hsum64 : e.base.toNat + idx < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt hsum64]
      change e.base.toNat ≤ e.base.toNat + idx ∧ e.base.toNat + idx < e.base.toNat + bytes0.size
      have hbs : bytes0.size = 24 := rfl
      omega
    have hpt := hbytes idx hidx
    have hlf : e.state.mem.isLazyFree (e.base + BitVec.ofNat 64 idx) = false := by
      simpa [hbase_eq] using hpt.2.2
    rw [hmem4_eq, hbase_eq, read8_write64_outside _ a.out hentry.2.2.2.1 _ _ (by simpa [hbase_eq] using hnotw),
      perm_write64]
    refine ⟨?_, ?_, isLazyFree_write64_false _ _ _ _ hlf⟩
    · simpa [hbase_eq] using hpt.1
    · simpa [hbase_eq] using hpt.2.1
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hprog, hpc4]
    exact (fetch_word_at e.base words0 s4.mem (hprog ▸ hload4) ⟨4, by decide⟩).trans
      (by simp [dec4])
  -- Step 4
  let s5 := e.prog.evalInst i4 s4
  obtain ⟨hpc5_rel, hx0_5, hother5, hmem5, hsp5, hst5⟩ := step_i4 e.prog s4
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    change (e.prog.evalInst i4 s4).pc = _
    rw [hpc5_rel, hpc4, BitVec.add_assoc]; rfl
  have hload5 : e.prog.CodeLoaded s5.mem := by
    change e.prog.CodeLoaded (e.prog.evalInst i4 s4).mem
    rw [hmem5]; exact hload4
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hprog, hpc5]
    exact (fetch_word_at e.base words0 s5.mem (hprog ▸ hload5) ⟨5, by decide⟩).trans
      (by simp [dec5])
  -- Step 5
  let s6 := e.prog.evalInst i5 s5
  obtain ⟨hpc6_rel, hother6, hmem6, hsp6, hst6⟩ := step_i5 e.prog s5
  have hrun0 : e.state.status = .Running := hadm.running
  have hrun1 : s1.status = .Running := by change (e.prog.evalInst i0 e.state).status = _; rw [hst1, hrun0]
  have hrun2 : s2.status = .Running := by change (e.prog.evalInst i1 s1).status = _; rw [hst2, hrun1]
  have hrun3 : s3.status = .Running := by change (e.prog.evalInst i2 s2).status = _; rw [hst3, hrun2]
  have hrun4 : s4.status = .Running := by change (e.prog.evalInst i3 s3).status = _; rw [hst4, hrun3]
  have hrun5 : s5.status = .Running := by change (e.prog.evalInst i4 s4).status = _; rw [hst5, hrun4]
  have hrun6 : s6.status = .Running := by change (e.prog.evalInst i5 s5).status = _; rw [hst6, hrun5]
  let evs : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2,
     e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
  have hwalk : DWalk e.prog e.mkEvent 0 e.state s6 evs :=
    .step hrun0 hf0 (by simp [isReturn, i0])
      (.step hrun1 hf1 (by simp [isReturn, i1])
        (.step hrun2 hf2 (by simp [isReturn, i2])
          (.step hrun3 hf3 (by simp [isReturn, i3])
            (.step hrun4 hf4 (by simp [isReturn, i4])
              (.last hrun5 hf5 (by simp [isReturn, i5]) hrun6)))))
  have hmem6_eq : s6.mem = e.state.mem.write64 (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) := by
    change (e.prog.evalInst i5 s5).mem = _
    rw [hmem6, show s5.mem = s4.mem from hmem5, hmem4_eq]
  have hx0_6 : s6.readReg64 (argReg 0) = 0#64 := by
    change (e.prog.evalInst i5 s5).readReg64 (.gpr 0#5) = _
    rw [hother6 0#5]; exact hx0_5
  have hret : Returned e s6 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (e.prog.evalInst i5 s5).pc = _
      rw [hpc6_rel, hother5 30#5 (by decide), hother4 30#5, hother3 30#5 (by decide),
        hother2 30#5, hother1 30#5 (by decide)]
      rfl
    · change (e.prog.evalInst i5 s5).sp = _
      rw [hsp6, show s5.sp = s4.sp from hsp5, hsp4, show s3.sp = s2.sp from hsp3,
        show s2.sp = s1.sp from hsp2, hsp1]
    · intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change (e.prog.evalInst i5 s5).readReg64 (.gpr (BitVec.ofNat 5 k)) =
        e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hother6 _, hother5 _ hne0, hother4 _, hother3 _ hne3, hother2 _, hother1 _ hne2]
    · change (e.prog.evalInst i5 s5).readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
      rw [hother6 18#5, hother5 18#5 (by decide), hother4 18#5, hother3 18#5 (by decide),
        hother2 18#5, hother1 18#5 (by decide)]
  have hsp_eqs : s1.sp = e.state.sp ∧ s2.sp = e.state.sp ∧ s3.sp = e.state.sp ∧
      s4.sp = e.state.sp ∧ s5.sp = e.state.sp :=
    ⟨hsp1, by rw [show s2.sp = s1.sp from hsp2, hsp1],
     by rw [show s3.sp = s2.sp from hsp3, show s2.sp = s1.sp from hsp2, hsp1],
     by rw [hsp4, show s3.sp = s2.sp from hsp3, show s2.sp = s1.sp from hsp2, hsp1],
     by rw [show s5.sp = s4.sp from hsp5, hsp4, show s3.sp = s2.sp from hsp3, show s2.sp = s1.sp from hsp2, hsp1]⟩
  have hreads : dataBytes e false evs =
      [e.state.readReg64 (argReg 0)].filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [dataBytes, evs]
    rw [hmkEv]
    simp [mkEvent, dataAccesses, i0, i1, i2, i3, i4, i5, evalAddrMode,
      DataAccess.addresses, MemWidth.bytes, Arm64.State.readReg64, argReg]
  have hwrites : dataBytes e true evs =
      ((List.range 8).map (fun k => e.state.readReg64 (argReg 1) + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [dataBytes, evs]
    rw [hmkEv]
    simp [mkEvent, dataAccesses, i0, i1, i2, i3, i4, i5, evalAddrMode,
      DataAccess.addresses, MemWidth.bytes, argReg, hx1_3, hx1]
  have hcalls : calls e evs = [] := by
    simp only [calls, evs, List.filterMap_cons, List.filterMap_nil, hmkEv, mkEvent,
      i0, i1, i2, i3, i4, i5, Option.map_none]
  have hstack : stackUse e evs = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmkEv, mkEvent, hsp_eqs]
  refine ⟨s6, evs, hwalk, rfl, hmem6_eq, hx0_6, hret, hreads, hwrites, hcalls, hstack⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨hfix, hadm_base⟩
  obtain ⟨f, evs, hwalk, hlen, hmem, hx0, hret, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hfix hadm_base hentry
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk' hwalk
  refine ⟨?_, hret⟩
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := ?_
      calls := ?_
      stack := ?_
      steps := ?_
      effects := ?_ }
  · refine ⟨?_, ?_⟩
    · simp [project, hx0, Status.OK]
    · simp only [HoldsU64, project]
      refine ⟨by split <;> decide, ?_⟩
      rw [hmem]
      change readLE (fun p => (e.state.mem.write64 (addr a.out)
        (if isCompoundingBool m a then 1#64 else 0#64)).read8 p) a.out 8 = _
      rw [readLE_write64 _ _ hentry.2.2.2.1]
      split <;> simp
  · intro p hp
    simp only [project, hwrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hx1 : e.state.readReg64 (argReg 1) = addr a.out := by
      have h := hadm_base.argRegs 1 (by simp [argsList])
      simpa [argsList] using h
    rw [hx1]
    left
    have hsub := addr_within_sub hentry.2.2.2.1 (off := 0) (by omega) hk
    simpa only [Nat.zero_add, spec, writable] using hsub
  · intro p hp
    simp only [project, hreads, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, _⟩
    have hx0' : e.state.readReg64 (argReg 0) = addr a.withdrawal_credentials := by
      have h := hadm_base.argRegs 0 (by simp [argsList])
      simpa [argsList] using h
    rw [hx0']
    left
    have hsub := addr_within_sub hentry.2.1 (off := 0) (by omega) (show 0 < 32 by omega)
    simpa only [Nat.zero_add, spec, readable, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hsub
  · intro p hnw _ _
    simp only [project]
    rw [hmem]
    have hnw' : ¬Within a.out 8 p := hnw
    rw [read8_write64_outside _ _ hentry.2.2.2.1 _ _ hnw']
    exact hadm_base.memory p
  · intro _ p hst; cases hst
  · intro _; rfl
  · intro c hc; simp only [project, hcalls] at hc; cases hc
  · simp only [project, hstack]; exact Nat.le_refl _
  · simp only [project, hlen, stepBound]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base⟩
  rcases hadm2 with ⟨hfix2, hadm2_base⟩
  obtain ⟨f1', evs1, hwalk1, hlen1, _, _, _, hreads1, hwrites1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base he1
  obtain ⟨f2', evs2, hwalk2, hlen2, _, _, _, hreads2, hwrites2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1' hwalk1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2' hwalk2
  rcases hpub with ⟨hbase, htext, _, hstkBytes, _, hsp, hregs⟩
  have hx0 : e₁.state.readReg64 (argReg 0) = e₂.state.readReg64 (argReg 0) :=
    hregs 0 (Or.inl (by decide))
  have hx1 : e₁.state.readReg64 (argReg 1) = e₂.state.readReg64 (argReg 1) :=
    hregs 1 (Or.inl (by decide))
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro xs
    congr 1
    funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, hsp, hstkBytes]
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      rw [decide_eq_decide]; simp [image, hbase, htext]
    rw [hs, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hx0]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hx1]; exact hfilt_eq _
  · simp [project, hcalls1, hcalls2]
  · rfl
  · simp [project, hlen1, hlen2]

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wArgs : Args := ⟨0x200000, 0x200100⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase imageWords
private def wMem : Arm64.Memory :=
  let m0 := mkCodeMem wBase wProg
  { cells := fun p =>
      if Within wArgs.withdrawal_credentials 32 p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else m0.cells p }

private def wState : Arm64.State :=
  { sp := 0x10000#64
    pc := wBase
    regs := ⟨fun r =>
      if r = 0#5 then addr wArgs.withdrawal_credentials
      else if r = 1#5 then addr wArgs.out
      else 0#64⟩
    mem := wMem
    status := .Running }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName := fun _ => ""
  mkEvent := mkEvent
  stackBytes := 0
  entryOffset := 0

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, fun p => wMem.read8 p, wArgs, ?_, ?_, ?_⟩
  · show entry (fun p => wMem.read8 p) wArgs
    unfold entry Fits Apart wArgs
    decide
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine
      { loaded := ?_
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp only [stack, wEnv, wState] at hp
          omega
        dataApart := ?_
        stackPerm := fun p hp => by
          simp only [stack, wEnv, wState] at hp
          omega
        readPerm := ?_
        writePerm := ?_ }
    · have hbaseLoad := mkCodeMem_codeLoaded wBase words0 (by decide) (by decide)
      unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
      rcases hbaseLoad with ⟨hb4, hwrap, hbytes⟩
      refine ⟨hb4, hwrap, fun idx hidx => ?_⟩
      have hidx24 : idx < 24 := by
        have hlen : wEnv.prog.code.length = 24 := by decide
        rwa [hlen] at hidx
      have hnot_wc : ¬Within wArgs.withdrawal_credentials 32 (wBase + BitVec.ofNat 64 idx) := by
        intro hwin
        unfold Within wArgs at hwin
        dsimp only at hwin
        have h1 : (wBase + BitVec.ofNat 64 idx).toNat = 0x1000 + idx := by
          simp [wBase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
          omega
        omega
      have hnot_out : ¬Within wArgs.out 8 (wBase + BitVec.ofNat 64 idx) := by
        intro hwin
        unfold Within wArgs at hwin
        dsimp only at hwin
        have h1 : (wBase + BitVec.ofNat 64 idx).toNat = 0x1000 + idx := by
          simp [wBase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
          omega
        omega
      have hpt := hbytes idx hidx
      have hcell : wMem.cells (wBase + BitVec.ofNat 64 idx) =
          (mkCodeMem wBase wProg).cells (wBase + BitVec.ofNat 64 idx) := by
        simp [wMem, hnot_wc, hnot_out]
      change (wMem.read8 (wBase + BitVec.ofNat 64 idx) = wProg.code[idx] ∧
        wMem.perm (wBase + BitVec.ofNat 64 idx) = some Perm.rx ∧
        wMem.isLazyFree (wBase + BitVec.ofNat 64 idx) = false)
      refine ⟨?_, ?_, ?_⟩
      · simp only [Arm64.Memory.read8, hcell]; exact hpt.1
      · simp only [Arm64.Memory.perm, hcell]; exact hpt.2.1
      · simp only [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2
    · intro p hw hc
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw
      dsimp only at hw
      unfold image Within at hc
      have hwb : wEnv.base.toNat = 0x1000 := by decide
      have hbs : wEnv.textBytes = 24 := rfl
      rw [hwb, hbs] at hc
      omega
    · intro p hp
      change Within wArgs.withdrawal_credentials 32 p at hp
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hmemRw.1, hmemRw.2]
      rfl
    · intro p hp
      change Within wArgs.out 8 p at hp
      have hnot_wc : ¬Within wArgs.withdrawal_credentials 32 p := by
        intro hwc
        unfold Within wArgs at hp hwc
        dsimp only at hp hwc
        omega
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp, hnot_wc, ite_false, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Witness

end Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential

namespace Lantern.ARM64.lantern_is_compounding_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsCompoundingWithdrawalCredential.Args :=
  Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsCompoundingWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.IsCompoundingWithdrawalCredential.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.IsCompoundingWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsCompoundingWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.nonVacuity

end Lantern.ARM64.lantern_is_compounding_withdrawal_credential
