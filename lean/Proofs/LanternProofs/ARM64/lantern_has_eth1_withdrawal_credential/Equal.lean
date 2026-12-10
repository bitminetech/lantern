import LanternReference.HasEth1WithdrawalCredential
import LanternModels.ARM64.lantern_has_eth1_withdrawal_credentialImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_has_eth1_withdrawal_credential` on ARM64 (`Armv8.0-A`, AAPCS64),
across forks `capella`..`gloas`, both presets (`mainnet`, `minimal`), and all 3 OSes
(`linux`, `windows`, `macos`), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasEth1WithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev Args := Lantern.Reference.HasEth1WithdrawalCredential.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := if isCall inst then some s.pc else none }

def HasImage (e : Contract.Env) (_v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 24 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 48#64)
private def i1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false
private def i2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE
private def i3 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec_1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec_2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec_3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec_4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec_5 : Arm64.decode words0[5] = some i5 := by decide

private theorem fetchAt (e : Env) (m : Arm64.Memory) (idx : Nat) (hIdx : idx < 6)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = Arm64.decode words0[idx] := by
  rw [hProg]
  exact fetch_word_at e.base words0 m hLoad ⟨idx, hIdx⟩

/-! ## Memory, BitVec, and Flag Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem addr_within_sub {base len off k j : Nat} (hFits : Fits base len)
    (hOff : off + k ≤ len) (hj : j < k) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)]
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

private theorem allNoLazyFree_of_canRead1 {m : Arm64.Memory} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, m.canRead (base + BitVec.ofNat 64 j) 1 = true) →
      m.allNoLazyFree base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨?_, allNoLazyFree_of_canRead1 n fun j hj => ?_⟩
    · have h0 := h 0 (by omega)
      simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true,
        Bool.and_true, BitVec.add_zero] at h0
      exact h0.2
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      exact h (j + 1) (by omega)

private theorem canRead8_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 8 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 8 fun j hj => ?_, allNoLazyFree_of_canRead1 8 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  apply allPerm_of_forall 8
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem regFile_read_write_same (rf : RegFile) (r : BitVec 5) (v : BitVec 64) :
    (rf.write r v).read r = v := by
  simp [RegFile.write, RegFile.read]

private theorem regFile_read_write_ne (rf : RegFile) {r r' : BitVec 5} (v : BitVec 64) (hne : r ≠ r') :
    (rf.write r' v).read r = rf.read r := by
  simp [RegFile.write, RegFile.read, hne]

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

private theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, h]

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
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    unfold Arm64.Memory.isLazyFree Arm64.Memory.write8
    cases hc : m.rawPerm p <;> simp
  · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa] using h

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

private theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
      (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))))))

private theorem read8_write64_outside (m : Arm64.Memory) {base : Nat} (hFits : Fits base 8)
    (v : BitVec 64) (p : BitVec 64) (hNot : ¬Within base 8 p) :
    (m.write64 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hNot
    rw [heq, addr_add_nat]
    unfold Within
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)]
    omega
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hNe 7 (by omega)), read8_write8_ne _ _ (hNe 6 (by omega)),
    read8_write8_ne _ _ (hNe 5 (by omega)), read8_write8_ne _ _ (hNe 4 (by omega)),
    read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (by simpa using hNe 0 (by omega))]

private theorem read8_write64_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hInj : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [addr_add_nat] at heq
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
      show addr (base + 0) = addr base + 0#64 by simp, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr (base + 1) = addr base + 1#64 by exact (addr_add_nat base 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (addr_add_nat base 2).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      show addr (base + 3) = addr base + 3#64 by exact (addr_add_nat base 3).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      show addr (base + 4) = addr base + 4#64 by exact (addr_add_nat base 4).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      show addr (base + 5) = addr base + 5#64 by exact (addr_add_nat base 5).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      show addr (base + 6) = addr base + 6#64 by exact (addr_add_nat base 6).symm, read8_write8_eq]
  · rw [show addr (base + 7) = addr base + 7#64 by exact (addr_add_nat base 7).symm, read8_write8_eq]

private theorem holdsU64_write64 (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (b : Bool) :
    HoldsU64 (m.write64 (addr base) (if b then 1#64 else 0#64)).read8 base (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  change u64At (fun p => (m.write64 (addr base) (if b then 1#64 else 0#64)).read8 p) base =
    if b then 1 else 0
  have hb : ∀ j < 8, (byteAt (fun p => (m.write64 (addr base) (if b then 1#64 else 0#64)).read8 p)
      (base + j)).toNat = ((if b then 1#64 else 0#64).extractLsb' (8 * j) 8).toNat := fun j hj => by
    simp only [byteAt, read8_write64_byte m base hFits _ j hj]; rfl
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  cases b <;> decide

private theorem truncate_32_zeroExtend_64_32 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b))) =
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) := by
  revert b; decide

private theorem zeroExtend_truncate_32_64 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = BitVec.zeroExtend 64 b := by
  revert b; decide

private theorem cmp_w32_one_z (b : BitVec 8) :
    ConditionHolds .NE (AddWithCarry32 (BitVec.zeroExtend 32 b) (~~~1#32) true).2 =
      !decide (b = 0x01#8) := by
  revert b; decide

/-! ## Symbolic Execution & Trace Projection -/

private def nonStackImageFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq {e₁ e₂ : Contract.Env} (hpub : Contract.SamePublic e₁ e₂) :
    ∀ p, nonStackImageFilter e₁ p = nonStackImageFilter e₂ p := by
  intro p
  rcases hpub with ⟨hbase, htext, _hent, hstk, _hpc, hsp, _hreg⟩
  simp only [nonStackImageFilter, Contract.stack, Contract.image, Within, hbase, htext, hstk, hsp]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hfix : fixEnv e) (hent : spec.entry m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if hasEth1Bool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ (Contract.project e f evs).writes, spec.writable m a p) ∧
      (∀ p ∈ (Contract.project e f evs).reads, spec.readable m a p ∨ spec.writable m a p) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).stack = 0 ∧
      evs.length = 6 ∧
      Returned e f ∧
      ((Contract.project e f evs).reads = [addr (a.validator + 48)].filter (nonStackImageFilter e) ∧
       (Contract.project e f evs).writes = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
       (Contract.project e f evs).calls = [] ∧
       (Contract.project e f evs).effects = [] ∧
       (Contract.project e f evs).steps = 6) := by
  rcases hfix with ⟨_, _, hProg, hText, hEntOff, hMkEv⟩
  have hLoad0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  have hPC0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hEntOff]
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.validator := by
    simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  rcases hent with ⟨_, hVFits, _, hOFits, _⟩
  have hValRead1 : e.state.mem.canRead (addr (a.validator + 48)) 1 = true := by
    have hw : spec.readable m a (addr (a.validator + 48)) := by
      change Within a.validator 128 (addr (a.validator + 48))
      simpa using addr_within_sub hVFits (off := 48) (k := 1) (by omega) (j := 0) (by omega)
    exact hadm.readPerm _ hw
  have hOutWrite8 : e.state.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) (j := j) hj
    exact (hadm.writePerm _ hw).2
  have hAddr48 : addr a.validator + 48#64 = addr (a.validator + 48) := by
    simpa using addr_add_nat a.validator 48
  -- Step 0: ldrb w2, [x0, #0x30]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPC0, ← dec_0]; exact fetchAt e e.state.mem 0 (by omega) hProg hLoad0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  let credByte : BitVec 8 := m (addr (a.validator + 48))
  have hMemCred : e.state.mem.read8 (addr (a.validator + 48)) = credByte :=
    hadm.memory (addr (a.validator + 48))
  have hRead1 : e.state.mem.readSized .B8 false (addr (a.validator + 48)) =
      BitVec.zeroExtend 64 credByte := by
    simp [Arm64.Memory.readSized, hMemCred]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 2#5 (BitVec.zeroExtend 64 credByte),
      pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hX0,
      hAddr48, MemWidth.bytes, hValRead1, hRead1, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, zeroExtend_truncate_32_64, hPC0, BitVec.add_assoc]
    rfl
  -- Step 1: cmp w2, #1 (SUBS wzr, w2, #1)
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], show s1.mem = e.state.mem by rw [s1_eq], ← dec_1]
    exact fetchAt e e.state.mem 1 (by omega) hProg hLoad0
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s1_w2 : s1.readReg .W32 (.gpr 2#5) = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 credByte) := by
    rw [s1_eq]; simp [Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.readReg64, regFile_read_write_same]
  have s2_eq : s2 = { s1 with
      pstate := (AddWithCarry32 (BitVec.zeroExtend 32 credByte) (~~~1#32) true).2,
      pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have h1 : (BitVec.zeroExtend 64 1#12) = 1#64 := by decide
    have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 credByte)) =
        BitVec.zeroExtend 32 credByte := by simp
    have h1_32 : BitVec.truncate 32 1#64 = 1#32 := rfl
    have hpc2 : BitVec.ofNat 64 (4 * 1) + 4#64 = BitVec.ofNat 64 (4 * 2) := rfl
    simp only [i1, execAddSubImm, Bool.false_eq_true, ↓reduceIte, s1_w2, evalAddSub,
      Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC, ↓reduceIte,
      h1, htr, h1_32, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], BitVec.add_assoc, hpc2]
  -- Step 2: cset x2, eq (CSINC x2, xzr, xzr, ne)
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq, s1_eq],
      show s2.mem = e.state.mem by rw [s2_eq, s1_eq], ← dec_2]
    exact fetchAt e e.state.mem 2 (by omega) hProg hLoad0
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  let outVal : BitVec 64 := if hasEth1Bool m a then 1#64 else 0#64
  have hCond : ConditionHolds .NE s2.pstate = !(hasEth1Bool m a) := by
    rw [s2_eq, cmp_w32_one_z, ← hasEth1Bool_eq]
  have s3_eq : s3 = { s2 with regs := s2.regs.write 2#5 outVal, pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i2, execCondSelect, hCond, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq, s1_eq], BitVec.add_assoc]
    cases hB : hasEth1Bool m a
    · simp [outVal, hB]
    · simp [outVal, hB]
  -- Step 3: str x2, [x1]
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq],
      show s3.mem = e.state.mem by rw [s3_eq, s2_eq, s1_eq], ← dec_3]
    exact fetchAt e e.state.mem 3 (by omega) hProg hLoad0
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have s3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by
    rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5), s2_eq, s1_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]
    exact hX1
  have s3_x2 : s3.readReg64 (.gpr 2#5) = outVal := by
    rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  have hMem3 : s3.mem = e.state.mem := by rw [s3_eq, s2_eq, s1_eq]
  have s4_eq : s4 = { s3 with
      mem := e.state.mem.write64 (addr a.out) outVal,
      pc := e.base + BitVec.ofNat 64 (4 * 4) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i3, execStr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, s3_x1, s3_x2,
      hMem3, MemWidth.bytes, hOutWrite8, Bool.not_true, Bool.false_eq_true, ite_false,
      BitVec.add_zero, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
    rw [show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], BitVec.add_assoc]; rfl
  have hLoad4 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s4.mem := by
    have hs4m : s4.mem = e.state.mem.write64 (addr a.out) outVal := by rw [s4_eq]
    rw [hs4m]
    unfold Arm64.Program.CodeLoaded at hLoad0 ⊢
    refine ⟨hLoad0.1, hLoad0.2.1, fun i hi => ?_⟩
    have hc := hLoad0.2.2 i hi
    have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hadm.dataApart _ hw
      change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 24 := by
        rw [ofWords_code_length, Array.length_toList]; decide
      have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
      rw [hcl] at hi
      have hfit : e.base.toNat + 24 ≤ 2 ^ 64 := by rw [← hcl, ← hb]; exact hLoad0.2.1
      simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText]
      omega
    have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hb0] at hc ⊢
    exact ⟨by rw [read8_write64_outside _ hOFits _ _ hNotW]; exact hc.1,
      by rw [perm_write64]; exact hc.2.1,
      isLazyFree_write64_false _ _ _ _ hc.2.2⟩
  -- Step 4: movz x0, #0
  have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], ← dec_4]
    exact fetchAt e s4.mem 4 (by omega) hProg hLoad4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have s5_eq : s5 = { s4 with regs := s4.regs.write 0#5 0#64, pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i4, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], BitVec.add_assoc]
    rw [show (BitVec.zeroExtend 64 0#16) <<< 0 = 0#64 by decide]
    rfl
  -- Step 5: ret x30
  have f5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq],
      show s5.mem = s4.mem by rw [s5_eq], ← dec_5]
    exact fetchAt e s4.mem 5 (by omega) hProg hLoad4
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hRegStep : ∀ (r : BitVec 5), r ≠ 0#5 → r ≠ 2#5 → r ≠ 31#5 →
      s5.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    intro r h0 h2 h31
    have h1s : s1.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h2
    have h2s : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by rw [s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h3s : s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := by
      rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h2
    have h4s : s4.readReg64 (.gpr r) = s3.readReg64 (.gpr r) := by rw [s4_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h5s : s5.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
      rw [s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h0
    exact h5s.trans (h4s.trans (h3s.trans (h2s.trans h1s)))
  have s5_lr : s5.readReg64 (.gpr 30#5) = ret e := by
    rw [ret, show argReg 30 = .gpr 30#5 from rfl]
    exact hRegStep 30#5 (by decide) (by decide) (by decide)
  have s6_eq : s6 = { s5 with pc := ret e } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i5, s5_lr, Arm64.State.setPC]
  have hSt1 : s1.status = .Running := by rw [s1_eq]; exact hadm.running
  have hSt2 : s2.status = .Running := by rw [s2_eq]; exact hSt1
  have hSt3 : s3.status = .Running := by rw [s3_eq]; exact hSt2
  have hSt4 : s4.status = .Running := by rw [s4_eq]; exact hSt3
  have hSt5 : s5.status = .Running := by rw [s5_eq]; exact hSt4
  let ev0 := mkEvent i0 e.state
  let ev1 := mkEvent i1 s1
  let ev2 := mkEvent i2 s2
  let ev3 := mkEvent i3 s3
  let ev4 := mkEvent i4 s4
  let ev5 := mkEvent i5 s5
  let evs := [ev0, ev1, ev2, ev3, ev4, ev5]
  have hdwalk : DWalk e.prog e.mkEvent 0 e.state s6 evs := by
    rw [hMkEv]
    exact .step hadm.running f0 (by simp [isReturn, i0]) (by
      rw [depthAfter_flat 0 (by simp [isReturn, i0]) (by simp [isCall, i0]), ← hs1]
      exact .step hSt1 f1 (by simp [isReturn, i1]) (by
        rw [depthAfter_flat 0 (by simp [isReturn, i1]) (by simp [isCall, i1]), ← hs2]
        exact .step hSt2 f2 (by simp [isReturn, i2]) (by
          rw [depthAfter_flat 0 (by simp [isReturn, i2]) (by simp [isCall, i2]), ← hs3]
          exact .step hSt3 f3 (by simp [isReturn, i3]) (by
            rw [depthAfter_flat 0 (by simp [isReturn, i3]) (by simp [isCall, i3]), ← hs4]
            exact .step hSt4 f4 (by simp [isReturn, i4]) (by
              rw [depthAfter_flat 0 (by simp [isReturn, i4]) (by simp [isCall, i4]), ← hs5]
              have hlast := DWalk.last (prog := e.prog) (mkEv := mkEvent) hSt5 f5
                (by simp [isReturn, i5]) (by rw [← hs6, s6_eq]; exact hSt5)
              rwa [← hs6] at hlast)))))
  have hStatus : (s6.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [s6_eq, s5_eq, argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false, regFile_read_write_same]
    rfl
  have hMem6 : s6.mem = e.state.mem.write64 (addr a.out) outVal := by
    rw [s6_eq, s5_eq, s4_eq]
  have hHold : HoldsU64 s6.mem.read8 a.out (if hasEth1Bool m a then 1 else 0) := by
    rw [hMem6]; exact holdsU64_write64 e.state.mem a.out hOFits (hasEth1Bool m a)
  have hUnch : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → s6.mem.read8 p = m p := by
    intro p hnw _
    rw [hMem6, read8_write64_outside _ hOFits _ p hnw, hadm.memory]
  have hRet : Returned e s6 := by
    refine ⟨by rw [s6_eq], ?_, ?_, ?_⟩
    · rw [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    · intro k hk1 hk2
      rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [s6_eq, argReg]
        exact hRegStep _ (by decide) (by decide) (by decide)
    · rw [s6_eq, show argReg 18 = .gpr 18#5 from rfl]
      exact hRegStep 18#5 (by decide) (by decide) (by decide)
  have ha0 : ev0.accesses = [⟨false, addr (a.validator + 48), 1⟩] := by
    simp [ev0, mkEvent, dataAccesses, i0, evalAddrMode, hX0, hAddr48, MemWidth.bytes]
  have ha1 : ev1.accesses = [] := by simp [ev1, mkEvent, dataAccesses, i1]
  have ha2 : ev2.accesses = [] := by simp [ev2, mkEvent, dataAccesses, i2]
  have ha3 : ev3.accesses = [⟨true, addr a.out, 8⟩] := by
    simp [ev3, mkEvent, dataAccesses, i3, evalAddrMode, s3_x1, MemWidth.bytes]
  have ha4 : ev4.accesses = [] := by simp [ev4, mkEvent, dataAccesses, i4]
  have ha5 : ev5.accesses = [] := by simp [ev5, mkEvent, dataAccesses, i5]
  have hReadsEq : (Contract.project e s6 evs).reads =
      [addr (a.validator + 48)].filter (nonStackImageFilter e) := by
    change Contract.dataBytes e false evs = _
    unfold Contract.dataBytes
    simp only [evs, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      DataAccess.addresses, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero]
    rfl
  have hWritesEq : (Contract.project e s6 evs).writes =
      (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
    change Contract.dataBytes e true evs = _
    unfold Contract.dataBytes
    simp only [evs, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      DataAccess.addresses]
    rw [List.filter_eq_self]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) (j := j) hj
    have hns : ¬Contract.stack e (addr a.out + BitVec.ofNat 64 j) := fun hs =>
      (hadm.stackApart _ hs).2.2 hw
    have hni : ¬Contract.image e (addr a.out + BitVec.ofNat 64 j) := hadm.dataApart _ hw
    simp [hns, hni]
  have hCallsEq : (Contract.project e s6 evs).calls = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ev0, ev1, ev2, ev3, ev4, ev5, mkEvent, isCall, i0, i1, i2, i3, i4, i5]
  have hStackEq : (Contract.project e s6 evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · simp [ev1, mkEvent, s1_eq]
    · simp [ev2, mkEvent, s2_eq, s1_eq]
    · simp [ev3, mkEvent, s3_eq, s2_eq, s1_eq]
    · simp [ev4, mkEvent, s4_eq, s3_eq, s2_eq, s1_eq]
    · simp [ev5, mkEvent, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
  refine ⟨s6, evs, hdwalk, hStatus, hHold, hUnch, ?_, ?_, hCallsEq, hStackEq, rfl, hRet,
    hReadsEq, hWritesEq, hCallsEq, rfl, rfl⟩
  · intro p hp; rw [hWritesEq] at hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) (j := j) hj
  · intro p hp; rw [hReadsEq] at hp
    have hmem : p ∈ [addr (a.validator + 48)] := (List.mem_filter.mp hp).1
    simp only [List.mem_singleton] at hmem; rw [hmem]
    left
    change Within a.validator 128 (addr (a.validator + 48))
    simpa using addr_within_sub hVFits (off := 48) (k := 1) (by omega) (j := 0) (by omega)

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hstat, hres, hinch, hwr, hrd, hcl, hstk, hlen, hret, _⟩ :=
    eval_fn e m a hadm hfix hent
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  refine ⟨?_, hret⟩
  exact
    { result := ⟨hstat, hres⟩
      writes := fun p hp => Or.inl (hwr p hp)
      reads := fun p hp =>
        match hrd p hp with
        | Or.inl h => Or.inl h
        | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hns => hinch p hnw hns
      rollback := fun hnz p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcl] at hc; cases hc
      stack := by rw [hstk]; exact Nat.zero_le _
      steps := by change evs.length ≤ 6; rw [hlen]; exact Nat.le_refl _
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _hmem hex1 hex2
  obtain ⟨f1', evs1, hw1, _, _, _, _, _, _, _, _, _, htr1⟩ :=
    eval_fn e₁ m₁ a hadm1 hfix1 hent1
  obtain ⟨f2', evs2, hw2, _, _, _, _, _, _, _, _, _, htr2⟩ :=
    eval_fn e₂ m₂ a hadm2 hfix2 hent2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rcases htr1 with ⟨hrd1, hwr1, hcl1, heff1, hst1⟩
  rcases htr2 with ⟨hrd2, hwr2, hcl2, heff2, hst2⟩
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ :=
    funext (nonStackImageFilter_eq hpub)
  exact ⟨hrd1.trans ((congrArg (fun f => [addr (a.validator + 48)].filter f) hfilt).trans hrd2.symm),
    hwr1.trans hwr2.symm, hcl1.trans hcl2.symm,
    heff1.trans heff2.symm, hst1.trans hst2.symm⟩

namespace Witness

private def wBase : BitVec 64 := 0x400000#64
private def wSp   : BitVec 64 := 0x800000#64
private def wArgs : Args := ⟨0x100000, 0x200000⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase words0.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      let off := (p - wBase).toNat
      if h : off < 24 then
        some (some Perm.rx, wProg.code[off]'(by
          have hl : wProg.code.length = 24 := by
            rw [wProg, ofWords_code_length, Array.length_toList]; decide
          omega))
      else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
        some (some Perm.rw, 0#8)
      else none }

private def wRegs : RegFile :=
  { regs := fun r =>
      if r = 0#5 then addr wArgs.validator
      else if r = 1#5 then addr wArgs.out
      else if r = 30#5 then 0x500000#64
      else 0#64 }

private def wState : Arm64.State :=
  { regs := wRegs
    sp := wSp
    pc := wBase
    pstate := {}
    mem := wMem
    status := .Running }

private def wEnv : Contract.Env :=
  { prog := wProg
    base := wBase
    textBytes := 24
    entryOffset := 0
    stackBytes := 0
    calleeName := fun _ => ""
    mkEvent := mkEvent
    state := wState }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hv0 : ⟨none, .mainnet, some .capella, 0⟩ ∈ variants := by decide
  refine ⟨wEnv, wMem.read8, wArgs, ⟨by decide, by unfold Fits; simp [wArgs], by decide, by unfold Fits; simp [wArgs], ?_⟩,
    ⟨⟨⟨none, .mainnet, some .capella, 0⟩, hv0, ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩⟩
  · simp only [Apart, wArgs]; omega
  · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      change wBase.toNat % 4 = 0 ∧ wBase.toNat + wProg.code.length ≤ 2 ^ 64 ∧
        ∀ (i : Nat) (hi : i < wProg.code.length),
          wMem.read8 (wBase + BitVec.ofNat 64 i) = wProg.code[i] ∧
            wMem.perm (wBase + BitVec.ofNat 64 i) = some Perm.rx ∧
              wMem.isLazyFree (wBase + BitVec.ofNat 64 i) = false
      have hLen : wProg.code.length = 24 := by
        rw [wProg, ofWords_code_length, Array.length_toList]; decide
      refine ⟨by decide, by rw [hLen]; decide, fun i hi => ?_⟩
      have hi24 : i < 24 := by rw [hLen] at hi; exact hi
      have hSub : (wBase + BitVec.ofNat 64 i) - wBase = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hMod : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hSub, hMod,
        hi24]
      exact ⟨by simp, rfl, rfl⟩
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp hw
      simp only [spec, writable, Within, wArgs] at hp
      simp only [image, Within, wEnv] at hw
      have hb : wBase.toNat = 0x400000 := by decide
      rw [hb] at hw
      omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp
      have hRange : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100080 := by
        simp only [spec, readable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 24) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hMemRw.1, hMemRw.2]
      rfl
    · intro p hp
      have hRange : 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 := by
        simp only [spec, writable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 24) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hMemRw.1, hMemRw.2]
      exact ⟨rfl, rfl⟩

end Witness

end Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential

namespace Lantern.ARM64.lantern_has_eth1_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasEth1WithdrawalCredential.Args :=
  Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.HasEth1WithdrawalCredential.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.HasEth1WithdrawalCredential.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.HasEth1WithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.HasEth1WithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.Witness.nonVacuity

end Lantern.ARM64.lantern_has_eth1_withdrawal_credential
