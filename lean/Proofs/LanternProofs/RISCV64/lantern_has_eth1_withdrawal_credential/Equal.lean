import LanternReference.HasEth1WithdrawalCredential
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_has_eth1_withdrawal_credentialImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_has_eth1_withdrawal_credential` (`<fork>.o`, capella..gloas × 2 presets)
over the pinned `LeanRV64D` Sail model, reusing `LanternProofs.RISCV64.Helpers` and
`LanternProofs.RISCV64.SailDataHelpers` and covering all 7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential

open Lantern.Reference Lantern.Reference.HasEth1WithdrawalCredential
open Lantern.Contract Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_has_eth1_withdrawal_credential
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Args := Lantern.Reference.HasEth1WithdrawalCredential.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private def inst0 : instruction := .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private def inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5))
private def inst2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU))
private def inst3 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private def inst4 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private def inst5 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def store64Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 7#64 then v.extractLsb' 56 8
  else if p = a + 6#64 then v.extractLsb' 48 8
  else if p = a + 5#64 then v.extractLsb' 40 8
  else if p = a + 4#64 then v.extractLsb' 32 8
  else if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1)) =>
      [⟨false, s.reg 10#5 + 48#64, 1⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1)) =>
      writeRegCpu { s with pc := s.pc + 4#64 } 12#5 ((s.mem (s.reg 10#5 + 48#64)).zeroExtend 64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 12#5 (s.reg 12#5 + 0xffffffffffffffff#64)
  | .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU)) =>
      writeRegCpu { s with pc := s.pc + 4#64 } 12#5
        (if (s.reg 12#5).toNat < 1 then 1#64 else 0#64)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { s with pc := s.pc + 2#64, mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      i = inst5 →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      i ≠ inst5 →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hEq₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      exact ⟨rfl, rfl, rfl⟩
    | step hNe₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.symm.trans hEq₁) hNe₂
  | step hNe₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | last hEq₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.trans hEq₂) hNe₁
    | step _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, by rw [hevs]⟩

def HasImage (e : Env) (_v : Variant) : Prop :=
  e.textBytes = 16 ∧
  e.entryOffset = 0 ∧
  e.bound = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 16 ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < 16, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Proofs -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03054603#32).run s = .ok inst0 s := by
  unfold ext_decode encdec_backwards inst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x167d#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00163613#32).run s = .ok inst2 s := by
  unfold ext_decode encdec_backwards inst2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Memory & BitVec Helpers -/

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

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem holdsU64_store64Mem (m : Lantern.Reference.Memory) (base : Nat) (hFits : Fits base 8)
    (b : Bool) :
    HoldsU64 (store64Mem m (addr base) (if b then 1#64 else 0#64)) base (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  have heq : ∀ j < 8, ∀ k < 8,
      (addr (base + j) = addr base + BitVec.ofNat 64 k) ↔ j = k := by
    intro j hj k hk
    rw [addr_add_nat]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [addr, BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
        Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
      omega
    · intro h; subst h; rfl
  have hb : ∀ j < 8,
      (byteAt (store64Mem m (addr base) (if b then 1#64 else 0#64)) (base + j)).toNat =
        ((if b then 1#64 else 0#64).extractLsb' (8 * j) 8).toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [byteAt, store64Mem,
        show (addr (base + _) = addr base + 7#64) ↔ _ from heq _ (by omega) 7 (by omega),
        show (addr (base + _) = addr base + 6#64) ↔ _ from heq _ (by omega) 6 (by omega),
        show (addr (base + _) = addr base + 5#64) ↔ _ from heq _ (by omega) 5 (by omega),
        show (addr (base + _) = addr base + 4#64) ↔ _ from heq _ (by omega) 4 (by omega),
        show (addr (base + _) = addr base + 3#64) ↔ _ from heq _ (by omega) 3 (by omega),
        show (addr (base + _) = addr base + 2#64) ↔ _ from heq _ (by omega) 2 (by omega),
        show (addr (base + _) = addr base + 1#64) ↔ _ from heq _ (by omega) 1 (by omega),
        show (addr (base + _) = addr base) ↔ _ from by simpa using heq _ (by omega) 0 (by omega)]
      cases b <;> (simp; try decide)
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  cases b <;> decide

private theorem store64Mem_outside (m : Lantern.Reference.Memory) {base : Nat} (hFits : Fits base 8)
    (v : BitVec 64) (p : Addr) (hnw : ¬Within base 8 p) :
    store64Mem m (addr base) v p = m p := by
  have hne : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq, addr_add_nat]
    unfold Within
    have hlt : base + j < 2 ^ 64 := by unfold Fits at hFits; omega
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  simp only [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega), hne 4 (by omega),
    hne 3 (by omega), hne 2 (by omega), hne 1 (by omega), by simpa using hne 0 (by omega), ite_false]

private theorem readValue2_code (mem : Lantern.Reference.Memory) (base : Addr) (off : Nat)
    (hoff : off + 2 ≤ 16)
    (hcode : ∀ i < 16, mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    readValue mem (base + BitVec.ofNat 64 off) 2 =
      (bytes0[off + 1]!.toBitVec).append (bytes0[off]!.toBitVec) := by
  rw [readValue_two, read16Mem]
  have h0 : mem (base + BitVec.ofNat 64 off) = bytes0[off]!.toBitVec := hcode off (by omega)
  have h1 : mem ((base + BitVec.ofNat 64 off) + 1#64) = bytes0[off + 1]!.toBitVec := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcode (off + 1) (by omega)
  rw [h0, h1]

private theorem readValue4_code (mem : Lantern.Reference.Memory) (base : Addr) (off : Nat)
    (hoff : off + 4 ≤ 16)
    (hcode : ∀ i < 16, mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      (((bytes0[off + 3]!.toBitVec).append (bytes0[off + 2]!.toBitVec)).append
        (bytes0[off + 1]!.toBitVec)).append (bytes0[off]!.toBitVec) := by
  rw [readValue_four, read32Mem]
  have hb (k : Nat) (hk : k < 4) :
      mem ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) = bytes0[off + k]!.toBitVec := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcode (off + k) (by omega)
  have h0 : mem (base + BitVec.ofNat 64 off) = bytes0[off]!.toBitVec := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

private theorem mod2_base_add (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (heven : off % 2 = 0) (hfit : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hfit]
  omega

private theorem map_code_span {canRead : Addr → Nat → Bool} (base : Addr) (off n : Nat)
    (hoff : off + n ≤ 16)
    (himg : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hfit : base.toNat + 16 ≤ 2 ^ 64) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  omega

private theorem c_sd_expand (m : SailMachine) (base : BitVec 3) (src : BitVec 3) (uimm : BitVec 5) :
    (executeSupported (.Make_instruction_C (.C_SD (uimm, .Cregidx base, .Cregidx src)))).run m =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE
        ((zero_extend (m := 12) (uimm +++ 0b000#3)),
          creg2reg_idx (.Cregidx src), creg2reg_idx (.Cregidx base), 8)))) m := by
  dsimp only [executeSupported, executeScalar]
  rfl

private theorem c_sd_retire_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (win : RAMWindow (s.reg 11#5) 8) (aligned : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 inst3).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuStep s inst3) := by
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m fall)
  have regsNext := agree.regs.next fall
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexp : (executeSupported inst3).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))) next := by
    dsimp only [inst3]
    rw [c_sd_expand]
    rfl
  have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa using win
  have halign' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa using aligned
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 12#5 11#5 0#12 boardNext regsNext ramNext hwin' halign'
  refine ⟨setPC written fall, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, fall] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexp, run_bind, hexec, run_pure]
    dsimp only [fall]
    rw [run_tick_pc written (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written fall)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC fall).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC fall).gprs⟩
  · have hs0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := by decide
    simp only [hs0, BitVec.add_zero] at hram'
    change RAMAgrees canRead (store64Mem s.mem (s.reg 11#5) (s.reg 12#5)) (setPC written fall)
    rw [show store64Mem s.mem (s.reg 11#5) (s.reg 12#5) = _ from rfl]
    exact hram'.of_mem_eq (after := setPC written fall) rfl

/-! ## Opaque Per-Instruction Step Lemmas (`step_0`..`step_5`) -/

private theorem step_0 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 16)
    (hText : e.textBytes = 16)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 0)
    (hCode : ∀ i < 16, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hCanVal : e.canRead (s.reg 10#5 + 48#64) 1 = true)
    (hWinVal : RAMWindow (s.reg 10#5 + 48#64) 1) :
    ∃ m', stepScalar.run m = .ok (some inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst0) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 0 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hPc]; exact hWinCode.offset (k := 0) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 0 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 0 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 2 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x03054603#32 := by
    rw [hPc, readValue4_code s.mem e.base 0 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 0 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hwin' : RAMWindow (s.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) 1 := by simpa using hWinVal
  have hcan' : canReadSpan e.canRead (s.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) 1 = true := by
    simpa [canReadSpan] using hCanVal
  have hexec := execute_LOAD1_RAM next s 10#5 12#5 0x030#12 true hbn hrn hramn hwin' hcan'
  have hexec' : (executeSupported inst0).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 ((s.mem (s.reg 10#5 + 48#64)).zeroExtend 64)) := by
    simpa [inst0] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst0 12#5 ((s.mem (s.reg 10#5 + 48#64)).zeroExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x03054603#32 hread4 hrvc inst0 (dec0 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_1 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 16)
    (hText : e.textBytes = 16)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 4)
    (hCode : ∀ i < 16, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    ∃ m', stepScalar.run m = .ok (some inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst1) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 4 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 4) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := 4) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 4 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 4 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x167d#16 := by
    rw [hPc, readValue2_code s.mem e.base 4 (by omega) hCode]; decide
  have hrvc : isRVC (0x167d#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst1).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 12#5, .Regidx 12#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, inst1]; rfl
  have hexec := exec_ITYPE next s hrn 0xfff#12 12#5 12#5 .ADDI
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 12#5, .Regidx 12#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 12#5 + 0xffffffffffffffff#64)) := by
    simpa [show (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 by decide] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst1
      (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 12#5, .Regidx 12#5, .ADDI)))
      12#5 (s.reg 12#5 + 0xffffffffffffffff#64) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x167d#16 hread2 hrvc inst1 (dec1 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_2 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 16)
    (hText : e.textBytes = 16)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 6)
    (hCode : ∀ i < 16, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    ∃ m', stepScalar.run m = .ok (some inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst2) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 6 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hPc]; exact hWinCode.offset (k := 6) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 6 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 6 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 8 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00163613#32 := by
    rw [hPc, readValue4_code s.mem e.base 6 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 6 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexec := exec_ITYPE next s hrn 1#12 12#5 12#5 .SLTIU
  have hval : ((1#12 : BitVec 12).signExtend 64).toNat = 1 := by decide
  dsimp only at hexec
  rw [hval] at hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst2 12#5 (if (s.reg 12#5).toNat < 1 then 1#64 else 0#64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00163613#32 hread4 hrvc inst2 (dec2 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_3 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 16)
    (hText : e.textBytes = 16)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 10)
    (hCode : ∀ i < 16, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hWinOut : RAMWindow (s.reg 11#5) 8)
    (hAlignOut : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst3) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 10 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 10) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro h
    exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 10 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 10 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro h
    exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 10 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hread2 : readValue s.mem s.pc 2 = 0xe190#16 := by
    rw [hPc, readValue2_code s.mem e.base 10 (by omega) hCode]; decide
  have hrvc : isRVC (0xe190#16 : BitVec 16) = true := by decide
  obtain ⟨m', hret, hbm', hvm'⟩ := c_sd_retire_8 m s hAgree hBoard hWinOut hAlignOut
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0xe190#16 hread2 hrvc inst3 (dec3 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_4 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 16)
    (hText : e.textBytes = 16)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 12)
    (hCode : ∀ i < 16, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    ∃ m', stepScalar.run m = .ok (some inst4) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst4) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 12 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 12) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := 12) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 12 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 12 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, readValue2_code s.mem e.base 12 (by omega) hCode]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst4).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, inst4]; rfl
  have hexec := exec_ITYPE next s hrn 0#12 0#5 10#5 .ADDI
  have hreg0 : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [hreg0, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst4
      (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc inst4 (dec4 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_5 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 16)
    (hText : e.textBytes = 16)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 14)
    (hCode : ∀ i < 16, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hRaEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst5) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 14 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 14) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro h
    exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 14 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 14 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro h
    exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 14 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, readValue2_code s.mem e.base 14 (by omega) hCode]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst5).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    dsimp only [executeSupported, executeScalar, inst5]; rfl
  have hexec := run_JALR_zero next s hrn hbn 1#5 0#5 fall (lookup_setNextPC m fall) hRaEven
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hRaEven
  have hexec' : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst5
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
      (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc inst5 (dec5 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

/-! ## Filter & Symbolic Execution -/

private def nonStackImageFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq (e₁ e₂ : Env)
    (hbase : e₁.base = e₂.base) (hsz : e₁.textBytes = e₂.textBytes)
    (hbnd : e₁.bound = e₂.bound) (hrsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p
  simp only [nonStackImageFilter]
  have hrsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hrsp
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hbnd, hrsp']
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hbase, hsz]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem lp64dPreserved_ne_10_12 {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem ite_lt_one_eq (b : BitVec 8) :
    (if (b.zeroExtend 64 + 0xffffffffffffffff#64).toNat < 1 then 1#64 else 0#64) =
      (if decide (b = 0x01#8) then 1#64 else 0#64) := by
  revert b; decide

private theorem eval_step0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 16) (hEntOff : e.entryOffset = 0)
    (hBoard0 : ScalarBoard e.sail) (hView0 : StateAgrees e.canRead e.sail e.cpu)
    (hWinCode : RAMWindow e.base 16) (hBaseAlign : e.base.toNat % 4 = 0)
    (hCode0 : ∀ i < 16, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ a, e.canRead a 1 = true → RAMWindow a 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ m1 s1, stepScalar.run e.sail = .ok (some inst0) m1 ∧ s1 = cpuStep e.cpu inst0 ∧
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 s1 ∧
      s1.pc = e.base + BitVec.ofNat 64 4 ∧
      (∀ i < 16, s1.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) ∧
      s1.mem = e.cpu.mem ∧
      s1.reg 12#5 = (m (addr (a.validator + 48))).zeroExtend 64 ∧
      s1.reg 11#5 = addr a.out ∧ s1.reg 1#5 = e.cpu.reg 1#5 ∧ s1.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      e.cpu.reg 10#5 + 48#64 = addr (a.validator + 48) := by
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntOff]
  have hA0 : e.cpu.reg 10#5 = addr a.validator := by
    simpa [argsList] using hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList] using hAdm.argRegs 1 (by simp [argsList])
  rcases hEnt with ⟨_, hVFits, _, _, _⟩
  have hAddr48 : e.cpu.reg 10#5 + 48#64 = addr (a.validator + 48) := by
    rw [hA0]; exact addr_add_nat a.validator 48
  have hValRead1 : spec.readable m a (addr (a.validator + 48)) := by
    change Within a.validator 128 (addr (a.validator + 48))
    simpa using addr_within_sub hVFits (off := 48) (k := 1) (by omega) (j := 0) (by omega)
  have hCanVal : e.canRead (e.cpu.reg 10#5 + 48#64) 1 = true := by
    rw [hAddr48]; exact hAdm.readPerm _ hValRead1
  have hWinVal : RAMWindow (e.cpu.reg 10#5 + 48#64) 1 := hCanReadWin _ hCanVal
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_0 e e.sail e.cpu hBoard0 hView0 hBaseAlign hWinCode hText hImgRead hPc0 hCode0 hCanVal hWinVal
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu inst0 := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  refine ⟨m1, s1, hs0, hs1_def, hb1, hv1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hAddr48⟩
  · rw [hs1_def]; simp [cpuStep, inst0, hPc0, writeRegCpu]
  · intro i hi; rw [hs1_def]; simp only [cpuStep, inst0, writeRegCpu]; exact hCode0 i hi
  · rw [hs1_def]; simp [cpuStep, inst0, writeRegCpu]
  · rw [hs1_def]; simp only [cpuStep, inst0, writeRegCpu]
    change (if (12#5 : Reg) = 0#5 then 0#64 else (e.cpu.mem (e.cpu.reg 10#5 + 48#64)).zeroExtend 64) = _
    simp only [show (12#5 : Reg) ≠ 0#5 by decide, ↓reduceIte, hAddr48, hAdm.memory]
  · rw [hs1_def]; simp [cpuStep, inst0, writeRegCpu, CPU.reg]; exact hA1
  · rw [hs1_def]; simp [cpuStep, inst0, writeRegCpu, CPU.reg]
  · rw [hs1_def]; simp [cpuStep, inst0, writeRegCpu, CPU.reg]
  · intro r hr; have ⟨_, hne12⟩ := lp64dPreserved_ne_10_12 hr
    rw [hs1_def]; simp [cpuStep, inst0, writeRegCpu, CPU.reg, hne12]

private theorem eval_step1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (m1 : SailMachine) (s1 : CPU)
    (hText : e.textBytes = 16) (hWinCode : RAMWindow e.base 16) (hBaseAlign : e.base.toNat % 4 = 0)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hb1 : ScalarBoard m1) (hv1 : StateAgrees e.canRead m1 s1)
    (hPc1 : s1.pc = e.base + BitVec.ofNat 64 4)
    (hCode1 : ∀ i < 16, s1.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hA2_1 : s1.reg 12#5 = (m (addr (a.validator + 48))).zeroExtend 64)
    (hA1_1 : s1.reg 11#5 = addr a.out) (hR1_1 : s1.reg 1#5 = e.cpu.reg 1#5)
    (hR2_1 : s1.reg 2#5 = e.cpu.reg 2#5)
    (hPres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m2 s2,
      stepScalar.run m1 = .ok (some inst1) m2 ∧ s2 = cpuStep s1 inst1 ∧
      ScalarBoard m2 ∧ StateAgrees e.canRead m2 s2 ∧
      s2.pc = e.base + BitVec.ofNat 64 6 ∧
      (∀ i < 16, s2.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) ∧
      s2.mem = s1.mem ∧
      s2.reg 12#5 = (m (addr (a.validator + 48))).zeroExtend 64 + 0xffffffffffffffff#64 ∧
      s2.reg 11#5 = addr a.out ∧ s2.reg 1#5 = e.cpu.reg 1#5 ∧ s2.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  obtain ⟨m2, hs1, hb2, hv2⟩ :=
    step_1 e m1 s1 hb1 hv1 hBaseAlign hWinCode hText hImgRead hPc1 hCode1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 inst1 := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  refine ⟨m2, s2, hs1, hs2_def, hb2, hv2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs2_def]; simp [cpuStep, inst1, hPc1, writeRegCpu, BitVec.add_assoc]
  · intro i hi; rw [hs2_def]; simp only [cpuStep, inst1, writeRegCpu]; exact hCode1 i hi
  · rw [hs2_def]; simp [cpuStep, inst1, writeRegCpu]
  · rw [hs2_def]; simp only [cpuStep, inst1, writeRegCpu]
    change (if (12#5 : Reg) = 0#5 then 0#64 else s1.reg 12#5 + 0xffffffffffffffff#64) = _
    simp only [show (12#5 : Reg) ≠ 0#5 by decide, ↓reduceIte, hA2_1]
  · rw [hs2_def]; simp [cpuStep, inst1, writeRegCpu, CPU.reg]; exact hA1_1
  · rw [hs2_def]; simp [cpuStep, inst1, writeRegCpu, CPU.reg]; exact hR1_1
  · rw [hs2_def]; simp [cpuStep, inst1, writeRegCpu, CPU.reg]; exact hR2_1
  · intro r hr; have ⟨_, hne12⟩ := lp64dPreserved_ne_10_12 hr
    rw [hs2_def]; simp [cpuStep, inst1, writeRegCpu, CPU.reg, hne12]; exact hPres1 r hr

private theorem eval_step2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (m2 : SailMachine) (s2 : CPU)
    (hText : e.textBytes = 16) (hWinCode : RAMWindow e.base 16) (hBaseAlign : e.base.toNat % 4 = 0)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hb2 : ScalarBoard m2) (hv2 : StateAgrees e.canRead m2 s2)
    (hPc2 : s2.pc = e.base + BitVec.ofNat 64 6)
    (hCode2 : ∀ i < 16, s2.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hA2_2 : s2.reg 12#5 = (m (addr (a.validator + 48))).zeroExtend 64 + 0xffffffffffffffff#64)
    (hA1_2 : s2.reg 11#5 = addr a.out) (hR1_2 : s2.reg 1#5 = e.cpu.reg 1#5)
    (hR2_2 : s2.reg 2#5 = e.cpu.reg 2#5)
    (hPres2 : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m3 s3,
      stepScalar.run m2 = .ok (some inst2) m3 ∧ s3 = cpuStep s2 inst2 ∧
      ScalarBoard m3 ∧ StateAgrees e.canRead m3 s3 ∧
      s3.pc = e.base + BitVec.ofNat 64 10 ∧
      (∀ i < 16, s3.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) ∧
      s3.mem = s2.mem ∧
      s3.reg 12#5 = (if hasEth1Bool m a then 1#64 else 0#64) ∧
      s3.reg 11#5 = addr a.out ∧ s3.reg 1#5 = e.cpu.reg 1#5 ∧ s3.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  obtain ⟨m3, hs2, hb3, hv3⟩ :=
    step_2 e m2 s2 hb2 hv2 hBaseAlign hWinCode hText hImgRead hPc2 hCode2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 inst2 := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  refine ⟨m3, s3, hs2, hs3_def, hb3, hv3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3_def]; simp [cpuStep, inst2, hPc2, writeRegCpu, BitVec.add_assoc]
  · intro i hi; rw [hs3_def]; simp only [cpuStep, inst2, writeRegCpu]; exact hCode2 i hi
  · rw [hs3_def]; simp [cpuStep, inst2, writeRegCpu]
  · rw [hs3_def]
    simp only [cpuStep, inst2, writeRegCpu]
    change (if (12#5 : Reg) = 0#5 then 0#64 else if (s2.reg 12#5).toNat < 1 then 1#64 else 0#64) = _
    simp only [show (12#5 : Reg) ≠ 0#5 by decide, ↓reduceIte]
    rw [hA2_2, ite_lt_one_eq, ← hasEth1Bool_eq]
  · rw [hs3_def]; simp [cpuStep, inst2, writeRegCpu, CPU.reg]; exact hA1_2
  · rw [hs3_def]; simp [cpuStep, inst2, writeRegCpu, CPU.reg]; exact hR1_2
  · rw [hs3_def]; simp [cpuStep, inst2, writeRegCpu, CPU.reg]; exact hR2_2
  · intro r hr; have ⟨_, hne12⟩ := lp64dPreserved_ne_10_12 hr
    rw [hs3_def]; simp [cpuStep, inst2, writeRegCpu, CPU.reg, hne12]; exact hPres2 r hr

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs, e.execRun e.sail e.cpu mf f evs ∧
      (f.reg 10#5).toNat = Status.OK ∧
      HoldsU64 f.mem a.out (if hasEth1Bool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem p = m p) ∧
      (∀ p ∈ (Contract.project e f evs).writes, spec.writable m a p) ∧
      (∀ p ∈ (Contract.project e f evs).reads, spec.readable m a p ∨ spec.writable m a p) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).stack = 0 ∧
      evs.length = 6 ∧
      Returned e ⟨mf, f⟩ ∧
      ((Contract.project e f evs).reads = [addr (a.validator + 48)].filter (nonStackImageFilter e) ∧
       (Contract.project e f evs).writes = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
       (Contract.project e f evs).calls = [] ∧
       (Contract.project e f evs).effects = [] ∧
       (Contract.project e f evs).steps = 6) := by
  rcases hFix with ⟨_, _, hText, hEntOff, _, hBoardProp, hViewProp, hPlacedProp, hImgReadProp, hCanReadWin, hExecRun⟩
  have hBoard0 : ScalarBoard e.sail := hBoardProp ▸ hAdm.board
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hAdm.view
  obtain ⟨hWinCode, hBaseAlign, hCode0⟩ := hPlacedProp ▸ hAdm.placed
  have hImgRead : ∀ p, image e p → e.canRead p 1 = true := hImgReadProp ▸ hAdm.imageRead
  obtain ⟨m1, s1, hs0, hs1_def, hb1, hv1, hPc1, hCode1, hMem1, hA2_1, hA1_1, hR1_1, hR2_1, hPres1, hAddr48⟩ :=
    eval_step0 e m a hText hEntOff hBoard0 hView0 hWinCode hBaseAlign hCode0 hImgRead hCanReadWin hEnt hAdm
  obtain ⟨m2, s2, hs1, hs2_def, hb2, hv2, hPc2, hCode2, hMem2, hA2_2, hA1_2, hR1_2, hR2_2, hPres2⟩ :=
    eval_step1 e m a m1 s1 hText hWinCode hBaseAlign hImgRead hb1 hv1 hPc1 hCode1 hA2_1 hA1_1 hR1_1 hR2_1 hPres1
  obtain ⟨m3, s3, hs2, hs3_def, hb3, hv3, hPc3, hCode3, hMem3_2, hA2_3, hA1_3, hR1_3, hR2_3, hPres3⟩ :=
    eval_step2 e m a m2 s2 hText hWinCode hBaseAlign hImgRead hb2 hv2 hPc2 hCode2 hA2_2 hA1_2 hR1_2 hR2_2 hPres2
  have hMem3 : s3.mem = m := by rw [hMem3_2, hMem2, hMem1]; exact funext hAdm.memory
  rcases hEnt with ⟨_, hVFits, hOAlign, hOFits, _⟩
  have hValRead1 : spec.readable m a (addr (a.validator + 48)) := by
    change Within a.validator 128 (addr (a.validator + 48))
    simpa using addr_within_sub hVFits (off := 48) (k := 1) (by omega) (j := 0) (by omega)
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) (j := j) hj
  have hOutCan : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).1
  have hWinOut : RAMWindow (addr a.out) 8 :=
    ramWindow8_of (by
      have hlt : a.out < 2 ^ 64 := by unfold Fits at hOFits; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold Fits at hOFits; exact hOFits) hCanReadWin hOutCan
  have hAlignOut : (addr a.out).toNat % 8 = 0 := by
    have hlt : a.out < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hOAlign]
  let outVal : Addr := if hasEth1Bool m a then 1#64 else 0#64
  -- Step 3: c.sd a2, 0(a1)
  obtain ⟨m4, hs3, hb4, hv4⟩ :=
    step_3 e m3 s3 hb3 hv3 hBaseAlign hWinCode hText hImgRead hPc3 hCode3 (hA1_3 ▸ hWinOut) (hA1_3 ▸ hAlignOut)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 inst3 := ⟨_, rfl⟩
  rw [← hs4_def] at hv4
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4_def]; simp [cpuStep, inst3, hPc3, BitVec.add_assoc]
  have hMem4 : s4.mem = store64Mem m (addr a.out) outVal := by
    rw [hs4_def]; simp [cpuStep, inst3, hA1_3, hA2_3, hMem3]; rfl
  have hCode4 : ∀ i < 16, s4.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    intro i hi
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart _ hw
      change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      rw [hText]
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
      omega
    rw [hMem4, store64Mem_outside m hOFits outVal _ hnw]
    have hm3 : s3.mem (e.base + BitVec.ofNat 64 i) = m (e.base + BitVec.ofNat 64 i) := by rw [hMem3]
    exact hm3.symm.trans (hCode3 i hi)
  have hA1_4 : s4.reg 11#5 = addr a.out := by rw [hs4_def]; simp [cpuStep, inst3, CPU.reg]; exact hA1_3
  have hR1_4 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_def]; simp [cpuStep, inst3, CPU.reg]; exact hR1_3
  have hR2_4 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_def]; simp [cpuStep, inst3, CPU.reg]; exact hR2_3
  have hPres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4_def]; simp [cpuStep, inst3, CPU.reg]; exact hPres3 r hr
  -- Step 4: c.li a0, 0
  obtain ⟨m5, hs4, hb5, hv5⟩ :=
    step_4 e m4 s4 hb4 hv4 hBaseAlign hWinCode hText hImgRead hPc4 hCode4
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 inst4 := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs5_def]; simp [cpuStep, inst4, hPc4, writeRegCpu, BitVec.add_assoc]
  have hMem5 : s5.mem = store64Mem m (addr a.out) outVal := by
    rw [hs5_def]; simp [cpuStep, inst4, writeRegCpu, hMem4]
  have hA0_5 : s5.reg 10#5 = 0#64 := by rw [hs5_def]; simp [cpuStep, inst4, writeRegCpu, CPU.reg]
  have hR1_5 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def]; simp [cpuStep, inst4, writeRegCpu, CPU.reg]; exact hR1_4
  have hR2_5 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def]; simp [cpuStep, inst4, writeRegCpu, CPU.reg]; exact hR2_4
  have hPres5 : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨hne10, _⟩ := lp64dPreserved_ne_10_12 hr
    rw [hs5_def]; simp [cpuStep, inst4, writeRegCpu, CPU.reg, hne10]; exact hPres4 r hr
  have hCode5 : ∀ i < 16, s5.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    intro i hi; rw [hs5_def]; simp only [cpuStep, inst4, writeRegCpu]; exact hCode4 i hi
  -- Step 5: c.jr ra
  obtain ⟨mf, hs5, hbf, hvf⟩ :=
    step_5 e m5 s5 hb5 hv5 hBaseAlign hWinCode hText hImgRead hPc5 hCode5 (by rw [hR1_5]; exact hAdm.raEven)
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep s5 inst5 := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  let evs : List Event := [
    ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu inst0, none⟩,
    ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩,
    ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩,
    ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩,
    ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩,
    ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 inst5, none⟩
  ]
  have hWalk : SailWalk e.canRead e.sail e.cpu mf f evs :=
    .step (by intro h; simp [inst0, inst5] at h) hs0 hs1_def hv1
      (.step (by intro h; simp [inst1, inst5] at h) hs1 hs2_def hv2
        (.step (by intro h; simp [inst2, inst5] at h) hs2 hs3_def hv3
          (.step (by intro h; simp [inst3, inst5] at h) hs3 hs4_def hv4
            (.step (by intro h; simp [inst4, inst5] at h) hs4 hs5_def hv5
              (.last rfl hs5 hf_def hvf)))))
  have hExec : e.execRun e.sail e.cpu mf f evs := hExecRun ▸ hWalk
  have hStat : (f.reg 10#5).toNat = Status.OK := by
    rw [hf_def]; simp only [cpuStep, inst5]
    change (s5.reg 10#5).toNat = Status.OK
    rw [hA0_5]; rfl
  have hMemF : f.mem = store64Mem m (addr a.out) outVal := by rw [hf_def]; simp [cpuStep, inst5, hMem5]
  have hHold : HoldsU64 f.mem a.out (if hasEth1Bool m a then 1 else 0) := by
    rw [hMemF]; exact holdsU64_store64Mem m a.out hOFits (hasEth1Bool m a)
  have hUnch : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem p = m p := by
    intro p hnw _; rw [hMemF]; exact store64Mem_outside m hOFits outVal p hnw
  have hRet : Returned e ⟨mf, f⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hf_def]; simp only [cpuStep, inst5]
      change (s5.reg 1#5 &&& ~~~(1 : Addr)) = e.cpu.reg 1
      rw [hR1_5]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; rw [hf_def]; simp [cpuStep, inst5, CPU.reg]; exact hPres5 r hr
  have hda0 : dataAccessesAt e.cpu inst0 = [⟨false, addr (a.validator + 48), 1⟩] := by
    simp [dataAccessesAt, inst0, hAddr48]
  have hda1 : dataAccessesAt s1 inst1 = [] := by simp [dataAccessesAt, inst1]
  have hda2 : dataAccessesAt s2 inst2 = [] := by simp [dataAccessesAt, inst2]
  have hda3 : dataAccessesAt s3 inst3 = [⟨true, addr a.out, 8⟩] := by
    simp [dataAccessesAt, inst3, hA1_3]
  have hda4 : dataAccessesAt s4 inst4 = [] := by simp [dataAccessesAt, inst4]
  have hda5 : dataAccessesAt s5 inst5 = [] := by simp [dataAccessesAt, inst5]
  have hReadsEq : (Contract.project e f evs).reads =
      [addr (a.validator + 48)].filter (nonStackImageFilter e) := by
    change Contract.dataBytes e false evs = _
    unfold Contract.dataBytes nonStackImageFilter
    simp only [evs, hda0, hda1, hda2, hda3, hda4, hda5, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      DataAccess.addresses, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero]
  have hWritesEq : (Contract.project e f evs).writes =
      (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
    change Contract.dataBytes e true evs = _
    unfold Contract.dataBytes
    simp only [evs, hda0, hda1, hda2, hda3, hda4, hda5, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil,
      show (false == true) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      DataAccess.addresses]
    rw [List.filter_eq_self]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hw := hOutWrite j hj
    have hns : ¬Contract.stack e (addr a.out + BitVec.ofNat 64 j) := fun hs => (hAdm.stackApart _ hs).2.2 hw
    have hni : ¬image e (addr a.out + BitVec.ofNat 64 j) := fun hi => hAdm.dataApart _ hw hi
    simp [hns, hni]
  have hCallsEq : (Contract.project e f evs).calls = [] := by
    change Contract.calls e evs = []
    simp [Contract.calls, evs]
  have hStackEq : (Contract.project e f evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hR2_1
    · exact hR2_2
    · exact hR2_3
    · exact hR2_4
    · exact hR2_5
  refine ⟨mf, f, evs, hExec, hStat, hHold, hUnch, ?_, ?_, hCallsEq, hStackEq, rfl, hRet,
    hReadsEq, hWritesEq, hCallsEq, rfl, rfl⟩
  · intro p hp; rw [hWritesEq] at hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact hOutWrite j hj
  · intro p hp; rw [hReadsEq] at hp
    simp only [List.mem_filter, List.mem_singleton] at hp
    rcases hp with ⟨rfl, _⟩
    exact Or.inl hValRead1

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm⟩
  obtain ⟨mf, f, evs, hExec, hStat, hHold, hUnch, hWr, hRd, hCl, hStk, hLen, hRet, _⟩ :=
    eval_fn e m a hEnt hFix hAdm
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hExec, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  rcases hFix with ⟨_, _, _, _, _, _, _, _, _, _, hExecRun⟩
  rw [hExecRun] at hExec hExec'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hExec hExec'
  refine ⟨?_, hRet⟩
  exact
    { result := ⟨hStat, hHold⟩
      writes := fun p hp => Or.inl (hWr p hp)
      reads := fun p hp =>
        match hRd p hp with
        | Or.inl h => Or.inl h
        | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hns => hUnch p hnw hns
      rollback := fun hnz p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCl] at hc; cases hc
      stack := by rw [hStk]; exact Nat.zero_le _
      steps := by change evs.length ≤ 6; rw [hLen]; exact Nat.le_refl _
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt1 hEnt2
    ⟨hFix1, hAdm1⟩ ⟨hFix2, hAdm2⟩ hPub _hMem hex1 hex2
  obtain ⟨mf1, f1', evs1, hEx1, _, _, _, _, _, _, _, _, _, htr1⟩ :=
    eval_fn e₁ m₁ a hEnt1 hFix1 hAdm1
  obtain ⟨mf2, f2', evs2, hEx2, _, _, _, _, _, _, _, _, _, htr2⟩ :=
    eval_fn e₂ m₂ a hEnt2 hFix2 hAdm2
  rcases hex1 with ⟨evs1', hEx1', rfl⟩
  rcases hex2 with ⟨evs2', hEx2', rfl⟩
  have hER1 : e₁.execRun = SailWalk e₁.canRead := by
    rcases hFix1 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  have hER2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hFix2 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  rw [hER1] at hEx1 hEx1'
  rw [hER2] at hEx2 hEx2'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx1 hEx1'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx2 hEx2'
  rcases htr1 with ⟨hrd1, hwr1, hcl1, heff1, hst1⟩
  rcases htr2 with ⟨hrd2, hwr2, hcl2, heff2, hst2⟩
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ :=
    nonStackImageFilter_eq e₁ e₂ hPub.1 hPub.2.1 hPub.2.2.2.1 hPub.2.2.2.2.2.2.1
  refine ⟨?_, ?_, hcl1.trans hcl2.symm, heff1.trans heff2.symm, hst1.trans hst2.symm⟩
  · rw [hrd1, hrd2, hfilt]
  · rw [hwr1, hwr2]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨0x80010000, 0x80020000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001010) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010080) ||
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008)
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001010 then
    bytes0[p.toNat - 0x80001000]!.toBitVec
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) bytes0[n]!.toBitVec

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertCode {} 0x80001000 16) 0x80010000 128) 0x80020000 8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (bytes0[k - base]!.toBitVec) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hVal) | hOut
  · have hRef : wRefMem p = bytes0[p.toNat - 0x80001000]!.toBitVec := by
      dsimp only [wRefMem]
      split
      · rfl
      · omega
    rw [hRef]
    have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 128) := by omega
    have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
    simp only [hCode.1, show p.toNat < 0x80001000 + 16 by omega, h1, h2, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      dsimp only [wRefMem]
      split
      · omega
      · rfl
    rw [hRef]
    have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
    simp only [hVal.1, show p.toNat < 0x80010000 + 128 by omega, h2, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      dsimp only [wRefMem]
      split
      · omega
      · rfl
    rw [hRef]
    simp only [hOut.1, show p.toNat < 0x80020000 + 8 by omega, and_self, ↓reduceIte]

private def wRegFn : Reg → Addr
  | 1#5 => 0x80002000#64
  | 2#5 => wSp
  | 10#5 => addr wArgs.validator
  | 11#5 => addr wArgs.out
  | _ => 0#64

private def wCPU : CPU :=
  { pc := wBase
    regs := wRegFn
    mem := wRefMem }

private def wSail : SailMachine :=
  scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 16
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := ScalarBoard wSail
    placed := RAMWindow wBase 16 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 16, wCPU.mem (wBase + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec
    imageRead := ∀ p, image ⟨wSail, wCPU, wBase, 16, 0, 0, fun _ => "", True, True, True, True, wCanRead, wCanWrite, SailWalk wCanRead⟩ p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardW : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := by
    intro p hp
    have hMemEq : wSail.mem = wInitMem := rfl
    rw [hMemEq]
    exact wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : RAMWindow wBase 16 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 16, wCPU.mem (wBase + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001010 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ p, image wEnv p → wCanRead p 1 = true := by
    intro p hp
    unfold image Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    simp only [wEnv] at hp
    rw [hwb] at hp
    simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hp.1, by omega⟩)
  have hv0 : ⟨none, .mainnet, some .capella, 0⟩ ∈ variants := by decide
  have hHasImW : HasImage wEnv ⟨none, .mainnet, some .capella, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [wEnv, image], fun p hp => by
      simp only [wEnv, wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
      rcases hp with (h | h) | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  have hFixW : fixEnv wEnv := ⟨⟨none, .mainnet, some .capella, 0⟩, hv0, hHasImW⟩
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨hFixW, ?_⟩⟩
  · refine ⟨by decide, by unfold Fits; simp [wArgs], by decide, by unfold Fits; simp [wArgs],
      Or.inr (by simp [wArgs])⟩
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, wArgs]
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp hImg
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      unfold image Within at hImg
      have hwb : wBase.toNat = 0x80001000 := by decide
      simp only [wEnv] at hImg
      rw [hwb] at hImg
      omega
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp
      simp only [wEnv, wCanRead, Bool.or_eq_true, decide_eq_true_eq]
      change readable wRefMem wArgs p at hp
      unfold readable Within at hp
      simp only [wArgs] at hp
      exact Or.inl (Or.inr hp)
    · intro p hp
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      refine ⟨?_, ?_⟩
      · simp only [wEnv, wCanRead, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr hp
      · simp only [wEnv, wCanWrite, decide_eq_true_eq]
        exact hp

end Witness

end Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential

namespace Lantern.RISCV64.lantern_has_eth1_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasEth1WithdrawalCredential.Args :=
  Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.HasEth1WithdrawalCredential.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.HasEth1WithdrawalCredential.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.HasEth1WithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.HasEth1WithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.Witness.nonVacuity

end Lantern.RISCV64.lantern_has_eth1_withdrawal_credential
end
