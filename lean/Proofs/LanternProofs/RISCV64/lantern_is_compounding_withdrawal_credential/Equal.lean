import LanternReference.IsCompoundingWithdrawalCredential
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence proof for
`lantern_is_compounding_withdrawal_credential` (Electra+ `fork` object).

Assembly (`asm/core/riscv64/helpers.s`):
- `0x00`: `lbu   a2, 0(a0)`   (`0x00054603`)
- `0x04`: `addi  a2, a2, -2`  (`0x1679`, `c.addi a2, -2`)
- `0x06`: `seqz  a2, a2`      (`0x00163613`, `sltiu a2, a2, 1`)
- `0x0a`: `sd    a2, 0(a1)`   (`0xe190`, `c.sd a2, 0(a1)`)
- `0x0c`: `li    a0, 0`       (`0x4501`, `c.li a0, 0`)
- `0x0e`: `ret`               (`0x8082`, `c.jr ra`)

Covers all 7 `ARCHITECTURE.md` §8 guarantee groups (`equal`, `publicTrace`, `nonVacuity`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential

open Lantern.Reference Lantern.Reference.IsCompoundingWithdrawalCredential
open Lantern.Contract Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_compounding_withdrawal_credential (bytes0 relocations0)
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

abbrev spec := Lantern.Reference.IsCompoundingWithdrawalCredential.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

def inst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1))
def inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 12#5))
def inst2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU))
def inst3 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
def inst4 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
def inst5 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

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
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1)) =>
      [{ write := false, address := s.reg 10#5, bytes := 1 }]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [{ write := true, address := s.reg 11#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1)) =>
      cpuPut (cpuAdvance s 4) 12#5 ((s.mem (s.reg 10#5)).zeroExtend 64)
  | .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64)
  | .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) 12#5
        (if (s.reg 12#5).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 ((0#6 : BitVec 6).signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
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

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  relocations0 = [] ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Proofs for `bytes0` -/

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_decode_register (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00054603#32).run s = .ok inst0 s := by
  unfold ext_decode encdec_backwards inst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1679#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst1
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00163613#32).run s = .ok inst2 s := by
  unfold ext_decode encdec_backwards inst2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst4
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst5
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

/-! ## Helper Lemmas -/

private theorem addr_within_sub {base n off k : Nat} (hfit : Fits base n)
    (hoff : off + k ≤ n) {j : Nat} (hj : j < k) :
    Within base n (addr (base + off) + BitVec.ofNat 64 j) := by
  have h1 : (addr (base + off) + BitVec.ofNat 64 j).toNat = base + off + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb1 : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb2 : j < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb3 : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3]
  unfold Within; rw [h1]; omega

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {k : Nat}
    (h : ∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a k = true := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · simpa using h 0 (Nat.zero_lt_succ k')
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + j = j + 1 by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem ramWindow_of_canRead8 (canRead : Addr → Nat → Bool)
    (hCR : ∀ a, canRead a 1 = true → RAMWindow a 1)
    {base : Nat} (hfit : Fits base 8)
    (hperm : ∀ j < 8, canRead (addr base + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr base) 8 := by
  have h0 := hCR _ (hperm 0 (by omega))
  have h7 := hCR _ (hperm 7 (by omega))
  simp only [BitVec.add_zero] at h0
  have hb8 : base + 8 ≤ 2 ^ 64 := hfit
  have h7nat : (addr base + BitVec.ofNat 64 7).toNat = base + 7 := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + 7 < 2 ^ 64)]
  have hbnat : (addr base).toNat = base := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
  unfold RAMWindow at h0 h7 ⊢
  rw [h7nat] at h7
  exact ⟨h0.1, by rw [hbnat]; omega⟩

private theorem read16_code (s : CPU) (base : Addr) (off : Nat) (hoff : off + 1 < 16)
    (hMem : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((bytes0[off + 1]!.toBitVec).append (bytes0[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_code (s : CPU) (base : Addr) (off : Nat) (hoff : off + 3 < 16)
    (hMem : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((bytes0[off + 3]!.toBitVec).append (bytes0[off + 2]!.toBitVec)).append
        (bytes0[off + 1]!.toBitVec)).append (bytes0[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) (by omega)
  have h2 := hMem (off + 2) (by omega)
  have h3 := hMem (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem signExtend_neg2_6_64 :
    ((0x3e#6 : BitVec 6).signExtend 64) = (0xfffffffffffffffe#64 : BitVec 64) := by
  decide

private theorem signExtend_neg2_6_12_64 :
    (((0x3e#6 : BitVec 6).signExtend 12).signExtend 64) = (0xfffffffffffffffe#64 : BitVec 64) := by
  decide

private theorem sltiu1_addi_neg2_zeroExtend (b : BitVec 8) :
    (if (b.zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64).toNat <
        ((1#12 : BitVec 12).signExtend 64).toNat
     then 1#64 else 0#64) = (if b = 2#8 then 1#64 else 0#64) := by
  have hb : b.toNat < 256 := b.isLt
  have h1 : ((1#12 : BitVec 12).signExtend 64).toNat = 1 := by decide
  have hneg2 : ((0x3e#6 : BitVec 6).signExtend 64).toNat = 2 ^ 64 - 2 := by decide
  have hz : (b.zeroExtend 64).toNat = b.toNat := by
    change (b.setWidth 64).toNat = b.toNat
    simp [BitVec.toNat_setWidth]; omega
  rw [h1]
  by_cases hbe : b = 2#8
  · subst hbe; decide
  · have hsum : 1 ≤ (b.zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64).toNat := by
      have hne2 : b.toNat ≠ 2 := fun h => hbe (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [BitVec.toNat_add, hz, hneg2]
      by_cases hlt : b.toNat < 2
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hge3 : 3 ≤ b.toNat := by omega
        rw [show b.toNat + (2 ^ 64 - 2) = 2 ^ 64 + (b.toNat - 2) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hnot : ¬((b.zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64).toNat < 1) := by omega
    simp only [hbe, hnot, ↓reduceIte]

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 64)
    (hfit : Fits base 8) (p : Address) (hnot : ¬Within base 8 p) :
    store64Mem m (addr base) v p = m p := by
  have heq : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heqp
    apply hnot
    rw [heqp]
    simpa only [Nat.add_zero] using addr_within_sub hfit (off := 0) (by omega) hj
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  have h4 := heq 4 (by omega); have h5 := heq 5 (by omega)
  have h6 := heq 6 (by omega); have h7 := heq 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store64Mem, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 64)
    (hfit : Fits base 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 8, (addr base + BitVec.ofNat 64 k).toNat = base + k := by
    intro k hk
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : base + k < 2 ^ 64)]
  have haddr : ∀ k < 8, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [hnat k hk, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  have hne : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := fun k hk hne heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hnat k hk, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at h1
    omega
  rw [← haddr j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [store64Mem] <;> omega

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

/-! ## Opaque Per-Instruction Step Lemmas (`step_0 .. step_5`) -/

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 0)
    (hWin0 : RAMWindow (s.reg 10#5) 1) (hCan0 : canReadSpan canRead (s.reg 10#5) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst0) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.add_zero]; omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 16 → canReadSpan canRead s.pc d = true := by
    intro d hd
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    rw [hPc, BitVec.add_zero]
    unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00054603#32 := by
    rw [hPc, read32_code s base 0 (by decide) hCode]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_code s base 0 (by decide) hCode]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hex := execute_LOAD1_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    10#5 12#5 0#12 true hboardNext (hAgree.regs.next _) hramNext
  have ha0 : s.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 10#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  rw [ha0] at hex
  have hex' := hex hWin0 hCan0
  simp only [ite_true] at hex'
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst0 12#5 ((s.mem (s.reg 10#5)).zeroExtend 64) hex'
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide))
    (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_zero]
      apply canReadSpan_of
      intro j hj
      apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (2 + j) < 2 ^ 64)]
      omega)
    0x00054603#32 hw32 hnrvc inst0 (dec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst1) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 4) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 4) (size := 4) (by decide)
  have hSpan : ∀ d, 4 + d ≤ 16 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (4 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x1679#16 := by
    rw [hPc, read16_code s base 4 (by decide) hCode]; decide
  have hrvc : isRVC (0x1679#16 : BitVec 16) = true := by decide
  let exp1 : instruction :=
    .Make_instruction_I (.ITYPE ((0x3e#6 : BitVec 6).signExtend 12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  have hexpand : (executeSupported inst1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, inst1, exp1]
    rfl
  have hexec0 := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x3e#6 : BitVec 6).signExtend 12) 12#5 12#5 .ADDI
  dsimp only at hexec0
  rw [signExtend_neg2_6_12_64, ← signExtend_neg2_6_64] at hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst1 exp1 12#5
      (s.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) hexpand hexec0
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x1679#16 hw16 hrvc inst1 (dec1 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst2) := by
  have hPcNat : s.pc.toNat = base.toNat + 6 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)]
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPcNat]; omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 6) (size := 4) (by decide)
  have hSpan : ∀ k, 6 + k ≤ 16 → canReadSpan canRead s.pc k = true := fun k hk => by
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (6 + j) < 2 ^ 64)]
    omega
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat]
    apply decide_eq_false
    rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    intro h0
    have := Int.ofNat.inj h0
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00163613#32 := by
    rw [hPc, read32_code s base 6 (by decide) hCode]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_code s base 6 (by decide) hCode]; decide
  have hex := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#12 12#5 12#5 .SLTIU
  dsimp only at hex
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst2 12#5
      (if (s.reg 12#5).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1#64 else 0#64) hex
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun h4 => absurd h4 (by rw [hnot4]; decide))
    (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of
      intro j hj
      apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 6 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (6 + 2 + j) < 2 ^ 64)]
      omega)
    0x00163613#32 hw32 hnrvc inst2 (dec2 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 10)
    (hWinOut : RAMWindow (s.reg 11#5) 8) (hAlignOut : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst3) := by
  have hPcNat : s.pc.toNat = base.toNat + 10 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 10 < 2 ^ 64)]
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPcNat]; omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 10) (size := 2) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat]
    apply decide_eq_false
    rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    intro h0
    have := Int.ofNat.inj h0
    omega
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h4 =>
    absurd h4 (by rw [hnot4]; decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (10 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0xe190#16 := by
    rw [hPc, read16_code s base 10 (by decide) hCode]; decide
  have hrvc : isRVC (0xe190#16 : BitVec 16) = true := by decide
  have hexpand : (executeSupported inst3).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, inst3]
    have h1 : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := rfl
    have h2 : creg2reg_idx (.Cregidx 4#3) = .Regidx 12#5 := rfl
    simp [h1, h2, zero_extend, Sail.BitVec.zeroExtend]
  have h012 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hWinOut' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [h012, BitVec.add_zero] using hWinOut
  have hAlignOut' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa only [h012, BitVec.add_zero] using hAlignOut
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst3 12#5 11#5 0#12 hWinOut' hAlignOut' hexpand
  have hcpu_eq :
      { s with
        pc := (cpuAdvance s 2).pc
        mem := fun p =>
          if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 7#64 then (s.reg 12#5).extractLsb' 56 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 6#64 then (s.reg 12#5).extractLsb' 48 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 5#64 then (s.reg 12#5).extractLsb' 40 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 4#64 then (s.reg 12#5).extractLsb' 32 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 3#64 then (s.reg 12#5).extractLsb' 24 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 2#64 then (s.reg 12#5).extractLsb' 16 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 1#64 then (s.reg 12#5).extractLsb' 8 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 12#5).extractLsb' 0 8
          else s.mem p } = cpuStep s inst3 := by
    simp only [h012, BitVec.add_zero]
    rfl
  rw [hcpu_eq] at hagree'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun h4 => absurd h4 (by rw [hnot4]; decide))
    0xe190#16 hw16 hrvc inst3 (dec3 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some inst4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst4) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 12 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 12) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 12) (size := 4) (by decide)
  have hSpan : ∀ d, 12 + d ≤ 16 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (12 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_code s base 12 (by decide) hCode]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp4 : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported inst4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp4) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, inst4, exp4]
    rfl
  have hexec0 := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hexec0
  have hz0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  have hzero : 0#64 + (0#12 : BitVec 12).signExtend 64 = ((0#6 : BitVec 6).signExtend 64) := by decide
  rw [hz0, hzero] at hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst4 exp4 10#5 ((0#6 : BitVec 6).signExtend 64) hexpand hexec0
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 hrvc inst4 (dec4 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hRaEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst5) := by
  have hPcNat : s.pc.toNat = base.toNat + 14 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)]
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPcNat]; omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 14) (size := 2) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat]
    apply decide_eq_false
    rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    intro h0
    have := Int.ofNat.inj h0
    omega
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h4 =>
    absurd h4 (by rw [hnot4]; decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (14 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_code s base 14 (by decide) hCode]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp5 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported inst5).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp5) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, inst5, exp5]
    rfl
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec0 := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    hboardNext 1#5 0#5 (cpuAdvance s 2).pc (lookup_setNextPC m _) hRaEven
  have hexec0' : (executeSupported exp5).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp5, zreg]
    exact hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst5 exp5 (s.reg 1#5) hexpand hexec0'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun h4 => absurd h4 (by rw [hnot4]; decide))
    0x8082#16 hw16 hrvc inst5 (dec5 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

/-! ## Execution Summary (`eval_3_5`, `eval_fn`) -/

private theorem eval_3_5 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (m3 : SailMachine) (s3 : CPU) (hB3 : ScalarBoard m3) (hV3 : StateAgrees e.canRead m3 s3)
    (hPc3 : s3.pc = e.base + BitVec.ofNat 64 10)
    (hA1_3 : s3.reg 11#5 = addr a.out)
    (hA2_3 : s3.reg 12#5 = (if isCompoundingBool m a then 1#64 else 0#64))
    (hRa3 : s3.reg 1#5 = e.cpu.reg 1#5)
    (hSp3 : s3.reg 2#5 = e.cpu.reg 2#5)
    (hPres3 : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hMem3 : ∀ p, s3.mem p = m p) :
    ∃ ms f evs,
      SailWalk e.canRead m3 s3 ms f evs ∧
      evs.length = 3 ∧
      f.mem = store64Mem m (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) ∧
      (f.reg 10#5).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs =
        ((List.range 8).map (fun k => e.cpu.reg 11#5 + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = [] ∧
      ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
  rcases hEnt with ⟨_, _, hOAlign, hOFits, _⟩
  rcases hFix with ⟨hText, _, _, _, _, hPlacedEq, hImgReadEq, hCanReadWin, _⟩
  have hPlaced : RAMWindow e.base 16 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 16, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    simpa [bytes0] using hPlacedEq ▸ hAdm.placed
  rcases hPlaced with ⟨hWinCode, hBaseAlign, hCodeBytes⟩
  have hImgRead : ∀ p, Within e.base.toNat 16 p → e.canRead p 1 = true := by
    intro p hp
    apply (hImgReadEq ▸ hAdm.imageRead) p
    show Within e.base.toNat e.textBytes p
    rw [hText]; exact hp
  have hMem0 : ∀ p, e.cpu.mem p = m p := hAdm.memory
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h
  have hCode3 : ∀ i < 16, s3.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem3, ← hMem0]; exact hCodeBytes i hi
  have hWinOut : RAMWindow (s3.reg 11#5) 8 := by
    rw [hA1_3]
    apply ramWindow_of_canRead8 e.canRead hCanReadWin hOFits
    intro j hj
    have hsub := addr_within_sub hOFits (off := 0) (by omega) hj
    simp only [Nat.add_zero] at hsub
    exact (hAdm.writePerm _ hsub).1
  have hAlignOut : (s3.reg 11#5).toNat % 8 = 0 := by
    rw [hA1_3, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOFits; omega : a.out < 2 ^ 64)]
    exact hOAlign
  -- Step 3: c.sd a2, 0(a1)
  let s4 := cpuStep s3 inst3
  obtain ⟨m4, hStep3, hB4, hV4⟩ :=
    step_3 m3 s3 e.base hB3 hV3 hWinCode hBaseAlign hImgRead hCode3 hPc3 hWinOut hAlignOut
  have hs4 : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 11#5) (s3.reg 12#5) } := rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4]; dsimp only [cpuAdvance]; rw [hPc3, BitVec.add_assoc]; rfl
  have hMem4_eq : s4.mem = store64Mem m (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) := by
    funext p
    rw [hs4]
    dsimp only [cpuAdvance]
    rw [hA1_3, hA2_3, show s3.mem = m from funext hMem3]
  have hCode4 : ∀ i < 16, s4.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    have hnot : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hwin
      apply hAdm.dataApart (e.base + BitVec.ofNat 64 i) hwin
      show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      rw [hText, show bytes0.size = 16 from rfl]
      unfold Within
      have hlt := hWinCode.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
      omega
    rw [hMem4_eq, store64Mem_outside m a.out _ hOFits _ hnot, ← hMem0]
    exact hCodeBytes i hi
  -- Step 4: c.li a0, 0
  let s5 := cpuStep s4 inst4
  obtain ⟨m5, hStep4, hB5, hV5⟩ :=
    step_4 m4 s4 e.base hB4 hV4 hWinCode hBaseAlign hImgRead hCode4 hPc4
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 14 := by
    change (cpuPut (cpuAdvance s4 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc]; rfl
  have hMem5 : s5.mem = s4.mem := by
    change (cpuPut (cpuAdvance s4 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).mem = _
    rw [cpuPut_mem, cpuAdvance_mem]
  have hCode5 : ∀ i < 16, s5.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem5]; exact hCode4 i hi
  have hRa5 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s4 2) 10#5 _).reg 1#5 = _
    rw [cpuPut_reg, cpuAdvance_reg, hs4]
    exact hRa3
  have hRaEven5 : (s5.reg 1#5).toNat % 2 = 0 := by rw [hRa5]; exact hAdm.raEven
  -- Step 5: c.jr ra
  let s6 := cpuStep s5 inst5
  obtain ⟨m6, hStep5, _, hV6⟩ :=
    step_5 m5 s5 e.base hB5 hV5 hWinCode hBaseAlign hImgRead hCode5 hPc5 hRaEven5
  let evs : List Event :=
    [⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 inst5, none⟩]
  have hWalk : SailWalk e.canRead m3 s3 m6 s6 evs :=
    .step (by intro h; cases h) hStep3 rfl hV4
      (.step (by intro h; cases h) hStep4 rfl hV5
        (.last rfl hStep5 rfl hV6))
  have hMem6_eq : s6.mem = store64Mem m (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) := by
    change ({ s5 with pc := s5.reg 1#5 }).mem = _
    exact hMem5.trans hMem4_eq
  have hA0_6 : (s6.reg 10#5).toNat = 0 := by
    have h5 : s5.reg 10#5 = ((0#6 : BitVec 6).signExtend 64) := by
      change (cpuPut (cpuAdvance s4 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).reg 10#5 = _
      rw [cpuPut_reg]; rfl
    change (CPU.reg { s5 with pc := s5.reg 1#5 } 10#5).toNat = 0
    have hreg : CPU.reg { s5 with pc := s5.reg 1#5 } 10#5 = s5.reg 10#5 := rfl
    rw [hreg, h5]; decide
  have hRet : Returned e ⟨m6, s6⟩ := by
    refine ⟨?_, fun r hr => ?_⟩
    · change ({ s5 with pc := s5.reg 1#5 }).pc = e.cpu.reg 1#5
      exact hRa5
    · have hne0 : ¬(BitVec.ofNat 5 r = (0 : Reg)) := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change CPU.reg { s5 with pc := s5.reg 1#5 } (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      change (cpuPut (cpuAdvance s4 2) 10#5 _).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [cpuPut_reg, ite_eq_right_iff.mpr (fun h => absurd h hne0),
        ite_eq_right_iff.mpr (fun h => absurd h hne10), cpuAdvance_reg, hs4]
      exact hPres3 r hr
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4]; exact hSp3
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s4 2) 10#5 _).reg 2#5 = _
    rw [cpuPut_reg]; exact hSp4
  have hreads : dataBytes e false evs = [] := by
    dsimp only [dataBytes, evs]
    simp [dataAccessesAt, inst3, inst4, inst5]
  have hwrites : dataBytes e true evs =
      ((List.range 8).map (fun k => e.cpu.reg 11#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [dataBytes, evs]
    simp [dataAccessesAt, inst3, inst4, inst5, DataAccess.addresses, hA1_3, hA1]
  have hcalls : calls e evs = [] := by
    simp [calls, evs]
  have hstack : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> simp [hSp3, hSp4, hSp5]
  exact ⟨m6, s6, evs, hWalk, rfl, hMem6_eq, hA0_6, hRet, hreads, hwrites, hcalls, hstack⟩

private theorem eval_0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ m1 s1 ev0,
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 s1 ∧
      s1.pc = e.base + BitVec.ofNat 64 4 ∧
      s1.reg 11#5 = addr a.out ∧
      s1.reg 12#5 = (m (addr a.withdrawal_credentials)).zeroExtend 64 ∧
      s1.reg 1#5 = e.cpu.reg 1#5 ∧
      s1.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, s1.mem p = m p) ∧
      (∀ ms f evsTail, SailWalk e.canRead m1 s1 ms f evsTail →
        SailWalk e.canRead e.sail e.cpu ms f (ev0 :: evsTail)) ∧
      dataBytes e false [ev0] =
        [e.cpu.reg 10#5].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true [ev0] = [] ∧
      calls e [ev0] = [] ∧
      ev0.sp = e.cpu.reg 2#5 := by
  have hWFits := hEnt.2.1
  rcases hFix with ⟨hText, hOff, _, hBoardEq, hViewEq, hPlacedEq, hImgReadEq, hCanReadWin, _⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hAdm.board
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hAdm.view
  have hPlaced : RAMWindow e.base 16 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 16, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    simpa [bytes0] using hPlacedEq ▸ hAdm.placed
  rcases hPlaced with ⟨hWinCode, hBaseAlign, hCodeBytes⟩
  have hImgRead : ∀ p, Within e.base.toNat 16 p → e.canRead p 1 = true := by
    intro p hp
    apply (hImgReadEq ▸ hAdm.imageRead) p
    show Within e.base.toNat e.textBytes p
    rw [hText]; exact hp
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hA0 : e.cpu.reg 10#5 = addr a.withdrawal_credentials := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, addr] using h
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h
  have hCan0 : canReadSpan e.canRead (e.cpu.reg 10#5) 1 = true := by
    rw [hA0]
    apply canReadSpan_of
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [BitVec.add_zero]
    exact hAdm.readPerm (addr a.withdrawal_credentials) (by
      show Within a.withdrawal_credentials 32 (addr a.withdrawal_credentials)
      have h := addr_within_sub hWFits (off := 0) (by omega) (show 0 < 32 by omega)
      simpa only [Nat.add_zero, BitVec.add_zero] using h)
  have hWin0 : RAMWindow (e.cpu.reg 10#5) 1 := by
    apply hCanReadWin
    have h := hCan0
    simp only [canReadSpan, Bool.and_eq_true] at h
    exact h.1
  have hMem0 : ∀ p, e.cpu.mem p = m p := hAdm.memory
  let s1 := cpuStep e.cpu inst0
  obtain ⟨m1, hStep0, hB1, hV1⟩ :=
    step_0 e.sail e.cpu e.base hBoard0 hView0 hWinCode hBaseAlign hImgRead hCodeBytes hPc0 hWin0 hCan0
  have hs1 : s1 = cpuPut (cpuAdvance e.cpu 4) 12#5 ((e.cpu.mem (e.cpu.reg 10#5)).zeroExtend 64) := rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_assoc]; rfl
  have hMem1 : ∀ p, s1.mem p = m p := fun p => by
    rw [hs1, cpuPut_mem, cpuAdvance_mem]; exact hMem0 p
  have hA2_1 : s1.reg 12#5 = (m (addr a.withdrawal_credentials)).zeroExtend 64 := by
    rw [hs1, cpuPut_reg]; simp [hA0, hMem0]
  have hA1_1 : s1.reg 11#5 = addr a.out := by
    rw [hs1, cpuPut_reg]; simp [hA1]
  have hRa1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1, cpuPut_reg]; rfl
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1, cpuPut_reg]; rfl
  have hPres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne0 : ¬(BitVec.ofNat 5 r = (0 : Reg)) := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1, cpuPut_reg, ite_eq_right_iff.mpr (fun h => absurd h hne0),
      ite_eq_right_iff.mpr (fun h => absurd h hne12), cpuAdvance_reg]
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu inst0, none⟩
  refine ⟨m1, s1, ev0, hB1, hV1, hPc1, hA1_1, hA2_1, hRa1, hSp1, hPres1, hMem1, ?_, ?_, ?_, ?_, rfl⟩
  · intro ms f evsTail hTail
    exact .step (by intro h; cases h) hStep0 rfl hV1 hTail
  · dsimp only [dataBytes, ev0]
    simp [dataAccessesAt, inst0, DataAccess.addresses, List.range_one]
  · dsimp only [dataBytes, ev0]
    simp [dataAccessesAt, inst0]
  · simp [calls, ev0]

private theorem eval_0_1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ m2 s2 ev0 ev1,
      ScalarBoard m2 ∧ StateAgrees e.canRead m2 s2 ∧
      s2.pc = e.base + BitVec.ofNat 64 6 ∧
      s2.reg 11#5 = addr a.out ∧
      s2.reg 12#5 = (m (addr a.withdrawal_credentials)).zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64 ∧
      s2.reg 1#5 = e.cpu.reg 1#5 ∧
      s2.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, s2.mem p = m p) ∧
      (∀ ms f evsTail, SailWalk e.canRead m2 s2 ms f evsTail →
        SailWalk e.canRead e.sail e.cpu ms f (ev0 :: ev1 :: evsTail)) ∧
      dataBytes e false [ev0, ev1] =
        [e.cpu.reg 10#5].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true [ev0, ev1] = [] ∧
      calls e [ev0, ev1] = [] ∧
      ev0.sp = e.cpu.reg 2#5 ∧ ev1.sp = e.cpu.reg 2#5 := by
  obtain ⟨m1, s1, ev0, hB1, hV1, hPc1, hA1_1, hA2_1, hRa1, hSp1, hPres1, hMem1,
    hWalk0, hR0, hW0, hC0, hSp0⟩ := eval_0 e m a hFix hAdm hEnt
  rcases hFix with ⟨hText, _, _, _, _, hPlacedEq, hImgReadEq, _, _⟩
  have hPlaced : RAMWindow e.base 16 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 16, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    simpa [bytes0] using hPlacedEq ▸ hAdm.placed
  rcases hPlaced with ⟨hWinCode, hBaseAlign, hCodeBytes⟩
  have hImgRead : ∀ p, Within e.base.toNat 16 p → e.canRead p 1 = true := by
    intro p hp
    apply (hImgReadEq ▸ hAdm.imageRead) p
    show Within e.base.toNat e.textBytes p
    rw [hText]; exact hp
  have hCode1 : ∀ i < 16, s1.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem1, ← hAdm.memory]; exact hCodeBytes i hi
  let s2 := cpuStep s1 inst1
  obtain ⟨m2, hStep1, hB2, hV2⟩ :=
    step_1 m1 s1 e.base hB1 hV1 hWinCode hBaseAlign hImgRead hCode1 hPc1
  have hs2 : s2 = cpuPut (cpuAdvance s1 2) 12#5 (s1.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) := rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2, cpuPut_pc, cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hMem2 : ∀ p, s2.mem p = m p := fun p => by
    rw [hs2, cpuPut_mem, cpuAdvance_mem]; exact hMem1 p
  have hA2_2 : s2.reg 12#5 = (m (addr a.withdrawal_credentials)).zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64 := by
    rw [hs2, cpuPut_reg]; simp [hA2_1]
  have hA1_2 : s2.reg 11#5 = addr a.out := by
    rw [hs2, cpuPut_reg]; simp [hA1_1]
  have hRa2 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2, cpuPut_reg]; exact hRa1
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2, cpuPut_reg]; exact hSp1
  have hPres2 : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne0 : ¬(BitVec.ofNat 5 r = (0 : Reg)) := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2, cpuPut_reg, ite_eq_right_iff.mpr (fun h => absurd h hne0),
      ite_eq_right_iff.mpr (fun h => absurd h hne12), cpuAdvance_reg]
    exact hPres1 r hr
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩
  refine ⟨m2, s2, ev0, ev1, hB2, hV2, hPc2, hA1_2, hA2_2, hRa2, hSp2, hPres2, hMem2, ?_, ?_, ?_, ?_, hSp0, hSp1⟩
  · intro ms f evsTail hTail
    exact hWalk0 ms f (ev1 :: evsTail) (.step (by intro h; cases h) hStep1 rfl hV2 hTail)
  · change dataBytes e false ([ev0] ++ [ev1]) = _
    dsimp only [dataBytes] at hR0 ⊢
    simp only [List.flatMap_append, List.filter_append] at hR0 ⊢
    rw [hR0]
    simp [ev1, dataAccessesAt, inst1]
  · change dataBytes e true ([ev0] ++ [ev1]) = _
    dsimp only [dataBytes] at hW0 ⊢
    simp only [List.flatMap_append, List.filter_append] at hW0 ⊢
    rw [hW0]
    simp [ev1, dataAccessesAt, inst1]
  · change calls e ([ev0] ++ [ev1]) = []
    dsimp only [calls] at hC0 ⊢
    simp only [List.filterMap_append] at hC0 ⊢
    rw [hC0]
    simp [ev1]

private theorem eval_0_2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ m3 s3 ev0 ev1 ev2,
      ScalarBoard m3 ∧ StateAgrees e.canRead m3 s3 ∧
      s3.pc = e.base + BitVec.ofNat 64 10 ∧
      s3.reg 11#5 = addr a.out ∧
      s3.reg 12#5 = (if isCompoundingBool m a then 1#64 else 0#64) ∧
      s3.reg 1#5 = e.cpu.reg 1#5 ∧
      s3.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, s3.mem p = m p) ∧
      (∀ ms f evsTail, SailWalk e.canRead m3 s3 ms f evsTail →
        SailWalk e.canRead e.sail e.cpu ms f (ev0 :: ev1 :: ev2 :: evsTail)) ∧
      dataBytes e false [ev0, ev1, ev2] =
        [e.cpu.reg 10#5].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true [ev0, ev1, ev2] = [] ∧
      calls e [ev0, ev1, ev2] = [] ∧
      ev0.sp = e.cpu.reg 2#5 ∧ ev1.sp = e.cpu.reg 2#5 ∧ ev2.sp = e.cpu.reg 2#5 := by
  obtain ⟨m2, s2, ev0, ev1, hB2, hV2, hPc2, hA1_2, hA2_2, hRa2, hSp2, hPres2, hMem2,
    hWalk01, hR01, hW01, hC01, hSp0, hSp1⟩ := eval_0_1 e m a hFix hAdm hEnt
  rcases hFix with ⟨hText, _, _, _, _, hPlacedEq, hImgReadEq, _, _⟩
  have hPlaced : RAMWindow e.base 16 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 16, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := by
    simpa [bytes0] using hPlacedEq ▸ hAdm.placed
  rcases hPlaced with ⟨hWinCode, hBaseAlign, hCodeBytes⟩
  have hImgRead : ∀ p, Within e.base.toNat 16 p → e.canRead p 1 = true := by
    intro p hp
    apply (hImgReadEq ▸ hAdm.imageRead) p
    show Within e.base.toNat e.textBytes p
    rw [hText]; exact hp
  have hCode2 : ∀ i < 16, s2.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem2, ← hAdm.memory]; exact hCodeBytes i hi
  let s3 := cpuStep s2 inst2
  obtain ⟨m3, hStep2, hB3, hV3⟩ :=
    step_2 m2 s2 e.base hB2 hV2 hWinCode hBaseAlign hImgRead hCode2 hPc2
  have hs3 : s3 = cpuPut (cpuAdvance s2 4) 12#5
      (if (s2.reg 12#5).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1#64 else 0#64) := rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs3, cpuPut_pc, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hMem3 : ∀ p, s3.mem p = m p := fun p => by
    rw [hs3, cpuPut_mem, cpuAdvance_mem]; exact hMem2 p
  have hA2_3 : s3.reg 12#5 = (if isCompoundingBool m a then 1#64 else 0#64) := by
    rw [hs3, cpuPut_reg]
    simp only [show (12#5 : Reg) ≠ 0 from by decide, ite_true, ite_false, hA2_2]
    rw [sltiu1_addi_neg2_zeroExtend, isCompoundingBool_eq]
    by_cases hc : m (addr a.withdrawal_credentials) = 2#8 <;> simp [hc]
  have hA1_3 : s3.reg 11#5 = addr a.out := by
    rw [hs3, cpuPut_reg]; simp [hA1_2]
  have hRa3 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3, cpuPut_reg]; exact hRa2
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3, cpuPut_reg]; exact hSp2
  have hPres3 : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne0 : ¬(BitVec.ofNat 5 r = (0 : Reg)) := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3, cpuPut_reg, ite_eq_right_iff.mpr (fun h => absurd h hne0),
      ite_eq_right_iff.mpr (fun h => absurd h hne12), cpuAdvance_reg]
    exact hPres2 r hr
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩
  refine ⟨m3, s3, ev0, ev1, ev2, hB3, hV3, hPc3, hA1_3, hA2_3, hRa3, hSp3, hPres3, hMem3, ?_, ?_, ?_, ?_, hSp0, hSp1, hSp2⟩
  · intro ms f evsTail hTail
    exact hWalk01 ms f (ev2 :: evsTail) (.step (by intro h; cases h) hStep2 rfl hV3 hTail)
  · change dataBytes e false ([ev0, ev1] ++ [ev2]) = _
    dsimp only [dataBytes] at hR01 ⊢
    simp only [List.flatMap_append, List.filter_append] at hR01 ⊢
    rw [hR01]
    simp [ev2, dataAccessesAt, inst2]
  · change dataBytes e true ([ev0, ev1] ++ [ev2]) = _
    dsimp only [dataBytes] at hW01 ⊢
    simp only [List.flatMap_append, List.filter_append] at hW01 ⊢
    rw [hW01]
    simp [ev2, dataAccessesAt, inst2]
  · change calls e ([ev0, ev1] ++ [ev2]) = []
    dsimp only [calls] at hC01 ⊢
    simp only [List.filterMap_append] at hC01 ⊢
    rw [hC01]
    simp [ev2]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      e.execRun e.sail e.cpu ms f evs ∧
      evs.length = 6 ∧
      f.mem = store64Mem m (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) ∧
      (f.reg 10#5).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      dataBytes e false evs =
        [e.cpu.reg 10#5].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun k => e.cpu.reg 11#5 + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 := by
  obtain ⟨m3, s3, ev0, ev1, ev2, hB3, hV3, hPc3, hA1_3, hA2_3, hRa3, hSp3, hPres3, hMem3,
    hPreWalk, hReadsPre, hWritesPre, hCallsPre, hSp0, hSp1, hSp2⟩ :=
    eval_0_2 e m a hFix hAdm hEnt
  obtain ⟨m6, s6, evsTail, hWalkTail, hLenTail, hMem6, hA0_6, hRet, hReadsTail, hWritesTail, hCallsTail, hStackTail⟩ :=
    eval_3_5 e m a hFix hAdm hEnt m3 s3 hB3 hV3 hPc3 hA1_3 hA2_3 hRa3 hSp3 hPres3 hMem3
  let evs : List Event := [ev0, ev1, ev2] ++ evsTail
  have hWalk : e.execRun e.sail e.cpu m6 s6 evs := by
    rw [hFix.2.2.2.2.2.2.2.2]
    exact hPreWalk m6 s6 evsTail hWalkTail
  have hreads : dataBytes e false evs =
      [e.cpu.reg 10#5].filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [evs, dataBytes] at hReadsPre hReadsTail ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.filter_cons,
      List.filter_nil, List.filter_append, List.append_nil] at hReadsPre hReadsTail ⊢
    rw [hReadsPre, hReadsTail, List.append_nil]
  have hwrites : dataBytes e true evs =
      ((List.range 8).map (fun k => e.cpu.reg 11#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [evs, dataBytes] at hWritesPre hWritesTail ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.filter_append, List.append_nil] at hWritesPre hWritesTail ⊢
    rw [hWritesPre, hWritesTail, List.nil_append]
  have hcalls : calls e evs = [] := by
    dsimp only [evs, calls] at hCallsPre hCallsTail ⊢
    simp only [List.filterMap_cons, List.filterMap_nil, List.filterMap_append] at hCallsPre hCallsTail ⊢
    rw [hCallsPre, hCallsTail, List.append_nil]
  have hstack : stackUse e evs = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl) | htail
    · exact hSp0
    · exact hSp1
    · exact hSp2
    · exact hStackTail ev htail
  exact ⟨m6, s6, evs, hWalk, by simp [evs, hLenTail], hMem6, hA0_6, hRet, hreads, hwrites, hcalls, hstack⟩
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hAdm
  rcases hAdm with ⟨hFix, hAdmBase⟩
  obtain ⟨ms, f, evs, hWalk, hLen, hMem, hA0, hRet, hReads, hWrites, hCalls, hStack⟩ :=
    eval_fn e m a hFix hAdmBase hEnt
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hWalk', rfl⟩
  have hExecEq : e.execRun = SailWalk e.canRead := hFix.2.2.2.2.2.2.2.2
  rw [hExecEq] at hWalk hWalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hWalk' hWalk
  refine ⟨?_, hRet⟩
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
    · simp [project, hA0, Status.OK]
    · dsimp only [HoldsU64, u64At, readLE, Nat.add_zero, byteAt, project]
      rw [hMem]
      have hOFits := hEnt.2.2.2.1
      have h2 : a.out + 1 + 1 = a.out + 2 := by omega
      have h3 : a.out + 1 + 1 + 1 = a.out + 3 := by omega
      have h4 : a.out + 1 + 1 + 1 + 1 = a.out + 4 := by omega
      have h5 : a.out + 1 + 1 + 1 + 1 + 1 = a.out + 5 := by omega
      have h6 : a.out + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 6 := by omega
      have h7 : a.out + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 7 := by omega
      have hb0 : store64Mem m (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) (addr a.out) =
          (if isCompoundingBool m a then 1#64 else 0#64).extractLsb' 0 8 := by
        simpa using store64Mem_byte m a.out _ hOFits 0 (by omega)
      have hbk (j : Nat) (hj : j < 8) :
          store64Mem m (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) (addr (a.out + j)) =
          (if isCompoundingBool m a then 1#64 else 0#64).extractLsb' (8 * j) 8 :=
        store64Mem_byte m a.out _ hOFits j hj
      by_cases hcomp : isCompoundingBool m a
      · simp only [hcomp, ite_true] at hb0 hbk ⊢
        rw [h7, h6, h5, h4, h3, h2, hb0,
          hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
          hbk 4 (by omega), hbk 5 (by omega), hbk 6 (by omega), hbk 7 (by omega)]
        decide
      · simp only [hcomp, Bool.false_eq_true, ite_false] at hb0 hbk ⊢
        rw [h7, h6, h5, h4, h3, h2, hb0,
          hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
          hbk 4 (by omega), hbk 5 (by omega), hbk 6 (by omega), hbk 7 (by omega)]
        decide
  · intro p hp
    simp only [project, hWrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hA1 : e.cpu.reg 11#5 = addr a.out := by
      have h := hAdmBase.argRegs 1 (by simp [argsList])
      simpa [argsList, addr] using h
    rw [hA1]
    left
    change Within a.out 8 _
    have hsub := addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hk
    simpa only [Nat.add_zero] using hsub
  · intro p hp
    simp only [project, hReads, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, _⟩
    have hA0' : e.cpu.reg 10#5 = addr a.withdrawal_credentials := by
      have h := hAdmBase.argRegs 0 (by simp [argsList])
      simpa [argsList, addr] using h
    rw [hA0']
    left
    change Within a.withdrawal_credentials 32 _
    have hsub := addr_within_sub hEnt.2.1 (off := 0) (by omega) (show 0 < 32 by omega)
    simpa only [Nat.add_zero, BitVec.add_zero] using hsub
  · intro p hnw _ _
    simp only [project]
    rw [hMem]
    have hnw' : ¬Within a.out 8 p := hnw
    exact store64Mem_outside m a.out _ hEnt.2.2.2.1 p hnw'
  · intro _ p hst; cases hst
  · intro _; rfl
  · intro c hc; simp only [project, hCalls] at hc; cases hc
  · simp only [project, hStack]; exact Nat.le_refl _
  · simp only [project, hLen, stepBound]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base⟩
  rcases hadm2 with ⟨hfix2, hadm2_base⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, hreads1, hwrites1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base he1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, hreads2, hwrites2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 : e₁.execRun = SailWalk e₁.canRead := hfix1.2.2.2.2.2.2.2.2
  have hExecEq2 : e₂.execRun = SailWalk e₂.canRead := hfix2.2.2.2.2.2.2.2.2
  rw [hExecEq1] at hw1 hw1'
  rw [hExecEq2] at hw2 hw2'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hw2' hw2
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, hregs⟩
  have ha0 : e₁.cpu.reg 10#5 = e₂.cpu.reg 10#5 := hregs 10 (by simp [lp64dArgRegs])
  have ha1 : e₁.cpu.reg 11#5 = e₂.cpu.reg 11#5 := hregs 11 (by simp [lp64dArgRegs])
  have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro xs
    congr 1
    funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, hsp', hbound]
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      rw [decide_eq_decide]; simp [image, hbase, htext]
    rw [hs, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, ha0]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, ha1]; exact hfilt_eq _
  · simp [project, hcalls1, hcalls2]
  · rfl
  · simp [project, hlen1, hlen2]

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private def nvCodeBytes : List (BitVec 8) :=
  [0x03#8, 0x46#8, 0x05#8, 0x00#8, 0x79#8, 0x16#8, 0x13#8, 0x36#8,
   0x16#8, 0x00#8, 0x90#8, 0xe1#8, 0x01#8, 0x45#8, 0x82#8, 0x80#8]

private theorem nvCodeBytes_length : nvCodeBytes.length = 16 := rfl

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem nvCodeBytes_eq (i : Nat) (hi : i < 16) :
    nvCodeBytes[i]'hi = bytes0[i]!.toBitVec := by
  match i with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide +revert
  | n + 16 => omega

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x81000000, 0x82000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 16 then
    nvCodeBytes[p.toNat - 0x80000000]!
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 nvCodeBytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.withdrawal_credentials
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 16
  · have hlen : p.toNat - 0x80000000 < nvCodeBytes.length := by
      rw [nvCodeBytes_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      nvCodeBytes (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    simp only [hk, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvCodeBytes (p.toNat - 0x80000000) hlen).symm
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      nvCodeBytes p.toNat (by rw [nvCodeBytes_length]; have := hwin.1; right; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
    simp [nvMem, hk]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → decide (RAMWindow p 1) = true
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := fun a n => decide (RAMWindow a n)
      execRun := SailWalk (fun a n => decide (RAMWindow a n)) }
  have hentry : spec.entry nvMem nvArgs := by
    change entry nvMem nvArgs
    unfold entry Fits Apart nvArgs
    decide
  refine ⟨e, nvMem, nvArgs, hentry,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl⟩, ?_⟩
  · refine
      { board := nvSail_board
        view := nvSail_view
        placed := ⟨⟨by change 0x80000000 ≤ nvBase.toNat; decide,
          by change nvBase.toNat + bytes0.size ≤ 0x100000000; rw [show bytes0.size = 16 from rfl]; decide⟩,
          by decide, ?_⟩
        imageRead := fun p hp => by
          unfold Within nvBase at hp
          rw [show (0x80000000#64 : BitVec 64).toNat = 0x80000000 from rfl,
            show bytes0.size = 16 from rfl] at hp
          exact decide_eq_true ⟨hp.1, by omega⟩
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := ?_
        spAligned := by change nvSp.toNat % 16 = 0; decide
        stackBound := rfl
        stackRAM := by change 0x80000000 + 0 ≤ nvSp.toNat ∧ nvSp.toNat ≤ 0x100000000; decide
        raEven := by change nvRa.toNat % 2 = 0; decide
        stackApart := fun p hp => by
          unfold Lantern.Proofs.RISCV64.Contract.stack at hp
          change nvSp.toNat - 0 ≤ p.toNat ∧ p.toNat < nvSp.toNat at hp
          omega
        dataApart := fun p hp hc => by
          change Within nvArgs.out 8 p at hp
          unfold Within nvArgs at hp
          dsimp only at hp
          unfold image Within at hc
          rw [show e.base.toNat = 0x80000000 from rfl, show e.textBytes = 16 from rfl] at hc
          omega
        stackPerm := fun p hp => by
          unfold Lantern.Proofs.RISCV64.Contract.stack at hp
          change nvSp.toNat - 0 ≤ p.toNat ∧ p.toNat < nvSp.toNat at hp
          omega
        readPerm := fun p hp => by
          change Within nvArgs.withdrawal_credentials 32 p at hp
          unfold Within nvArgs at hp
          dsimp only at hp
          apply decide_eq_true
          exact ⟨by omega, by omega⟩
        writePerm := fun p hp => by
          change Within nvArgs.out 8 p at hp
          unfold Within nvArgs at hp
          dsimp only at hp
          constructor <;> apply decide_eq_true <;> exact ⟨by omega, by omega⟩ }
    · intro i hi
      have hi16 : i < 16 := by rw [show bytes0.size = 16 from rfl] at hi; exact hi
      have haddr : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          show nvBase.toNat = 0x80000000 from rfl,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      have hcond : 0x80000000 ≤ (nvBase + BitVec.ofNat 64 i).toNat ∧
          (nvBase + BitVec.ofNat 64 i).toNat < 0x80000000 + 16 := by rw [haddr]; omega
      dsimp only [nvCpu, nvMem]
      rw [haddr, show 0x80000000 + i - 0x80000000 = i by omega]
      have hcond' : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 16 := by omega
      simp only [hcond', and_self, ↓reduceIte]
      rw [list_getElem!_eq nvCodeBytes i (by rw [nvCodeBytes_length]; exact hi16)]
      exact nvCodeBytes_eq i hi16
    · intro i hi
      simp only [argsList, List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [e, nvCpu, CPU.reg, argsList, nvArgs, addr]
    · intro x hx
      simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide

end Witness

end Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential

namespace Lantern.RISCV64.lantern_is_compounding_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsCompoundingWithdrawalCredential.Args :=
  Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsCompoundingWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.IsCompoundingWithdrawalCredential.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.IsCompoundingWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsCompoundingWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.nonVacuity

end Lantern.RISCV64.lantern_is_compounding_withdrawal_credential
