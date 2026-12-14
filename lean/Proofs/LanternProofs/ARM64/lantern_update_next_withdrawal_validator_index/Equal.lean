import LanternReference.UpdateNextWithdrawalValidatorIndex
import LanternModels.ARM64.lantern_update_next_withdrawal_validator_indexImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_next_withdrawal_validator_index` (`fork` object, 24/18 words, presets `mainnet`
and `minimal`, forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_update_next_withdrawal_validator_index

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_update_next_withdrawal_validator_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalValidatorIndex
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.spec
abbrev argsList := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 19

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def mergeIdx : Preset → Nat
  | .mainnet => 17
  | .minimal => 13

def retIdx : Preset → Nat
  | .mainnet => 22
  | .minimal => 16

-- Mainnet instructions (`words0` / `words1`, 24 words)
@[reducible] private def im0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
@[reducible] private def im1 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def im2 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def im12 (fk : Fork) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 16#5) (match fk with | .gloas => 0xc280#16 | _ => 0xc270#16) 0
@[reducible] private def im13 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16
@[reducible] private def im14 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def im15 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 5#5) 0x4000#16 0
@[reducible] private def im21 : Arm64.Instr :=
  .str .X64 (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal instructions (`words2` / `words3`, 18 words)
@[reducible] private def in0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1130#64)
@[reducible] private def in10 (fk : Fork) : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) (match fk with | .gloas => 0x2880#64 | _ => 0x2870#64))
@[reducible] private def in11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 5#5) 0x10#16 0
@[reducible] private def in15 (fk : Fork) : Arm64.Instr :=
  .str .X64 (.gpr 3#5) (.Offset (.gpr 0#5) (match fk with | .gloas => 0x2880#64 | _ => 0x2870#64))

-- Shared instructions
@[reducible] private def iLdrCnt : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 1#5) 0x10#64)
@[reducible] private def iCmpMax (p : Preset) : Arm64.Instr :=
  .addSubImm .W64 .SUBS .xzr (.gpr 2#5) (match p with | .mainnet => 0x10#12 | .minimal => 4#12) false
@[reducible] private def iBne : Arm64.Instr := .bCond .NE 0x1c#64
@[reducible] private def iSub1 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 1#12 false
@[reducible] private def iMov48 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0x30#16 0
@[reducible] private def iMadd : Arm64.Instr :=
  .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 2#5) (.gpr 3#5) (.gpr 1#5)
@[reducible] private def iLdrVal : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 3#5) 0x20#64)
@[reducible] private def iAdd1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 1#12 false
@[reducible] private def iBrMerge (p : Preset) : Arm64.Instr :=
  .b (match p with | .mainnet => 0x18#64 | .minimal => 0x10#64)
@[reducible] private def iAddSweep : Arm64.Instr :=
  .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
@[reducible] private def iUdiv : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 5#5) (.gpr 3#5) (.gpr 4#5)
@[reducible] private def iMsub : Arm64.Instr :=
  .dataProc3 .W64 .MSUB (.gpr 3#5) (.gpr 5#5) (.gpr 4#5) (.gpr 3#5)
@[reducible] private def iRet0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet1 : Arm64.Instr := .ret (.gpr 30#5)

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .gloas, _⟩ => words1
  | ⟨none, .mainnet, _, _⟩ => words0
  | ⟨none, .minimal, some .gloas, _⟩ => words3
  | ⟨none, .minimal, _, _⟩ => words2
  | _ => words0

def forkPresetWords : Preset → Fork → Array (BitVec 32)
  | .mainnet, .gloas => words1
  | .mainnet, _ => words0
  | .minimal, .gloas => words3
  | .minimal, _ => words2

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 4 * (variantWords v).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private theorem variantWords_eq_forkPreset {v : Variant} (hv : v ∈ variants)
    {p : Preset} {fk : Fork} (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantWords v = forkPresetWords p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; cases hfk; rfl

private theorem forkPresetWords_size (p : Preset) (fk : Fork) :
    (forkPresetWords p fk).size = retIdx p + 2 := by
  cases p <;> cases fk <;> decide

-- Mainnet decodes
private theorem dec_m0 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[0]'(by rw [forkPresetWords_size]; decide)) = some im0 := by cases fk <;> decide
private theorem dec_m1 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[1]'(by rw [forkPresetWords_size]; decide)) = some im1 := by cases fk <;> decide
private theorem dec_m2 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[2]'(by rw [forkPresetWords_size]; decide)) = some im2 := by cases fk <;> decide
private theorem dec_m3 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[3]'(by rw [forkPresetWords_size]; decide)) = some iLdrCnt := by cases fk <;> decide
private theorem dec_m4 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[4]'(by rw [forkPresetWords_size]; decide)) = some (iCmpMax .mainnet) := by cases fk <;> decide
private theorem dec_m5 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[5]'(by rw [forkPresetWords_size]; decide)) = some iBne := by cases fk <;> decide
private theorem dec_m6 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[6]'(by rw [forkPresetWords_size]; decide)) = some iSub1 := by cases fk <;> decide
private theorem dec_m7 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[7]'(by rw [forkPresetWords_size]; decide)) = some iMov48 := by cases fk <;> decide
private theorem dec_m8 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[8]'(by rw [forkPresetWords_size]; decide)) = some iMadd := by cases fk <;> decide
private theorem dec_m9 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[9]'(by rw [forkPresetWords_size]; decide)) = some iLdrVal := by cases fk <;> decide
private theorem dec_m10 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[10]'(by rw [forkPresetWords_size]; decide)) = some iAdd1 := by cases fk <;> decide
private theorem dec_m11 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[11]'(by rw [forkPresetWords_size]; decide)) = some (iBrMerge .mainnet) := by cases fk <;> decide
private theorem dec_m12 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[12]'(by rw [forkPresetWords_size]; decide)) = some (im12 fk) := by cases fk <;> decide
private theorem dec_m13 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[13]'(by rw [forkPresetWords_size]; decide)) = some im13 := by cases fk <;> decide
private theorem dec_m14 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[14]'(by rw [forkPresetWords_size]; decide)) = some im14 := by cases fk <;> decide
private theorem dec_m15 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[15]'(by rw [forkPresetWords_size]; decide)) = some im15 := by cases fk <;> decide
private theorem dec_m16 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[16]'(by rw [forkPresetWords_size]; decide)) = some iAddSweep := by cases fk <;> decide
private theorem dec_m17 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[17]'(by rw [forkPresetWords_size]; decide)) = some iUdiv := by cases fk <;> decide
private theorem dec_m18 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[18]'(by rw [forkPresetWords_size]; decide)) = some iMsub := by cases fk <;> decide
private theorem dec_m19 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[19]'(by rw [forkPresetWords_size]; decide)) = some (im12 fk) := by cases fk <;> decide
private theorem dec_m20 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[20]'(by rw [forkPresetWords_size]; decide)) = some im13 := by cases fk <;> decide
private theorem dec_m21 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[21]'(by rw [forkPresetWords_size]; decide)) = some im21 := by cases fk <;> decide

-- Minimal decodes
private theorem dec_n0 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[0]'(by rw [forkPresetWords_size]; decide)) = some in0 := by cases fk <;> decide
private theorem dec_n1 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[1]'(by rw [forkPresetWords_size]; decide)) = some iLdrCnt := by cases fk <;> decide
private theorem dec_n2 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[2]'(by rw [forkPresetWords_size]; decide)) = some (iCmpMax .minimal) := by cases fk <;> decide
private theorem dec_n3 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[3]'(by rw [forkPresetWords_size]; decide)) = some iBne := by cases fk <;> decide
private theorem dec_n4 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[4]'(by rw [forkPresetWords_size]; decide)) = some iSub1 := by cases fk <;> decide
private theorem dec_n5 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[5]'(by rw [forkPresetWords_size]; decide)) = some iMov48 := by cases fk <;> decide
private theorem dec_n6 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[6]'(by rw [forkPresetWords_size]; decide)) = some iMadd := by cases fk <;> decide
private theorem dec_n7 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[7]'(by rw [forkPresetWords_size]; decide)) = some iLdrVal := by cases fk <;> decide
private theorem dec_n8 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[8]'(by rw [forkPresetWords_size]; decide)) = some iAdd1 := by cases fk <;> decide
private theorem dec_n9 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[9]'(by rw [forkPresetWords_size]; decide)) = some (iBrMerge .minimal) := by cases fk <;> decide
private theorem dec_n10 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[10]'(by rw [forkPresetWords_size]; decide)) = some (in10 fk) := by cases fk <;> decide
private theorem dec_n11 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[11]'(by rw [forkPresetWords_size]; decide)) = some in11 := by cases fk <;> decide
private theorem dec_n12 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[12]'(by rw [forkPresetWords_size]; decide)) = some iAddSweep := by cases fk <;> decide
private theorem dec_n13 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[13]'(by rw [forkPresetWords_size]; decide)) = some iUdiv := by cases fk <;> decide
private theorem dec_n14 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[14]'(by rw [forkPresetWords_size]; decide)) = some iMsub := by cases fk <;> decide
private theorem dec_n15 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[15]'(by rw [forkPresetWords_size]; decide)) = some (in15 fk) := by cases fk <;> decide

-- Shared ret decodes
private theorem dec_ret0 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[retIdx p]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some iRet0 := by
  cases p <;> cases fk <;> decide

private theorem dec_ret1 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[retIdx p + 1]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some iRet1 := by
  cases p <;> cases fk <;> decide

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m a)]

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m1 (addr (a + off + j)) = m2 (addr (a + off + j))) →
      readLE m1 (a + off) n = readLE m2 (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        rwa [show a + (off + 1) + j = a + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show a + off + 1 = a + (off + 1) from by omega, hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem bv64_msub_udiv_eq_umod (x y : BitVec 64) (hy : y ≠ 0#64) :
    x - (x / y) * y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hy_lt : y.toNat < 2 ^ 64 := y.isLt
  have hy_pos : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h0 | hp
    · exfalso; apply hy; exact BitVec.eq_of_toNat_eq h0
    · exact hp
  have hdm : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by
    have := Nat.div_add_mod x.toNat y.toNat
    rw [Nat.mul_comm] at this
    exact this
  have hmul_le : x.toNat / y.toNat * y.toNat ≤ x.toNat := by omega
  have hmul_lt : x.toNat / y.toNat * y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le hx_lt
  have hprod : ((x / y) * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt hmul_lt]
  have hmod_lt : x.toNat % y.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hy_pos) (Nat.le_of_lt hy_lt)
  rw [BitVec.toNat_sub, hprod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
  omega

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem beq_false_of_ne {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {x y : α}
    (h : x ≠ y) : (x == y) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (beq_iff_eq.mp heq))

private theorem validators_count_offset_fits (p : Preset) (fk : Fork) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem next_idx_offset_fits (p : Preset) (fk : Fork) :
    nextWithdrawalValidatorIndexOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  unfold beaconStateMinBytes; omega

private theorem fits_validators_count (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + validatorsCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := validators_count_offset_fits a.preset a.fork; omega

private theorem fits_next_idx (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢; have := next_idx_offset_fits a.preset a.fork; omega

private theorem fits_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem fits_last_validator_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) :
    Fits (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) 8 := by
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem within_validators_count (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_validators_count a hfit
  have hadd : addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + validatorsCountOffset a.preset + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + validatorsCountOffset a.preset + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := validators_count_offset_fits a.preset a.fork; omega

private theorem within_next_idx (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) := by
  have hfit' := fits_next_idx a hfit
  have hadd : addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j =
      addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := next_idx_offset_fits a.preset a.fork; omega

private theorem within_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  have hfit' := fits_count a m hfit
  have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 16 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalsBytes; omega

private theorem within_last_validator_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
        BitVec.ofNat 64 j) := by
  have hfit' := fits_last_validator_index a m hfit hpos
  have hadd : addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
      BitVec.ofNat 64 j =
      addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8 + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8 + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem dwalk_last_eq (prog : Arm64.Program)
    (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (halive : (prog.evalInst i s).status = .Running)
    (hs' : s' = prog.evalInst i s) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'
  exact DWalk.last hrun hfetch hret halive

private theorem maxWithdrawals_pos (p : Preset) : 0 < maxWithdrawalsPerPayload p := by
  cases p <;> decide

private theorem maxSweep_lt_2p64 (p : Preset) : maxValidatorsPerWithdrawalsSweep p < 2 ^ 64 := by
  cases p <;> decide

private theorem addWithCarry64_sub_one (x : BitVec 64) (hx : 0 < x.toNat) :
    (AddWithCarry64 x (~~~1#64) true).1 = BitVec.ofNat 64 (x.toNat - 1) := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  change (1#65 + ((~~~1#64).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (BitVec.ofNat 64 (x.toNat - 1)).toNat
  have hxLt := x.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hc65 : ((~~~1#64).setWidth 65).toNat = 2 ^ 64 - 2 := by decide
  have h1_65 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hsum1 : ((~~~1#64).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 2 + x.toNat := by
    rw [BitVec.toNat_add, hc65, hx65, Nat.mod_eq_of_lt (by omega)]
  have hsum2 : (1#65 + ((~~~1#64).setWidth 65 + x.setWidth 65)).toNat = 1 + (2 ^ 64 - 2 + x.toNat) := by
    rw [BitVec.toNat_add, h1_65, hsum1, Nat.mod_eq_of_lt (by omega)]
  rw [hsum2]
  have hmod : (1 + (2 ^ 64 - 2 + x.toNat)) % 2 ^ 64 = x.toNat - 1 := by omega
  rw [hmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat - 1 < 2 ^ 64)]

private theorem codeLoaded_after_write64 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hProg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hText : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hLoaded : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded e.state.mem)
    (hApart : ∀ p, spec.writable m a p → ¬image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (val : BitVec 64) :
    (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded
      (e.state.mem.write64 (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) val) := by
  unfold Arm64.Program.CodeLoaded at hLoaded ⊢
  obtain ⟨hal, hfit, hcells⟩ := hLoaded
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have hFitSlot := fits_next_idx a hSFit
  have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
      ((Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).base + BitVec.ofNat 64 i) := by
    intro hw
    have hSlotW : spec.writable m a
        ((Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).base + BitVec.ofNat 64 i) := by
      show Within a.state (beaconStateMinBytes a.preset a.fork) _
      unfold Within at hw ⊢
      have := next_idx_offset_fits a.preset a.fork
      omega
    apply hApart _ hSlotW
    change Within e.base.toNat e.textBytes _
    have hlen : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).code.length =
        4 * (forkPresetWords a.preset a.fork).size := by
      rw [ofWords_code_length, Array.length_toList]
    have hb : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).base = e.base := rfl
    rw [hb] at hfit ⊢
    have hlt : e.base.toNat + i < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
    refine ⟨by rw [hnat]; omega, ?_⟩
    rw [hnat, hText, ← hlen]; exact Nat.add_lt_add_left hi _
  exact ⟨by rw [read8_write64_outside _ _ hFitSlot val _ hnotW]; exact (hcells i hi).1,
    by rw [perm_write64]; exact (hcells i hi).2.1,
    isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2⟩

private theorem step_iUdiv (prog : Arm64.Program) (s : Arm64.State)
    (hx4 : s.readReg64 (.gpr 4#5) ≠ 0#64) :
    let s' := prog.evalInst iUdiv s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 3#5) / s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr 4#5) == 0#64) = false := beq_false_of_ne hx4
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_iMsub (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iMsub s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) =
      s.readReg64 (.gpr 3#5) - s.readReg64 (.gpr 5#5) * s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem evalAddSub_W64_SUBS (x y : BitVec 64) :
    evalAddSub .W64 .SUBS x y =
      ((AddWithCarry64 x (~~~y) true).1, some (AddWithCarry64 x (~~~y) true).2) := rfl

private theorem addr_add_next_idx (a : Args) (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    addr a.state + BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) =
      addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
  have hfit := fits_next_idx a hSFit; unfold Fits at hfit
  exact addr_add_nat a.state _ (by omega)

private theorem maxWithdrawals_lt_2p64 (p : Preset) : maxWithdrawalsPerPayload p < 2 ^ 64 := by
  cases p <;> decide

private theorem evalAddSub_W64_SUB (x y : BitVec 64) :
    evalAddSub .W64 .SUB x y = ((AddWithCarry64 x (~~~y) true).1, none) := rfl

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y = ((AddWithCarry64 x y false).1, none) := rfl

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  simp only [ite_true]
  have htrunc : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hy := y.isLt
    change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x - y).toNat
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, h1, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_sub]
    have hx65 : x.toNat % 2 ^ 65 = x.toNat := Nat.mod_eq_of_lt (by omega)
    have hny65 : (2 ^ 64 - 1 - y.toNat) % 2 ^ 65 = 2 ^ 64 - 1 - y.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hx65, hny65]
    omega
  rw [htrunc]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0#64 := fun h => hxy (by
      have h' := congrArg (· + y) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
      exact h')
    simp [hxy, hne]

private theorem ret_tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hProg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hText : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hMkEv : e.mkEvent = mkEv)
    (hLoaded : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded e.state.mem)
    (hApart : ∀ p, spec.writable m a p → ¬image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (sR : Arm64.State) (newIdxVal : BitVec 64)
    (hRRun : sR.status = .Running)
    (hRPc : sR.pc = e.base + BitVec.ofNat 64 (4 * retIdx a.preset))
    (hRSp : sR.sp = e.state.sp)
    (hRMem : sR.mem = e.state.mem.write64
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) newIdxVal)
    (hRX30 : sR.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hROth : ∀ k, 18 ≤ k → k ≤ 29 → sR.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ rEvs f,
      DWalk e.prog e.mkEvent 0 sR f rEvs ∧
      rEvs.length = 2 ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      f.mem = e.state.mem.write64
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) newIdxVal ∧
      Returned e f ∧
      (∀ ev ∈ rEvs, ev.low = e.state.sp) ∧
      dataBytes e false rEvs = [] ∧
      dataBytes e true rEvs = [] ∧
      calls e rEvs = [] := by
  have hLoadedR : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded sR.mem := by
    rw [hRMem]
    exact codeLoaded_after_write64 e m a hProg hText hLoaded hApart hSFit newIdxVal
  have hfR0 : e.prog.fetchMem sR.mem sR.pc = some iRet0 := by
    rw [hRPc, hProg,
      fetch_word_at e.base (forkPresetWords a.preset a.fork) sR.mem hLoadedR
        ⟨retIdx a.preset, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
    exact dec_ret0 a.preset a.fork
  obtain ⟨sR1, hsR1⟩ : ∃ sR1, sR1 = e.prog.evalInst iRet0 sR := ⟨_, rfl⟩
  have sR1_eq : sR1 = { sR with
      regs := sR.regs.write 0#5 0#64
      pc := e.base + BitVec.ofNat 64 (4 * (retIdx a.preset + 1)) } := by
    rw [hsR1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, hRPc]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have hsR1_run : sR1.status = .Running := by rw [sR1_eq]; exact hRRun
  have hsR1_mem : sR1.mem = sR.mem := by rw [sR1_eq]
  have hsR1_sp : sR1.sp = e.state.sp := by rw [sR1_eq]; exact hRSp
  have hfR1 : e.prog.fetchMem sR1.mem sR1.pc = some iRet1 := by
    rw [hsR1_mem, show sR1.pc = e.base + BitVec.ofNat 64 (4 * (retIdx a.preset + 1)) by rw [sR1_eq],
      hProg, fetch_word_at e.base (forkPresetWords a.preset a.fork) sR.mem hLoadedR
        ⟨retIdx a.preset + 1, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
    exact dec_ret1 a.preset a.fork
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet1 sR1 := ⟨_, rfl⟩
  have sR1_x30 : sR1.readReg64 (.gpr 30#5) = ret e := by
    rw [sR1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 0#5)]
    exact hRX30
  have hf_eq : f = { sR1 with pc := ret e } := by
    rw [hf]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [sR1_x30, Arm64.State.setPC]
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hsR1_run
  let evR0 := e.mkEvent iRet0 sR
  let evR1 := e.mkEvent iRet1 sR1
  have hevR0 : evR0 = ⟨sR.pc, e.state.sp, [], none⟩ := by
    simp [evR0, hMkEv, mkEv, dataAccesses, callTarget, hRSp]
  have hevR1 : evR1 = ⟨sR1.pc, e.state.sp, [], none⟩ := by
    simp [evR1, hMkEv, mkEv, dataAccesses, callTarget, hsR1_sp]
  have hWalkR : DWalk e.prog e.mkEvent 0 sR f [evR0, evR1] := by
    refine dwalk_flat_step hRRun hfR0 (by decide) (by decide) ?_
    rw [← hsR1]
    exact dwalk_last_eq e.prog e.mkEvent hsR1_run hfR1 rfl (by rw [← hf]; exact hf_run) hf
  refine ⟨[evR0, evR1], f, hWalkR, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_eq, sR1_eq]; dsimp only [argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 0#5 _
  · rw [hf_eq, hsR1_mem, hRMem]
  · refine ⟨by rw [hf_eq], by rw [hf_eq, hsR1_sp], ?_, ?_⟩
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (0#5 : BitVec 5).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [hf_eq, sR1_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk0]
      have hm := hROth k (by omega) hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    · rw [hf_eq, sR1_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (18#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 0#5)]
      exact hROth 18 (by omega) (by omega)
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hevR0]
    · rw [hevR1]
  · simp [dataBytes, hevR0, hevR1]
  · simp [dataBytes, hevR0, hevR1]
  · simp [calls, hevR0, hevR1]

private theorem merge_and_ret_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hProg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hText : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hMkEv : e.mkEvent = mkEv)
    (hLoaded : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded e.state.mem)
    (hApart : ∀ p, spec.writable m a p → ¬image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hCanW_slot : e.state.mem.canWrite (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8 = true)
    (sM : Arm64.State) (nextVal : Nat) (hNextLt : nextVal < 2 ^ 64)
    (hCntPos : 0 < validatorsCount m a)
    (hMRun : sM.status = .Running)
    (hMPc : sM.pc = e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset))
    (hMMem : sM.mem = e.state.mem)
    (hMSp : sM.sp = e.state.sp)
    (hMX0 : sM.readReg64 (.gpr 0#5) = addr a.state)
    (hMX3 : sM.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nextVal)
    (hMX4 : sM.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a))
    (hMX30 : sM.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hMOther : ∀ k, 18 ≤ k → k ≤ 29 → sM.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sM f evs ∧
      (match a.preset with | .mainnet => evs.length = 7 | .minimal => evs.length = 5) ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      f.mem = e.state.mem.write64
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (nextVal % validatorsCount m a)) ∧
      Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e evs = [] := by
  let newIdxNat := nextVal % validatorsCount m a
  let newIdxVal := BitVec.ofNat 64 newIdxNat
  have hX4Nz : sM.readReg64 (.gpr 4#5) ≠ 0#64 := by
    rw [hMX4]
    intro h0
    have ht := congrArg BitVec.toNat h0
    have hlt := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m
      (a.state + validatorsCountOffset a.preset)
    have hlt' : validatorsCount m a < 2 ^ 64 := hlt
    simp only [BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt hlt'] at ht
    omega
  -- udiv x5, x3, x4
  have hfUdiv : e.prog.fetchMem sM.mem sM.pc = some iUdiv := by
    rw [hMMem, hMPc, hProg,
      fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
        ⟨mergeIdx a.preset, by rw [forkPresetWords_size]; unfold mergeIdx retIdx; cases a.preset <;> decide⟩]
    cases hPre : a.preset <;> (unfold mergeIdx; simp)
    · exact dec_m17 a.fork
    · exact dec_n13 a.fork
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iUdiv sM := ⟨_, rfl⟩
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_x5_raw, hs1_reg⟩ :=
    step_iUdiv e.prog sM hX4Nz
  rw [← hs1] at hs1_pc_raw hs1_mem_raw hs1_run_raw hs1_sp_raw hs1_x5_raw hs1_reg
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hMRun
  have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hMMem
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hMSp
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (mergeIdx a.preset + 1)) := by
    cases hPre : a.preset <;>
      (rw [hs1_pc_raw, hMPc, hPre, BitVec.add_assoc]; rfl)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := (hs1_reg 0#5 (by decide)).trans hMX0
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nextVal := (hs1_reg 3#5 (by decide)).trans hMX3
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) :=
    (hs1_reg 4#5 (by decide)).trans hMX4
  have hs1_x30 : s1.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs1_reg 30#5 (by decide)).trans hMX30
  have hs1_oth : ∀ k, 18 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs1_reg (BitVec.ofNat 5 k) hk5).trans (hMOther k hk1 hk2)
  -- msub x3, x5, x4, x3
  have hfMsub : e.prog.fetchMem s1.mem s1.pc = some iMsub := by
    rw [hs1_mem, hs1_pc, hProg,
      fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
        ⟨mergeIdx a.preset + 1, by rw [forkPresetWords_size]; unfold mergeIdx retIdx; cases a.preset <;> decide⟩]
    cases hPre : a.preset <;> (unfold mergeIdx; simp)
    · exact dec_m18 a.fork
    · exact dec_n14 a.fork
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iMsub s1 := ⟨_, rfl⟩
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, hs2_x3_raw, hs2_reg⟩ :=
    step_iMsub e.prog s1
  rw [← hs2] at hs2_pc_raw hs2_mem_raw hs2_run_raw hs2_sp_raw hs2_x3_raw hs2_reg
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (mergeIdx a.preset + 2)) := by
    cases hPre : a.preset <;>
      (rw [hs2_pc_raw, hs1_pc, hPre, BitVec.add_assoc]; rfl)
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := (hs2_reg 0#5 (by decide)).trans hs1_x0
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = newIdxVal := by
    rw [hs2_x3_raw, hs1_x5_raw, hs1_x3, hs1_x4, hMX3, hMX4]
    have hy : BitVec.ofNat 64 (validatorsCount m a) ≠ 0#64 := by rw [← hMX4]; exact hX4Nz
    rw [bv64_msub_udiv_eq_umod _ _ hy]
    have hlt1 : nextVal < 2 ^ 64 := hNextLt
    have hlt2 : validatorsCount m a < 2 ^ 64 :=
      Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
    simp [newIdxVal, newIdxNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs2_reg 30#5 (by decide)).trans hs1_x30
  have hs2_oth : ∀ k, 18 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs2_reg (BitVec.ofNat 5 k) hk3).trans (hs1_oth k hk1 hk2)
  let evM0 := e.mkEvent iUdiv sM
  let evM1 := e.mkEvent iMsub s1
  have hevM0 : evM0 = ⟨sM.pc, e.state.sp, [], none⟩ := by
    simp [evM0, hMkEv, mkEv, dataAccesses, callTarget, hMSp]
  have hevM1 : evM1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [evM1, hMkEv, mkEv, dataAccesses, callTarget, hs1_sp]
  cases hPre : a.preset
  · -- Mainnet: im12 (movz x16), im13 (movk x16), im21 (str x3, [x0, x16]), ret0, ret1
    have hProgM : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList :=
      hPre ▸ hProg
    have hLoadedM : (Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList).CodeLoaded e.state.mem :=
      hPre ▸ hLoaded
    have hf19 : e.prog.fetchMem s2.mem s2.pc = some (im12 a.fork) := by
      rw [hs2_mem, show s2.pc = e.base + BitVec.ofNat 64 (4 * 19) by rw [hs2_pc, hPre]; rfl, hProgM,
        fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
          ⟨19, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m19 a.fork
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst (im12 a.fork) s2 := ⟨_, rfl⟩
    have s3_eq : s3 = { s2 with
        regs := s2.regs.write 16#5 (match a.fork with | .gloas => 0xc280#64 | _ => 0xc270#64)
        pc := e.base + BitVec.ofNat 64 (4 * 20) } := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      cases a.fork <;> (
        simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
          Arm64.State.advancePC]; rw [hs2_pc, hPre, BitVec.add_assoc]; rfl)
    have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
    have hs3_mem : s3.mem = e.state.mem := by rw [s3_eq, hs2_mem]
    have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
    have hs3_x16 : s3.readReg64 (.gpr 16#5) = (match a.fork with | .gloas => 0xc280#64 | _ => 0xc270#64) := by
      rw [s3_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    have hf20 : e.prog.fetchMem s3.mem s3.pc = some im13 := by
      rw [hs3_mem, show s3.pc = e.base + BitVec.ofNat 64 (4 * 20) by rw [s3_eq], hProgM,
        fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
          ⟨20, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m20 a.fork
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst im13 s3 := ⟨_, rfl⟩
    have s4_eq : s4 = { s3 with
        regs := s3.regs.write 16#5 (BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset .mainnet a.fork))
        pc := e.base + BitVec.ofNat 64 (4 * 21) } := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execMoveWide, Arm64.State.readReg, hs3_x16,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [s3_eq, BitVec.add_assoc]
      cases a.fork <;> (simp only [nextWithdrawalValidatorIndexOffset]; rfl)
    have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
    have hs4_mem : s4.mem = e.state.mem := by rw [s4_eq, hs3_mem]
    have hs4_sp : s4.sp = e.state.sp := by rw [s4_eq, hs3_sp]
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]
      exact hs2_x0
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = newIdxVal := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5)]
      exact hs2_x3
    have hs4_x16 : s4.readReg64 (.gpr 16#5) =
        BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset .mainnet a.fork) := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    have hs4_x30 : s4.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [s4_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5)]
      exact hs2_x30
    have hs4_oth : ∀ k, 18 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s4_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk16, s3_eq, regFile_read_write_ne _ _ hk16]
      have hm := hs2_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    have hf21 : e.prog.fetchMem s4.mem s4.pc = some im21 := by
      rw [hs4_mem, show s4.pc = e.base + BitVec.ofNat 64 (4 * 21) by rw [s4_eq], hProgM,
        fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
          ⟨21, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m21 a.fork
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst im21 s4 := ⟨_, rfl⟩
    have hEa21 : evalAddrMode s4 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), none) := by
      have hfitS := fits_next_idx a hSFit; unfold Fits at hfitS
      have hadd21 : addr a.state + BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset .mainnet a.fork) =
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
        rw [hPre] at hfitS ⊢
        exact addr_add_nat a.state _ (by omega)
      dsimp only [evalAddrMode, extendVal]
      rw [hs4_x0, hs4_x16, BitVec.shiftLeft_zero, hadd21]
    have s5_eq : s5 = { s4 with
        mem := e.state.mem.write64 (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) newIdxVal
        pc := e.base + BitVec.ofNat 64 (4 * retIdx a.preset) } := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa21, MemWidth.bytes, hs4_mem, hCanW_slot, Bool.not_true, Bool.false_eq_true, ite_false,
        hs4_x3, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
      rw [s4_eq, BitVec.add_assoc, hPre, retIdx]; rfl
    have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
    have hs5_sp : s5.sp = e.state.sp := by rw [s5_eq, hs4_sp]
    have hs5_mem : s5.mem = e.state.mem.write64
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) newIdxVal := by
      rw [s5_eq]
    have hs5_x30 : s5.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [s5_eq]; exact hs4_x30
    have hs5_oth : ∀ k, 18 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; rw [s5_eq]; exact hs4_oth k hk1 hk2
    obtain ⟨rEvs, f, hWalkR, hRLen, hRX0, hRMem, hRRet, hRSp, hRRd, hRWr, hRCalls⟩ :=
      ret_tail_exec e m a hProg hText hMkEv hLoaded hApart hSFit s5 newIdxVal hs5_run (by rw [s5_eq]) hs5_sp hs5_mem hs5_x30 hs5_oth
    let evM2 := e.mkEvent (im12 a.fork) s2
    let evM3 := e.mkEvent im13 s3
    let evM4 := e.mkEvent im21 s4
    have hevM2 : evM2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      simp [evM2, hMkEv, mkEv, dataAccesses, callTarget, hs2_sp]
    have hevM3 : evM3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      simp [evM3, hMkEv, mkEv, dataAccesses, callTarget, hs3_sp]
    have hevM4 : evM4 = ⟨s4.pc, e.state.sp,
        [⟨true, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [evM4, hMkEv, mkEv, dataAccesses, hEa21, callTarget, hs4_sp]
    let evs := [evM0, evM1, evM2, evM3, evM4] ++ rEvs
    have hWalk : DWalk e.prog e.mkEvent 0 sM f evs := by
      refine dwalk_flat_step hMRun hfUdiv (by decide) (by decide) ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hfMsub (by decide) (by decide) ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf19 (by cases a.fork <;> decide) (by cases a.fork <;> decide) ?_; rw [← hs3]
      refine dwalk_flat_step hs3_run hf20 (by decide) (by decide) ?_; rw [← hs4]
      refine dwalk_flat_step hs4_run hf21 (by decide) (by decide) ?_; rw [← hs5]
      exact hWalkR
    refine ⟨evs, f, hWalk, ?_, hRX0, hPre ▸ hRMem, hRRet, ?_, ?_, ?_, ?_⟩
    · simp [evs, hRLen]
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hevM0]
      · rw [hevM1]
      · rw [hevM2]
      · rw [hevM3]
      · rw [hevM4]
      · exact hRSp ev hev
    · change dataBytes e false evs = []
      rw [dataBytes_append, hRRd, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, hevM3, hevM4]
    · change dataBytes e true evs = _
      rw [dataBytes_append, hRWr, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, hevM3, hevM4, DataAccess.addresses, hPre]
      unfold pubFilter; rfl
    · change calls e evs = []
      rw [calls_append, hRCalls, List.append_nil]
      simp [calls, hevM0, hevM1, hevM2, hevM3, hevM4]
  · -- Minimal: in15 (str x3, [x0, #0x2870/0x2880]), ret0, ret1
    have hProgN : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList :=
      hPre ▸ hProg
    have hLoadedN : (Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList).CodeLoaded e.state.mem :=
      hPre ▸ hLoaded
    have hf15 : e.prog.fetchMem s2.mem s2.pc = some (in15 a.fork) := by
      rw [hs2_mem, show s2.pc = e.base + BitVec.ofNat 64 (4 * 15) by rw [hs2_pc, hPre]; rfl, hProgN,
        fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem hLoadedN
          ⟨15, by rw [forkPresetWords_size]; decide⟩]
      exact dec_n15 a.fork
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst (in15 a.fork) s2 := ⟨_, rfl⟩
    have hEa15 : evalAddrMode s2 (.Offset (.gpr 0#5) (match a.fork with | .gloas => 0x2880#64 | _ => 0x2870#64)) =
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), none) := by
      have hfitS := fits_next_idx a hSFit; rw [hPre] at hfitS; unfold Fits at hfitS
      have hadd15 : addr a.state + (match a.fork with | .gloas => 0x2880#64 | _ => 0x2870#64) =
          addr (a.state + nextWithdrawalValidatorIndexOffset .minimal a.fork) := by
        have hax := addr_add_next_idx a hSFit
        rw [hPre] at hax
        cases hFk : a.fork <;>
          (rw [hFk] at hax; simpa [nextWithdrawalValidatorIndexOffset] using hax)
      dsimp only [evalAddrMode]
      rw [hs2_x0, hadd15, hPre]
    have s3_eq : s3 = { s2 with
        mem := e.state.mem.write64 (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) newIdxVal
        pc := e.base + BitVec.ofNat 64 (4 * retIdx a.preset) } := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa15, MemWidth.bytes, hs2_mem, hCanW_slot, Bool.not_true, Bool.false_eq_true, ite_false,
        hs2_x3, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
      rw [hs2_pc, BitVec.add_assoc, hPre, retIdx, mergeIdx]; rfl
    have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
    have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
    have hs3_mem : s3.mem = e.state.mem.write64
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) newIdxVal := by
      rw [s3_eq]
    have hs3_x30 : s3.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [s3_eq]; exact hs2_x30
    have hs3_oth : ∀ k, 18 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; rw [s3_eq]; exact hs2_oth k hk1 hk2
    obtain ⟨rEvs, f, hWalkR, hRLen, hRX0, hRMem, hRRet, hRSp, hRRd, hRWr, hRCalls⟩ :=
      ret_tail_exec e m a hProg hText hMkEv hLoaded hApart hSFit s3 newIdxVal hs3_run (by rw [s3_eq]) hs3_sp hs3_mem hs3_x30 hs3_oth
    let evM2 := e.mkEvent (in15 a.fork) s2
    have hevM2 : evM2 = ⟨s2.pc, e.state.sp,
        [⟨true, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [evM2, hMkEv, mkEv, dataAccesses, hEa15, callTarget, hs2_sp]
    let evs := [evM0, evM1, evM2] ++ rEvs
    have hWalk : DWalk e.prog e.mkEvent 0 sM f evs := by
      refine dwalk_flat_step hMRun hfUdiv (by decide) (by decide) ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hfMsub (by decide) (by decide) ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf15 (by cases a.fork <;> decide) (by cases a.fork <;> decide) ?_; rw [← hs3]
      exact hWalkR
    refine ⟨evs, f, hWalk, ?_, hRX0, hPre ▸ hRMem, hRRet, ?_, ?_, ?_, ?_⟩
    · simp [evs, hRLen]
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl) | hev
      · rw [hevM0]
      · rw [hevM1]
      · rw [hevM2]
      · exact hRSp ev hev
    · change dataBytes e false evs = []
      rw [dataBytes_append, hRRd, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2]
    · change dataBytes e true evs = _
      rw [dataBytes_append, hRWr, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, DataAccess.addresses, hPre]; unfold pubFilter; rfl
    · change calls e evs = []
      rw [calls_append, hRCalls, List.append_nil]
      simp [calls, hevM0, hevM1, hevM2]

private theorem shared_tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hProg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hText : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hMkEv : e.mkEvent = mkEv)
    (hLoaded : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded e.state.mem)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hWFit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hCntPos : 0 < validatorsCount m a)
    (_hWmax : listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset)
    (hNoOvFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset → lastValidatorIndex m a + 1 < 2 ^ 64)
    (hNoOvSweep : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset →
      nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64)
    (sB : Arm64.State) (idx0 : Nat)
    (hIdx : idx0 = match a.preset with | .mainnet => 3 | .minimal => 1)
    (hBRun : sB.status = .Running)
    (hBPc : sB.pc = e.base + BitVec.ofNat 64 (4 * idx0))
    (hBMem : sB.mem = e.state.mem)
    (hBSp : sB.sp = e.state.sp)
    (hBX0 : sB.readReg64 (.gpr 0#5) = addr a.state)
    (hBX1 : sB.readReg64 (.gpr 1#5) = addr a.withdrawals)
    (hBX4 : sB.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a))
    (hBX30 : sB.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hBOth : ∀ k, 18 ≤ k → k ≤ 29 → sB.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sB f evs ∧
      (evs.length =
        if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          (match a.preset with | .mainnet => 16 | .minimal => 14)
        else
          (match a.preset with | .mainnet => 15 | .minimal => 11)) ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      (∀ newVal,
        newVal = (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
                  then lastValidatorIndex m a + 1
                  else nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
        f.mem = e.state.mem.write64
          (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
          (BitVec.ofNat 64 (newVal % validatorsCount m a))) ∧
      Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      dataBytes e false evs =
        ((if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
            ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
            ((List.range 8).map fun j =>
              addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
                BitVec.ofNat 64 j)
          else
            ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
            ((List.range 8).map fun j =>
              addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
                BitVec.ofNat 64 j))).filter (pubFilter e) ∧
      dataBytes e true evs =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e evs = [] := by
  have hCanW_slot : e.state.mem.canWrite (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem _ fun j hj => (hadm.writePerm _ (within_next_idx a hSFit j hj)).2
  have hApart : ∀ p, spec.writable m a p → ¬image e p := hadm.dataApart
  -- Step idx0: ldr x2, [x1, #0x10]
  have hfLdrCnt : e.prog.fetchMem sB.mem sB.pc = some iLdrCnt := by
    rw [hBMem, hBPc, hIdx, hProg]
    cases hPre : a.preset
    · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
          ⟨3, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m3 a.fork
    · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
          ⟨1, by rw [forkPresetWords_size]; decide⟩]
      exact dec_n1 a.fork
  obtain ⟨sC, hsC⟩ : ∃ sC, sC = e.prog.evalInst iLdrCnt sB := ⟨_, rfl⟩
  have hEaCnt : evalAddrMode sB (.Offset (.gpr 1#5) 0x10#64) = (addr (a.withdrawals + 16), none) := by
    have hadd : addr a.withdrawals + 0x10#64 = addr (a.withdrawals + 16) :=
      addr_add_nat a.withdrawals 16 (by have := fits_count a m hWFit; unfold Fits at this; omega)
    simp only [evalAddrMode, hBX1, hadd]
  have hCanR_cnt : sB.mem.canRead (addr (a.withdrawals + 16)) 8 = true := by
    rw [hBMem]
    exact canRead8_of_canRead1 e.state.mem _ fun j hj =>
      hadm.readPerm _ (Or.inr (within_count a m hWFit j hj))
  let cntNat := listCount m a.withdrawals
  let cntVal := BitVec.ofNat 64 cntNat
  have hcnt_read : sB.mem.read64 (addr (a.withdrawals + 16)) = cntVal := by
    rw [hBMem]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have sC_eq : sC = { sB with
      regs := sB.regs.write 2#5 cntVal
      pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 1)) } := by
    rw [hsC]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEaCnt, MemWidth.bytes, hCanR_cnt, Bool.not_true, Bool.false_eq_true, ite_false,
      show (2#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hcnt_read,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
    have hpc_step : sB.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 1)) := by
      rw [hBPc, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [hpc_step]
  have hsC_run : sC.status = .Running := by rw [sC_eq]; exact hBRun
  have hsC_mem : sC.mem = e.state.mem := by rw [sC_eq, hBMem]
  have hsC_sp : sC.sp = e.state.sp := by rw [sC_eq, hBSp]
  have hsC_x0 : sC.readReg64 (.gpr 0#5) = addr a.state := by
    rw [sC_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hBX0
  have hsC_x1 : sC.readReg64 (.gpr 1#5) = addr a.withdrawals := by
    rw [sC_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hBX1
  have hsC_x2 : sC.readReg64 (.gpr 2#5) = cntVal := by
    rw [sC_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 2#5 _
  have hsC_x4 : sC.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [sC_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 2#5)]; exact hBX4
  have hsC_x30 : sC.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
    rw [sC_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 2#5)]; exact hBX30
  have hsC_oth : ∀ k, 18 ≤ k → k ≤ 29 → sC.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (2#5 : BitVec 5).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [sC_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
    rw [regFile_read_write_ne _ _ hk2']
    have hm := hBOth k hk1 hk2
    dsimp only [argReg, Arm64.State.readReg64] at hm
    simp only [beq_iff_eq, hk31, ite_false] at hm
    exact hm
  -- Step idx0 + 1: cmp x2, #MAX_WITHDRAWALS_PER_PAYLOAD
  have hfCmp : e.prog.fetchMem sC.mem sC.pc = some (iCmpMax a.preset) := by
    rw [hsC_mem, show sC.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 1)) by rw [sC_eq], hIdx, hProg]
    cases hPre : a.preset
    · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
          ⟨4, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m4 a.fork
    · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
          ⟨2, by rw [forkPresetWords_size]; decide⟩]
      exact dec_n2 a.fork
  obtain ⟨sD, hsD⟩ : ∃ sD, sD = e.prog.evalInst (iCmpMax a.preset) sC := ⟨_, rfl⟩
  let maxImm64 : BitVec 64 := BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset)
  have hCmpImm : BitVec.zeroExtend 64 (match a.preset with | .mainnet => (0x10#12 : BitVec 12) | .minimal => 4#12) = maxImm64 := by
    dsimp only [maxImm64]
    cases a.preset <;> decide
  have sD_eq : sD = { sC with
      pstate := (AddWithCarry64 cntVal (~~~maxImm64) true).2
      pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 2)) } := by
    rw [hsD]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [execAddSubImm, Arm64.State.readReg, hsC_x2, Bool.false_eq_true, ↓reduceIte,
      evalAddSub_W64_SUBS, hCmpImm, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC]
    have hpc_step : sC.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 2)) := by
      rw [sC_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [hpc_step]
  have hsD_run : sD.status = .Running := by rw [sD_eq]; exact hsC_run
  have hsD_mem : sD.mem = e.state.mem := by rw [sD_eq, hsC_mem]
  have hsD_sp : sD.sp = e.state.sp := by rw [sD_eq, hsC_sp]
  have hsD_z : sD.pstate.z = decide (cntNat = maxWithdrawalsPerPayload a.preset) := by
    rw [sD_eq, addWithCarry64_sub_z]
    have hlt1 : cntNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
    have hlt2 : maxWithdrawalsPerPayload a.preset < 2 ^ 64 := maxWithdrawals_lt_2p64 a.preset
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simpa [cntVal, maxImm64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using ht
    · intro h; simp [cntVal, maxImm64, h]
  have hsD_x0 : sD.readReg64 (.gpr 0#5) = addr a.state := by rw [sD_eq]; exact hsC_x0
  have hsD_x1 : sD.readReg64 (.gpr 1#5) = addr a.withdrawals := by rw [sD_eq]; exact hsC_x1
  have hsD_x2 : sD.readReg64 (.gpr 2#5) = cntVal := by rw [sD_eq]; exact hsC_x2
  have hsD_x4 : sD.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [sD_eq]; exact hsC_x4
  have hsD_x30 : sD.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by rw [sD_eq]; exact hsC_x30
  have hsD_oth : ∀ k, 18 ≤ k → k ≤ 29 → sD.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2; rw [sD_eq]; exact hsC_oth k hk1 hk2
  -- Step idx0 + 2: b.ne +0x1c (to idx0 + 9 if not full, else idx0 + 3)
  have hfBne : e.prog.fetchMem sD.mem sD.pc = some iBne := by
    rw [hsD_mem, show sD.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 2)) by rw [sD_eq], hIdx, hProg]
    cases hPre : a.preset
    · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
          ⟨5, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m5 a.fork
    · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
          ⟨3, by rw [forkPresetWords_size]; decide⟩]
      exact dec_n3 a.fork
  obtain ⟨sE, hsE⟩ : ∃ sE, sE = e.prog.evalInst iBne sD := ⟨_, rfl⟩
  let evB := e.mkEvent iLdrCnt sB
  let evC := e.mkEvent (iCmpMax a.preset) sC
  let evD := e.mkEvent iBne sD
  have hevB : evB = ⟨sB.pc, e.state.sp, [⟨false, addr (a.withdrawals + 16), 8⟩], none⟩ := by
    simp [evB, hMkEv, mkEv, dataAccesses, hEaCnt, callTarget, hBSp]
  have hevC : evC = ⟨sC.pc, e.state.sp, [], none⟩ := by
    simp [evC, hMkEv, mkEv, dataAccesses, callTarget, hsC_sp]
  have hevD : evD = ⟨sD.pc, e.state.sp, [], none⟩ := by
    simp [evD, hMkEv, mkEv, dataAccesses, callTarget, hsD_sp]
  by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
  · -- Branch 1: full payload -> b.ne NOT taken -> idx0 + 3: sub1, mov48, madd, ldr, add1, b merge
    have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
    have hNoOvPos : lastValidatorIndex m a + 1 < 2 ^ 64 := hNoOvFull hFull
    have hZ_true : sD.pstate.z = true := by rw [hsD_z]; exact decide_eq_true hFull
    have sE_eq : sE = { sD with pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 3)) } := by
      rw [hsE]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [ConditionHolds, hZ_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Arm64.State.advancePC]
      have hpc_step : sD.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 3)) := by
        rw [sD_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]
    have hsE_run : sE.status = .Running := by rw [sE_eq]; exact hsD_run
    have hsE_mem : sE.mem = e.state.mem := by rw [sE_eq, hsD_mem]
    have hsE_sp : sE.sp = e.state.sp := by rw [sE_eq, hsD_sp]
    have hsE_x0 : sE.readReg64 (.gpr 0#5) = addr a.state := by rw [sE_eq]; exact hsD_x0
    have hsE_x1 : sE.readReg64 (.gpr 1#5) = addr a.withdrawals := by rw [sE_eq]; exact hsD_x1
    have hsE_x2 : sE.readReg64 (.gpr 2#5) = cntVal := by rw [sE_eq]; exact hsD_x2
    have hsE_x4 : sE.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [sE_eq]; exact hsD_x4
    have hsE_x30 : sE.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by rw [sE_eq]; exact hsD_x30
    have hsE_oth : ∀ k, 18 ≤ k → k ≤ 29 → sE.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; rw [sE_eq]; exact hsD_oth k hk1 hk2
    -- Step idx0 + 3: sub x2, x2, #1
    have hfSub1 : e.prog.fetchMem sE.mem sE.pc = some iSub1 := by
      rw [hsE_mem, show sE.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 3)) by rw [sE_eq], hIdx, hProg]
      cases hPre : a.preset
      · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨6, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m6 a.fork
      · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨4, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n4 a.fork
    obtain ⟨sF, hsF⟩ : ∃ sF, sF = e.prog.evalInst iSub1 sE := ⟨_, rfl⟩
    have hsub1_val : (AddWithCarry64 cntVal (~~~((1#12 : BitVec 12).zeroExtend 64)) true).1 =
        BitVec.ofNat 64 (cntNat - 1) := by
      rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl]
      have hpos_bv : 0 < cntVal.toNat := by
        have hlt : cntNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
        simp only [cntVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hPos
      rw [addWithCarry64_sub_one cntVal hpos_bv]
      have hlt : cntNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
      simp only [cntVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have sF_eq : sF = { sE with
        regs := sE.regs.write 2#5 (BitVec.ofNat 64 (cntNat - 1))
        pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 4)) } := by
      rw [hsF]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execAddSubImm, Arm64.State.readReg, hsE_x2, Bool.false_eq_true, ↓reduceIte,
        show (2#5 == 31#5) = false from rfl, evalAddSub_W64_SUB, hsub1_val,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      have hpc_step : sE.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 4)) := by
        rw [sE_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]
    have hsF_run : sF.status = .Running := by rw [sF_eq]; exact hsE_run
    have hsF_mem : sF.mem = e.state.mem := by rw [sF_eq, hsE_mem]
    have hsF_sp : sF.sp = e.state.sp := by rw [sF_eq, hsE_sp]
    have hsF_x0 : sF.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sF_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hsE_x0
    have hsF_x1 : sF.readReg64 (.gpr 1#5) = addr a.withdrawals := by
      rw [sF_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hsE_x1
    have hsF_x2 : sF.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (cntNat - 1) := by
      rw [sF_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 2#5 _
    have hsF_x4 : sF.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [sF_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 2#5)]; exact hsE_x4
    have hsF_x30 : sF.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sF_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 2#5)]; exact hsE_x30
    have hsF_oth : ∀ k, 18 ≤ k → k ≤ 29 → sF.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (2#5 : BitVec 5).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sF_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk2']
      have hm := hsE_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    -- Step idx0 + 4: movz x3, #0x30
    have hfMov48 : e.prog.fetchMem sF.mem sF.pc = some iMov48 := by
      rw [hsF_mem, show sF.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 4)) by rw [sF_eq], hIdx, hProg]
      cases hPre : a.preset
      · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨7, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m7 a.fork
      · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨5, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n5 a.fork
    obtain ⟨sG, hsG⟩ : ∃ sG, sG = e.prog.evalInst iMov48 sF := ⟨_, rfl⟩
    have sG_eq : sG = { sF with
        regs := sF.regs.write 3#5 48#64
        pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 5)) } := by
      rw [hsG]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (3#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      have hpc_step : sF.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 5)) := by
        rw [sF_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]; rfl
    have hsG_run : sG.status = .Running := by rw [sG_eq]; exact hsF_run
    have hsG_mem : sG.mem = e.state.mem := by rw [sG_eq, hsF_mem]
    have hsG_sp : sG.sp = e.state.sp := by rw [sG_eq, hsF_sp]
    have hsG_x0 : sG.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sG_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hsF_x0
    have hsG_x1 : sG.readReg64 (.gpr 1#5) = addr a.withdrawals := by
      rw [sG_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hsF_x1
    have hsG_x2 : sG.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (cntNat - 1) := by
      rw [sG_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hsF_x2
    have hsG_x3 : sG.readReg64 (.gpr 3#5) = 48#64 := by
      rw [sG_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hsG_x4 : sG.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [sG_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hsF_x4
    have hsG_x30 : sG.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sG_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hsF_x30
    have hsG_oth : ∀ k, 18 ≤ k → k ≤ 29 → sG.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sG_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk3]
      have hm := hsF_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    -- Step idx0 + 5: madd x3, x2, x3, x1
    have hfMadd : e.prog.fetchMem sG.mem sG.pc = some iMadd := by
      rw [hsG_mem, show sG.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 5)) by rw [sG_eq], hIdx, hProg]
      cases hPre : a.preset
      · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨8, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m8 a.fork
      · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨6, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n6 a.fork
    obtain ⟨sH, hsH⟩ : ∃ sH, sH = e.prog.evalInst iMadd sG := ⟨_, rfl⟩
    have hmadd_val : addr a.withdrawals + BitVec.ofNat 64 (cntNat - 1) * 48#64 =
        addr (a.withdrawals + (cntNat - 1) * withdrawalStride) := by
      have hfitL := fits_last_validator_index a m hWFit hPos
      unfold Fits withdrawalStride at hfitL
      have h1 : a.withdrawals < 2 ^ 64 := by omega
      have h2 : cntNat - 1 < 2 ^ 64 := by omega
      have h3 : (cntNat - 1) * 48 < 2 ^ 64 := by omega
      have h4 : a.withdrawals + (cntNat - 1) * 48 < 2 ^ 64 := by omega
      apply BitVec.eq_of_toNat_eq
      simp only [addr, withdrawalStride, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
        Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
    have sH_eq : sH = { sG with
        regs := sG.regs.write 3#5 (addr (a.withdrawals + (cntNat - 1) * withdrawalStride))
        pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 6)) } := by
      rw [hsH]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execDataProc3, hsG_x1, hsG_x2, hsG_x3, hmadd_val,
        Arm64.State.writeReg, Arm64.State.writeReg64, show (3#5 == 31#5) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      have hpc_step : sG.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 6)) := by
        rw [sG_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]
    have hsH_run : sH.status = .Running := by rw [sH_eq]; exact hsG_run
    have hsH_mem : sH.mem = e.state.mem := by rw [sH_eq, hsG_mem]
    have hsH_sp : sH.sp = e.state.sp := by rw [sH_eq, hsG_sp]
    have hsH_x0 : sH.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sH_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hsG_x0
    have hsH_x3 : sH.readReg64 (.gpr 3#5) = addr (a.withdrawals + (cntNat - 1) * withdrawalStride) := by
      rw [sH_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hsH_x4 : sH.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [sH_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hsG_x4
    have hsH_x30 : sH.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sH_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hsG_x30
    have hsH_oth : ∀ k, 18 ≤ k → k ≤ 29 → sH.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sH_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk3]
      have hm := hsG_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    -- Step idx0 + 6: ldr x3, [x3, #0x20]
    have hfLdrVal : e.prog.fetchMem sH.mem sH.pc = some iLdrVal := by
      rw [hsH_mem, show sH.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 6)) by rw [sH_eq], hIdx, hProg]
      cases hPre : a.preset
      · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨9, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m9 a.fork
      · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨7, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n7 a.fork
    obtain ⟨sI, hsI⟩ : ∃ sI, sI = e.prog.evalInst iLdrVal sH := ⟨_, rfl⟩
    have hEaVal : evalAddrMode sH (.Offset (.gpr 3#5) 0x20#64) =
        (addr (a.withdrawals + 24 + (cntNat - 1) * withdrawalStride + 8), none) := by
      have hfitL := fits_last_validator_index a m hWFit hPos
      unfold Fits withdrawalStride at hfitL
      have haddV : addr (a.withdrawals + (cntNat - 1) * withdrawalStride) + 0x20#64 =
          addr (a.withdrawals + 24 + (cntNat - 1) * withdrawalStride + 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [addr, withdrawalStride, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : a.withdrawals + (cntNat - 1) * 48 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + (cntNat - 1) * 48 + 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (cntNat - 1) * 48 + 8 < 2 ^ 64)]
        omega
      simp only [evalAddrMode, hsH_x3, haddV]
    have hCanR_val : sH.mem.canRead (addr (a.withdrawals + 24 + (cntNat - 1) * withdrawalStride + 8)) 8 = true := by
      rw [hsH_mem]
      exact canRead8_of_canRead1 e.state.mem _ fun j hj =>
        hadm.readPerm _ (Or.inr (within_last_validator_index a m hWFit hPos j hj))
    let lastValNat := lastValidatorIndex m a
    let lastVal := BitVec.ofNat 64 lastValNat
    have hlast_read : sH.mem.read64 (addr (a.withdrawals + 24 + (cntNat - 1) * withdrawalStride + 8)) = lastVal := by
      rw [hsH_mem]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
    have sI_eq : sI = { sH with
        regs := sH.regs.write 3#5 lastVal
        pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 7)) } := by
      rw [hsI]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEaVal, MemWidth.bytes, hCanR_val, Bool.not_true, Bool.false_eq_true, ite_false,
        show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hlast_read,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      have hpc_step : sH.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 7)) := by
        rw [sH_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]
    have hsI_run : sI.status = .Running := by rw [sI_eq]; exact hsH_run
    have hsI_mem : sI.mem = e.state.mem := by rw [sI_eq, hsH_mem]
    have hsI_sp : sI.sp = e.state.sp := by rw [sI_eq, hsH_sp]
    have hsI_x0 : sI.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sI_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hsH_x0
    have hsI_x3 : sI.readReg64 (.gpr 3#5) = lastVal := by
      rw [sI_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hsI_x4 : sI.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [sI_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hsH_x4
    have hsI_x30 : sI.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sI_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hsH_x30
    have hsI_oth : ∀ k, 18 ≤ k → k ≤ 29 → sI.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sI_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk3]
      have hm := hsH_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    -- Step idx0 + 7: add x3, x3, #1
    have hfAdd1 : e.prog.fetchMem sI.mem sI.pc = some iAdd1 := by
      rw [hsI_mem, show sI.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 7)) by rw [sI_eq], hIdx, hProg]
      cases hPre : a.preset
      · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨10, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m10 a.fork
      · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨8, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n8 a.fork
    obtain ⟨sJ, hsJ⟩ : ∃ sJ, sJ = e.prog.evalInst iAdd1 sI := ⟨_, rfl⟩
    let nextValNat := lastValNat + 1
    let nextVal := BitVec.ofNat 64 nextValNat
    have hadd1_val : (AddWithCarry64 lastVal ((0x1#12 : BitVec 12).zeroExtend 64) false).1 = nextVal := by
      rw [addWithCarry64_false_res, show (0x1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      have hltL : lastValNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
      dsimp only [nextVal]
      rw [BitVec.toNat_add,
        show lastVal.toNat = lastValNat from by
          dsimp only [lastVal]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltL],
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOvPos]
    have sJ_eq : sJ = { sI with
        regs := sI.regs.write 3#5 nextVal
        pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 8)) } := by
      rw [hsJ]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execAddSubImm, Arm64.State.readReg, hsI_x3, Bool.false_eq_true, ↓reduceIte,
        evalAddSub_W64_ADD, hadd1_val, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (3#5 == 31#5) = false from rfl, Arm64.State.advancePC]
      have hpc_step : sI.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 8)) := by
        rw [sI_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]
    have hsJ_run : sJ.status = .Running := by rw [sJ_eq]; exact hsI_run
    have hsJ_mem : sJ.mem = e.state.mem := by rw [sJ_eq, hsI_mem]
    have hsJ_sp : sJ.sp = e.state.sp := by rw [sJ_eq, hsI_sp]
    have hsJ_x0 : sJ.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sJ_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hsI_x0
    have hsJ_x3 : sJ.readReg64 (.gpr 3#5) = nextVal := by
      rw [sJ_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hsJ_x4 : sJ.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [sJ_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hsI_x4
    have hsJ_x30 : sJ.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sJ_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hsI_x30
    have hsJ_oth : ∀ k, 18 ≤ k → k ≤ 29 → sJ.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sJ_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk3]
      have hm := hsI_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    -- Step idx0 + 8: b merge
    have hfBrM : e.prog.fetchMem sJ.mem sJ.pc = some (iBrMerge a.preset) := by
      rw [hsJ_mem, show sJ.pc = e.base + BitVec.ofNat 64 (4 * (idx0 + 8)) by rw [sJ_eq], hIdx, hProg]
      cases hPre : a.preset
      · rw [fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨11, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m11 a.fork
      · rw [fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem (hPre ▸ hLoaded)
            ⟨9, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n9 a.fork
    obtain ⟨sM, hsM⟩ : ∃ sM, sM = e.prog.evalInst (iBrMerge a.preset) sJ := ⟨_, rfl⟩
    have sM_eq : sM = { sJ with pc := e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset) } := by
      rw [hsM]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [Arm64.State.setPC]
      have hpcM : sJ.pc + (match a.preset with | .mainnet => 0x18#64 | .minimal => 0x10#64) =
          e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset) := by
        cases hPre : a.preset <;>
          (rw [sJ_eq, BitVec.add_assoc]; rw [hPre] at hIdx
           apply congrArg (e.base + ·); apply BitVec.eq_of_toNat_eq; simp [hIdx, mergeIdx])
      rw [hpcM]
    have hsM_run : sM.status = .Running := by rw [sM_eq]; exact hsJ_run
    have hsM_mem : sM.mem = e.state.mem := by rw [sM_eq, hsJ_mem]
    have hsM_sp : sM.sp = e.state.sp := by rw [sM_eq, hsJ_sp]
    have hsM_x0 : sM.readReg64 (.gpr 0#5) = addr a.state := by rw [sM_eq]; exact hsJ_x0
    have hsM_x3 : sM.readReg64 (.gpr 3#5) = nextVal := by rw [sM_eq]; exact hsJ_x3
    have hsM_x4 : sM.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [sM_eq]; exact hsJ_x4
    have hsM_x30 : sM.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by rw [sM_eq]; exact hsJ_x30
    have hsM_oth : ∀ k, 18 ≤ k → k ≤ 29 → sM.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; rw [sM_eq]; exact hsJ_oth k hk1 hk2
    obtain ⟨mEvs, f, hWalkM, hMLen, hMX0, hMMem, hMRet, hMSp, hMRd, hMWr, hMCalls⟩ :=
      merge_and_ret_exec e m a hProg hText hMkEv hLoaded hApart hSFit hCanW_slot sM nextValNat
        hNoOvPos hCntPos hsM_run (by rw [sM_eq]) hsM_mem hsM_sp hsM_x0 hsM_x3 hsM_x4 hsM_x30 hsM_oth
    let evE := e.mkEvent iSub1 sE
    let evF := e.mkEvent iMov48 sF
    let evG := e.mkEvent iMadd sG
    let evH := e.mkEvent iLdrVal sH
    let evI := e.mkEvent iAdd1 sI
    let evJ := e.mkEvent (iBrMerge a.preset) sJ
    have hevE : evE = ⟨sE.pc, e.state.sp, [], none⟩ := by simp [evE, hMkEv, mkEv, dataAccesses, callTarget, hsE_sp]
    have hevF : evF = ⟨sF.pc, e.state.sp, [], none⟩ := by simp [evF, hMkEv, mkEv, dataAccesses, callTarget, hsF_sp]
    have hevG : evG = ⟨sG.pc, e.state.sp, [], none⟩ := by simp [evG, hMkEv, mkEv, dataAccesses, callTarget, hsG_sp]
    have hevH : evH = ⟨sH.pc, e.state.sp,
        [⟨false, addr (a.withdrawals + 24 + (cntNat - 1) * withdrawalStride + 8), 8⟩], none⟩ := by
      simp [evH, hMkEv, mkEv, dataAccesses, hEaVal, callTarget, hsH_sp]
    have hevI : evI = ⟨sI.pc, e.state.sp, [], none⟩ := by simp [evI, hMkEv, mkEv, dataAccesses, callTarget, hsI_sp]
    have hevJ : evJ = ⟨sJ.pc, e.state.sp, [], none⟩ := by
      cases hPre : a.preset <;> simp [evJ, hMkEv, mkEv, dataAccesses, callTarget, hsJ_sp]
    let allEvs := [evB, evC, evD, evE, evF, evG, evH, evI, evJ] ++ mEvs
    have hWalk : DWalk e.prog e.mkEvent 0 sB f allEvs := by
      refine dwalk_flat_step hBRun hfLdrCnt (by decide) (by decide) ?_; rw [← hsC]
      refine dwalk_flat_step hsC_run hfCmp (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_; rw [← hsD]
      refine dwalk_flat_step hsD_run hfBne (by decide) (by decide) ?_; rw [← hsE]
      refine dwalk_flat_step hsE_run hfSub1 (by decide) (by decide) ?_; rw [← hsF]
      refine dwalk_flat_step hsF_run hfMov48 (by decide) (by decide) ?_; rw [← hsG]
      refine dwalk_flat_step hsG_run hfMadd (by decide) (by decide) ?_; rw [← hsH]
      refine dwalk_flat_step hsH_run hfLdrVal (by decide) (by decide) ?_; rw [← hsI]
      refine dwalk_flat_step hsI_run hfAdd1 (by decide) (by decide) ?_; rw [← hsJ]
      refine dwalk_flat_step hsJ_run hfBrM (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_; rw [← hsM]
      exact hWalkM
    refine ⟨allEvs, f, hWalk, ?_, hMX0, ?_, hMRet, ?_, ?_, ?_, ?_⟩
    · simp only [allEvs, hFull, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      cases hPre : a.preset <;> simp [hPre] at hMLen ⊢ <;> omega
    · intro newVal hnv
      simp only [hFull, ↓reduceIte] at hnv; subst hnv; exact hMMem
    · intro ev hev
      simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hevB]
      · rw [hevC]
      · rw [hevD]
      · rw [hevE]
      · rw [hevF]
      · rw [hevG]
      · rw [hevH]
      · rw [hevI]
      · rw [hevJ]
      · exact hMSp ev hev
    · simp only [hFull, ↓reduceIte]
      rw [dataBytes_append, hMRd, List.append_nil]
      simp [dataBytes, hevB, hevC, hevD, hevE, hevF, hevG, hevH, hevI, hevJ, DataAccess.addresses, cntNat, hFull]
      unfold pubFilter
      rw [← List.filter_append]
    · rw [dataBytes_append]
      have hpfxW : dataBytes e true [evB, evC, evD, evE, evF, evG, evH, evI, evJ] = [] := by
        simp [dataBytes, hevB, hevC, hevD, hevE, hevF, hevG, hevH, hevI, hevJ]
      rw [hpfxW, List.nil_append]; exact hMWr
    · rw [calls_append, hMCalls, List.append_nil]
      simp [calls, hevB, hevC, hevD, hevE, hevF, hevG, hevH, hevI, hevJ]
  · -- Branch 2: not full payload -> b.ne TAKEN -> idx0 + 9
    have hNoOvSw : nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64 := hNoOvSweep hFull
    have hZ_false : sD.pstate.z = false := by rw [hsD_z]; exact decide_eq_false hFull
    have sE_eq : sE = { sD with pc := e.base + BitVec.ofNat 64 (4 * (idx0 + 9)) } := by
      rw [hsE]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [ConditionHolds, hZ_false, Bool.not_false, ↓reduceIte, Arm64.State.setPC]
      have hpc_step : sD.pc + 0x1c#64 = e.base + BitVec.ofNat 64 (4 * (idx0 + 9)) := by
        rw [sD_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hpc_step]
    have hsE_run : sE.status = .Running := by rw [sE_eq]; exact hsD_run
    have hsE_mem : sE.mem = e.state.mem := by rw [sE_eq, hsD_mem]
    have hsE_sp : sE.sp = e.state.sp := by rw [sE_eq, hsD_sp]
    have hsE_x0 : sE.readReg64 (.gpr 0#5) = addr a.state := by rw [sE_eq]; exact hsD_x0
    have hsE_x4 : sE.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [sE_eq]; exact hsD_x4
    have hsE_x30 : sE.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by rw [sE_eq]; exact hsD_x30
    have hsE_oth : ∀ k, 18 ≤ k → k ≤ 29 → sE.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; rw [sE_eq]; exact hsD_oth k hk1 hk2
    have hCanR_cur : e.state.mem.canRead (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8 = true :=
      canRead8_of_canRead1 e.state.mem _ fun j hj => hadm.readPerm _ (Or.inl (within_next_idx a hSFit j hj))
    let curValNat := nextValidatorIndex m a
    let curVal := BitVec.ofNat 64 curValNat
    have hcur_read : e.state.mem.read64 (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) = curVal :=
      read64_eq_ofNat_u64At e.state.mem m hadm.memory _
    let nextValNat := curValNat + maxValidatorsPerWithdrawalsSweep a.preset
    let nextVal := BitVec.ofNat 64 nextValNat
    cases hPre : a.preset
    · -- Mainnet Branch 2: idx0 = 3 -> 12: im12, 13: im13, 14: im14, 15: im15, 16: iAddSweep -> merge (17)
      have hProgM : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList := hPre ▸ hProg
      have hLoadedM : (Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList).CodeLoaded e.state.mem :=
        hPre ▸ hLoaded
      have hsE_pc12 : sE.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
        rw [sE_eq, hIdx, hPre]
      have hf12 : e.prog.fetchMem sE.mem sE.pc = some (im12 a.fork) := by
        rw [hsE_mem, hsE_pc12, hProgM, fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨12, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m12 a.fork
      obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst (im12 a.fork) sE := ⟨_, rfl⟩
      have s13_eq : s13 = { sE with
          regs := sE.regs.write 16#5 (match a.fork with | .gloas => 0xc280#64 | _ => 0xc270#64)
          pc := e.base + BitVec.ofNat 64 (4 * 13) } := by
        rw [hs13]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        cases a.fork <;> (
          simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
            Arm64.State.advancePC]; rw [hsE_pc12, BitVec.add_assoc]; rfl)
      have hs13_run : s13.status = .Running := by rw [s13_eq]; exact hsE_run
      have hs13_mem : s13.mem = e.state.mem := by rw [s13_eq, hsE_mem]
      have hs13_sp : s13.sp = e.state.sp := by rw [s13_eq, hsE_sp]
      have hs13_x16 : s13.readReg64 (.gpr 16#5) = (match a.fork with | .gloas => 0xc280#64 | _ => 0xc270#64) := by
        rw [s13_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 16#5 _
      have hf13 : e.prog.fetchMem s13.mem s13.pc = some im13 := by
        rw [hs13_mem, show s13.pc = e.base + BitVec.ofNat 64 (4 * 13) by rw [s13_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨13, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m13 a.fork
      obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst im13 s13 := ⟨_, rfl⟩
      have s14_eq : s14 = { s13 with
          regs := s13.regs.write 16#5 (BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset .mainnet a.fork))
          pc := e.base + BitVec.ofNat 64 (4 * 14) } := by
        rw [hs14]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execMoveWide, Arm64.State.readReg, hs13_x16,
          Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
        rw [s13_eq, BitVec.add_assoc]; cases a.fork <;> (simp only [nextWithdrawalValidatorIndexOffset]; rfl)
      have hs14_run : s14.status = .Running := by rw [s14_eq]; exact hs13_run
      have hs14_mem : s14.mem = e.state.mem := by rw [s14_eq, hs13_mem]
      have hs14_sp : s14.sp = e.state.sp := by rw [s14_eq, hs13_sp]
      have hs14_x0 : s14.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s14_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s13_eq,
          regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]
        exact hsE_x0
      have hs14_x4 : s14.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [s14_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s13_eq,
          regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5)]
        exact hsE_x4
      have hs14_x16 : s14.readReg64 (.gpr 16#5) =
          BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset .mainnet a.fork) := by
        rw [s14_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 16#5 _
      have hs14_x30 : s14.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s14_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s13_eq,
          regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5)]
        exact hsE_x30
      have hs14_oth : ∀ k, 18 ≤ k → k ≤ 29 → s14.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [s14_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk16, s13_eq, regFile_read_write_ne _ _ hk16]
        have hm := hsE_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      have hf14 : e.prog.fetchMem s14.mem s14.pc = some im14 := by
        rw [hs14_mem, show s14.pc = e.base + BitVec.ofNat 64 (4 * 14) by rw [s14_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨14, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m14 a.fork
      obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst im14 s14 := ⟨_, rfl⟩
      have hEa14 : evalAddrMode s14 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
          (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), none) := by
        have hfs := fits_next_idx a hSFit; rw [hPre] at hfs; unfold Fits at hfs
        have hadd14 : addr a.state + BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset .mainnet a.fork) =
            addr (a.state + nextWithdrawalValidatorIndexOffset .mainnet a.fork) :=
          addr_add_nat a.state _ (by omega)
        dsimp only [evalAddrMode, extendVal]; rw [hs14_x0, hs14_x16, BitVec.shiftLeft_zero, hadd14, hPre]
      have s15_eq : s15 = { s14 with
          regs := s14.regs.write 3#5 curVal
          pc := e.base + BitVec.ofNat 64 (4 * 15) } := by
        rw [hs15]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          hEa14, MemWidth.bytes, hs14_mem, hCanR_cur, Bool.not_true, Bool.false_eq_true, ite_false,
          show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hcur_read,
          Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
        rw [s14_eq, BitVec.add_assoc]; rfl
      have hs15_run : s15.status = .Running := by rw [s15_eq]; exact hs14_run
      have hs15_mem : s15.mem = e.state.mem := by rw [s15_eq, hs14_mem]
      have hs15_sp : s15.sp = e.state.sp := by rw [s15_eq, hs14_sp]
      have hs15_x0 : s15.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s15_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hs14_x0
      have hs15_x3 : s15.readReg64 (.gpr 3#5) = curVal := by
        rw [s15_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 3#5 _
      have hs15_x4 : s15.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [s15_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hs14_x4
      have hs15_x30 : s15.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s15_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hs14_x30
      have hs15_oth : ∀ k, 18 ≤ k → k ≤ 29 → s15.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [s15_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk3]
        have hm := hs14_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      have hf15 : e.prog.fetchMem s15.mem s15.pc = some im15 := by
        rw [hs15_mem, show s15.pc = e.base + BitVec.ofNat 64 (4 * 15) by rw [s15_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨15, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m15 a.fork
      obtain ⟨s16, hs16⟩ : ∃ s16, s16 = e.prog.evalInst im15 s15 := ⟨_, rfl⟩
      have s16_eq : s16 = { s15 with
          regs := s15.regs.write 5#5 0x4000#64
          pc := e.base + BitVec.ofNat 64 (4 * 16) } := by
        rw [hs16]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
        rw [s15_eq, BitVec.add_assoc]; rfl
      have hs16_run : s16.status = .Running := by rw [s16_eq]; exact hs15_run
      have hs16_mem : s16.mem = e.state.mem := by rw [s16_eq, hs15_mem]
      have hs16_sp : s16.sp = e.state.sp := by rw [s16_eq, hs15_sp]
      have hs16_x0 : s16.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s16_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]; exact hs15_x0
      have hs16_x3 : s16.readReg64 (.gpr 3#5) = curVal := by
        rw [s16_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5)]; exact hs15_x3
      have hs16_x4 : s16.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [s16_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5)]; exact hs15_x4
      have hs16_x5 : s16.readReg64 (.gpr 5#5) = 0x4000#64 := by
        rw [s16_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 5#5 _
      have hs16_x30 : s16.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s16_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 5#5)]; exact hs15_x30
      have hs16_oth : ∀ k, 18 ≤ k → k ≤ 29 → s16.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [s16_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk5]
        have hm := hs15_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      have hf16 : e.prog.fetchMem s16.mem s16.pc = some iAddSweep := by
        rw [hs16_mem, show s16.pc = e.base + BitVec.ofNat 64 (4 * 16) by rw [s16_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨16, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m16 a.fork
      obtain ⟨sM, hsM⟩ : ∃ sM, sM = e.prog.evalInst iAddSweep s16 := ⟨_, rfl⟩
      have hadd_sw : (AddWithCarry64 curVal (shiftVal .W64 0x4000#64 .LSL 0) false).1 = nextVal := by
        change (AddWithCarry64 curVal 0x4000#64 false).1 = nextVal
        rw [addWithCarry64_false_res]
        apply BitVec.eq_of_toNat_eq
        have hltC : curValNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
        have hltS : nextValNat < 2 ^ 64 := hNoOvSw
        dsimp only [nextVal]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltC,
          show (0x4000#64 : BitVec 64).toNat = 16384 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltS]
        dsimp only [nextValNat, curValNat]
        rw [hPre, maxValidatorsPerWithdrawalsSweep]
        exact Nat.mod_eq_of_lt (by simpa [nextValNat, hPre, maxValidatorsPerWithdrawalsSweep] using hltS)
      have sM_eq : sM = { s16 with
          regs := s16.regs.write 3#5 nextVal
          pc := e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset) } := by
        rw [hsM]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execAddSubShift, Arm64.State.readReg, hs16_x3, hs16_x5,
          evalAddSub_W64_ADD, hadd_sw, Arm64.State.writeReg, Arm64.State.writeReg64,
          show (3#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
        have hpcM : s16.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset) := by
          rw [s16_eq, BitVec.add_assoc, hPre, mergeIdx]; rfl
        rw [hpcM]
      have hsM_run : sM.status = .Running := by rw [sM_eq]; exact hs16_run
      have hsM_mem : sM.mem = e.state.mem := by rw [sM_eq, hs16_mem]
      have hsM_sp : sM.sp = e.state.sp := by rw [sM_eq, hs16_sp]
      have hsM_x0 : sM.readReg64 (.gpr 0#5) = addr a.state := by
        rw [sM_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hs16_x0
      have hsM_x3 : sM.readReg64 (.gpr 3#5) = nextVal := by
        rw [sM_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 3#5 _
      have hsM_x4 : sM.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [sM_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hs16_x4
      have hsM_x30 : sM.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [sM_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hs16_x30
      have hsM_oth : ∀ k, 18 ≤ k → k ≤ 29 → sM.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [sM_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk3]
        have hm := hs16_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      obtain ⟨mEvs, f, hWalkM, hMLen, hMX0, hMMem, hMRet, hMSp, hMRd, hMWr, hMCalls⟩ :=
        merge_and_ret_exec e m a hProg hText hMkEv hLoaded hApart hSFit hCanW_slot sM nextValNat
          hNoOvSw hCntPos hsM_run (by rw [sM_eq]) hsM_mem hsM_sp hsM_x0 hsM_x3 hsM_x4 hsM_x30 hsM_oth
      let evE := e.mkEvent (im12 a.fork) sE
      let ev13 := e.mkEvent im13 s13
      let ev14 := e.mkEvent im14 s14
      let ev15 := e.mkEvent im15 s15
      let ev16 := e.mkEvent iAddSweep s16
      have hevE : evE = ⟨sE.pc, e.state.sp, [], none⟩ := by simp [evE, hMkEv, mkEv, dataAccesses, callTarget, hsE_sp]
      have hev13 : ev13 = ⟨s13.pc, e.state.sp, [], none⟩ := by simp [ev13, hMkEv, mkEv, dataAccesses, callTarget, hs13_sp]
      have hev14 : ev14 = ⟨s14.pc, e.state.sp,
          [⟨false, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
        simp [ev14, hMkEv, mkEv, dataAccesses, hEa14, callTarget, hs14_sp]
      have hev15 : ev15 = ⟨s15.pc, e.state.sp, [], none⟩ := by simp [ev15, hMkEv, mkEv, dataAccesses, callTarget, hs15_sp]
      have hev16 : ev16 = ⟨s16.pc, e.state.sp, [], none⟩ := by
        simp [ev16, hMkEv, mkEv, dataAccesses, callTarget, hs16_sp]
      let allEvs := [evB, evC, evD, evE, ev13, ev14, ev15, ev16] ++ mEvs
      have hWalk : DWalk e.prog e.mkEvent 0 sB f allEvs := by
        refine dwalk_flat_step hBRun hfLdrCnt (by decide) (by decide) ?_; rw [← hsC]
        refine dwalk_flat_step hsC_run hfCmp (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_; rw [← hsD]
        refine dwalk_flat_step hsD_run hfBne (by decide) (by decide) ?_; rw [← hsE]
        refine dwalk_flat_step hsE_run hf12 (by cases a.fork <;> decide) (by cases a.fork <;> decide) ?_; rw [← hs13]
        refine dwalk_flat_step hs13_run hf13 (by decide) (by decide) ?_; rw [← hs14]
        refine dwalk_flat_step hs14_run hf14 (by decide) (by decide) ?_; rw [← hs15]
        refine dwalk_flat_step hs15_run hf15 (by decide) (by decide) ?_; rw [← hs16]
        refine dwalk_flat_step hs16_run hf16 (by decide) (by decide) ?_; rw [← hsM]
        exact hWalkM
      refine ⟨allEvs, f, hWalk, ?_, hMX0, ?_, hMRet, ?_, ?_, ?_, ?_⟩
      · have hFull' : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload .mainnet := by
          rw [← hPre]; exact hFull
        simp only [allEvs, hFull', ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        rw [hPre] at hMLen; simp only at hMLen; omega
      · intro newVal hnv
        have hFull' : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload .mainnet := by
          rw [← hPre]; exact hFull
        simp only [hFull', ↓reduceIte] at hnv
        subst hnv; exact hPre ▸ hMMem
      · intro ev hev
        simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · rw [hevB]
        · rw [hevC]
        · rw [hevD]
        · rw [hevE]
        · rw [hev13]
        · rw [hev14]
        · rw [hev15]
        · rw [hev16]
        · exact hMSp ev hev
      · have hFull' : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload .mainnet := by
          rw [← hPre]; exact hFull
        simp only [hFull', ↓reduceIte]
        rw [dataBytes_append, hMRd, List.append_nil]
        simp [dataBytes, hevB, hevC, hevD, hevE, hev13, hev14, hev15, hev16, DataAccess.addresses, hPre]
        unfold pubFilter
        rw [← List.filter_append]
      · rw [dataBytes_append]
        have hpfxW : dataBytes e true [evB, evC, evD, evE, ev13, ev14, ev15, ev16] = [] := by
          simp [dataBytes, hevB, hevC, hevD, hevE, hev13, hev14, hev15, hev16]
        rw [hpfxW, List.nil_append]; exact hPre ▸ hMWr
      · rw [calls_append, hMCalls, List.append_nil]
        simp [calls, hevB, hevC, hevD, hevE, hev13, hev14, hev15, hev16]
    · -- Minimal Branch 2: idx0 = 1 -> 10: in10, 11: in11, 12: iAddSweep -> merge (13)
      have hProgN : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList := hPre ▸ hProg
      have hLoadedN : (Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList).CodeLoaded e.state.mem :=
        hPre ▸ hLoaded
      have hsE_pc10 : sE.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
        rw [sE_eq, hIdx, hPre]
      have hf10 : e.prog.fetchMem sE.mem sE.pc = some (in10 a.fork) := by
        rw [hsE_mem, hsE_pc10, hProgN, fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem hLoadedN
            ⟨10, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n10 a.fork
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst (in10 a.fork) sE := ⟨_, rfl⟩
      have hEa10 : evalAddrMode sE (.Offset (.gpr 0#5) (match a.fork with | .gloas => 0x2880#64 | _ => 0x2870#64)) =
          (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), none) := by
        have hadd10 : addr a.state + (match a.fork with | .gloas => 0x2880#64 | _ => 0x2870#64) =
            addr (a.state + nextWithdrawalValidatorIndexOffset .minimal a.fork) := by
          have hax := addr_add_next_idx a hSFit
          rw [hPre] at hax
          cases hFk : a.fork <;>
            (rw [hFk] at hax; simpa [nextWithdrawalValidatorIndexOffset] using hax)
        dsimp only [evalAddrMode]; rw [hsE_x0, hadd10, hPre]
      have s11_eq : s11 = { sE with
          regs := sE.regs.write 3#5 curVal
          pc := e.base + BitVec.ofNat 64 (4 * 11) } := by
        rw [hs11]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          hEa10, MemWidth.bytes, hsE_mem, hCanR_cur, Bool.not_true, Bool.false_eq_true, ite_false,
          show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hcur_read,
          Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
        have hpc11 : sE.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * 11) := by
          rw [hsE_pc10, BitVec.add_assoc]; rfl
        rw [hpc11]
      have hs11_run : s11.status = .Running := by rw [s11_eq]; exact hsE_run
      have hs11_mem : s11.mem = e.state.mem := by rw [s11_eq, hsE_mem]
      have hs11_sp : s11.sp = e.state.sp := by rw [s11_eq, hsE_sp]
      have hs11_x0 : s11.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s11_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hsE_x0
      have hs11_x3 : s11.readReg64 (.gpr 3#5) = curVal := by
        rw [s11_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 3#5 _
      have hs11_x4 : s11.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [s11_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hsE_x4
      have hs11_x30 : s11.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s11_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hsE_x30
      have hs11_oth : ∀ k, 18 ≤ k → k ≤ 29 → s11.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [s11_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk3]
        have hm := hsE_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      have hf11 : e.prog.fetchMem s11.mem s11.pc = some in11 := by
        rw [hs11_mem, show s11.pc = e.base + BitVec.ofNat 64 (4 * 11) by rw [s11_eq], hProgN,
          fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem hLoadedN
            ⟨11, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n11 a.fork
      obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst in11 s11 := ⟨_, rfl⟩
      have s12_eq : s12 = { s11 with
          regs := s11.regs.write 5#5 0x10#64
          pc := e.base + BitVec.ofNat 64 (4 * 12) } := by
        rw [hs12]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
          show (5#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
        have hpc12 : s11.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * 12) := by
          rw [s11_eq, BitVec.add_assoc]; rfl
        rw [hpc12]; rfl
      have hs12_run : s12.status = .Running := by rw [s12_eq]; exact hs11_run
      have hs12_mem : s12.mem = e.state.mem := by rw [s12_eq, hs11_mem]
      have hs12_sp : s12.sp = e.state.sp := by rw [s12_eq, hs11_sp]
      have hs12_x0 : s12.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s12_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]; exact hs11_x0
      have hs12_x3 : s12.readReg64 (.gpr 3#5) = curVal := by
        rw [s12_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5)]; exact hs11_x3
      have hs12_x4 : s12.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [s12_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5)]; exact hs11_x4
      have hs12_x5 : s12.readReg64 (.gpr 5#5) = 0x10#64 := by
        rw [s12_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 5#5 _
      have hs12_x30 : s12.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s12_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 5#5)]; exact hs11_x30
      have hs12_oth : ∀ k, 18 ≤ k → k ≤ 29 → s12.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [s12_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk5]
        have hm := hs11_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      have hf12 : e.prog.fetchMem s12.mem s12.pc = some iAddSweep := by
        rw [hs12_mem, show s12.pc = e.base + BitVec.ofNat 64 (4 * 12) by rw [s12_eq], hProgN,
          fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem hLoadedN
            ⟨12, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n12 a.fork
      obtain ⟨sM, hsM⟩ : ∃ sM, sM = e.prog.evalInst iAddSweep s12 := ⟨_, rfl⟩
      have hadd_sw : (AddWithCarry64 curVal (shiftVal .W64 0x10#64 .LSL 0) false).1 = nextVal := by
        change (AddWithCarry64 curVal 0x10#64 false).1 = nextVal
        rw [addWithCarry64_false_res]
        apply BitVec.eq_of_toNat_eq
        have hltC : curValNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
        have hltS : nextValNat < 2 ^ 64 := hNoOvSw
        dsimp only [nextVal]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltC,
          show (0x10#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltS]
        dsimp only [nextValNat, curValNat]
        rw [hPre, maxValidatorsPerWithdrawalsSweep]
        exact Nat.mod_eq_of_lt (by simpa [nextValNat, hPre, maxValidatorsPerWithdrawalsSweep] using hltS)
      have sM_eq : sM = { s12 with
          regs := s12.regs.write 3#5 nextVal
          pc := e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset) } := by
        rw [hsM]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [execAddSubShift, Arm64.State.readReg, hs12_x3, hs12_x5,
          evalAddSub_W64_ADD, hadd_sw, Arm64.State.writeReg, Arm64.State.writeReg64,
          show (3#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
        have hpcM : s12.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * mergeIdx a.preset) := by
          rw [s12_eq, BitVec.add_assoc, hPre, mergeIdx]; rfl
        rw [hpcM]
      have hsM_run : sM.status = .Running := by rw [sM_eq]; exact hs12_run
      have hsM_mem : sM.mem = e.state.mem := by rw [sM_eq, hs12_mem]
      have hsM_sp : sM.sp = e.state.sp := by rw [sM_eq, hs12_sp]
      have hsM_x0 : sM.readReg64 (.gpr 0#5) = addr a.state := by
        rw [sM_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hs12_x0
      have hsM_x3 : sM.readReg64 (.gpr 3#5) = nextVal := by
        rw [sM_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 3#5 _
      have hsM_x4 : sM.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [sM_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hs12_x4
      have hsM_x30 : sM.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [sM_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5)]; exact hs12_x30
      have hsM_oth : ∀ k, 18 ≤ k → k ≤ 29 → sM.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [sM_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk3]
        have hm := hs12_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      obtain ⟨mEvs, f, hWalkM, hMLen, hMX0, hMMem, hMRet, hMSp, hMRd, hMWr, hMCalls⟩ :=
        merge_and_ret_exec e m a hProg hText hMkEv hLoaded hApart hSFit hCanW_slot sM nextValNat
          hNoOvSw hCntPos hsM_run (by rw [sM_eq]) hsM_mem hsM_sp hsM_x0 hsM_x3 hsM_x4 hsM_x30 hsM_oth
      let evE := e.mkEvent (in10 a.fork) sE
      let ev11 := e.mkEvent in11 s11
      let ev12 := e.mkEvent iAddSweep s12
      have hevE : evE = ⟨sE.pc, e.state.sp,
          [⟨false, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
        simp [evE, hMkEv, mkEv, dataAccesses, hEa10, callTarget, hsE_sp]
      have hev11 : ev11 = ⟨s11.pc, e.state.sp, [], none⟩ := by simp [ev11, hMkEv, mkEv, dataAccesses, callTarget, hs11_sp]
      have hev12 : ev12 = ⟨s12.pc, e.state.sp, [], none⟩ := by
        simp [ev12, hMkEv, mkEv, dataAccesses, callTarget, hs12_sp]
      let allEvs := [evB, evC, evD, evE, ev11, ev12] ++ mEvs
      have hWalk : DWalk e.prog e.mkEvent 0 sB f allEvs := by
        refine dwalk_flat_step hBRun hfLdrCnt (by decide) (by decide) ?_; rw [← hsC]
        refine dwalk_flat_step hsC_run hfCmp (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_; rw [← hsD]
        refine dwalk_flat_step hsD_run hfBne (by decide) (by decide) ?_; rw [← hsE]
        refine dwalk_flat_step hsE_run hf10 (by cases a.fork <;> decide) (by cases a.fork <;> decide) ?_; rw [← hs11]
        refine dwalk_flat_step hs11_run hf11 (by decide) (by decide) ?_; rw [← hs12]
        refine dwalk_flat_step hs12_run hf12 (by decide) (by decide) ?_; rw [← hsM]
        exact hWalkM
      refine ⟨allEvs, f, hWalk, ?_, hMX0, ?_, hMRet, ?_, ?_, ?_, ?_⟩
      · have hFull' : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload .minimal := by
          rw [← hPre]; exact hFull
        simp only [allEvs, hFull', ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        rw [hPre] at hMLen; simp only at hMLen; omega
      · intro newVal hnv
        have hFull' : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload .minimal := by
          rw [← hPre]; exact hFull
        simp only [hFull', ↓reduceIte] at hnv
        subst hnv; exact hPre ▸ hMMem
      · intro ev hev
        simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · rw [hevB]
        · rw [hevC]
        · rw [hevD]
        · rw [hevE]
        · rw [hev11]
        · rw [hev12]
        · exact hMSp ev hev
      · have hFull' : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload .minimal := by
          rw [← hPre]; exact hFull
        simp only [hFull', ↓reduceIte]
        rw [dataBytes_append, hMRd, List.append_nil]
        simp [dataBytes, hevB, hevC, hevD, hevE, hev11, hev12, DataAccess.addresses, hPre]
        unfold pubFilter
        rw [← List.filter_append]
      · rw [dataBytes_append]
        have hpfxW : dataBytes e true [evB, evC, evD, evE, ev11, ev12] = [] := by
          simp [dataBytes, hevB, hevC, hevD, hevE, hev11, hev12]
        rw [hpfxW, List.nil_append]; exact hPre ▸ hMWr
      · rw [calls_append, hMCalls, List.append_nil]
        simp [calls, hevB, hevC, hevD, hevE, hev11, hev12]

private theorem guarantees_of_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hCntPos : 0 < validatorsCount m a)
    (hWFit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hNoOvFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset → lastValidatorIndex m a + 1 < 2 ^ 64)
    (hNoOvSweep : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset →
      nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64)
    (f : Arm64.State) (allEvs : List Event)
    (hTX0 : f.readReg64 (.gpr 0#5) = 0#64)
    (hTMem : ∀ (newVal : Nat),
      newVal =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          lastValidatorIndex m a + 1
        else
          nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
      f.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (newVal % validatorsCount m a)))
    (hRds : (project e f allEvs).reads =
        (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j)).filter (pubFilter e))
    (hWrs : (project e f allEvs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e))
    (hCls : (project e f allEvs).calls = [])
    (hStkLe : (project e f allEvs).stack ≤ spec.stackBound .arm64 m a)
    (hStp : (project e f allEvs).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          (match a.preset with | .mainnet => 19 | .minimal => 15)
        else
          (match a.preset with | .mainnet => 18 | .minimal => 12))) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f allEvs) := by
  refine
  { result := ?_
    writes := fun p hp => by
      change p ∈ (project e f allEvs).writes at hp
      rw [hWrs] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (within_next_idx a hSFit j hj)
    reads := fun p hp => by
      change p ∈ (project e f allEvs).reads at hp
      rw [hRds] at hp
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull), List.mem_filter, List.mem_append, List.mem_map,
          List.mem_range] at hp
        rcases hp.1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · exact Or.inl (Or.inl (within_validators_count a hSFit j hj))
        · exact Or.inl (Or.inr (within_count a m hWFit j hj))
        · have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
          exact Or.inl (Or.inr (within_last_validator_index a m hWFit hPos j hj))
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull), List.mem_filter, List.mem_append, List.mem_map,
          List.mem_range] at hp
        rcases hp.1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · exact Or.inl (Or.inl (within_validators_count a hSFit j hj))
        · exact Or.inl (Or.inr (within_count a m hWFit j hj))
        · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
    unchanged := fun p hnw _ _ => by
      change f.mem.read8 p = m p
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · have hmem := hTMem (lastValidatorIndex m a + 1) (by simp only [hFull, ↓reduceIte])
        rw [hmem]
        have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 p := by
          intro hw; apply hnw
          show Within a.state (beaconStateMinBytes a.preset a.fork) p
          unfold Within at hw ⊢; have := next_idx_offset_fits a.preset a.fork; omega
        rw [read8_write64_outside _ _ (fits_next_idx a hSFit) _ p hnotW, hadm.memory]
      · have hmem := hTMem (nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) (by simp only [hFull, ↓reduceIte])
        rw [hmem]
        have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 p := by
          intro hw; apply hnw
          show Within a.state (beaconStateMinBytes a.preset a.fork) p
          unfold Within at hw ⊢; have := next_idx_offset_fits a.preset a.fork; omega
        rw [read8_write64_outside _ _ (fits_next_idx a hSFit) _ p hnotW, hadm.memory]
    rollback := fun hst _ => absurd (by change (f.readReg64 (argReg 0)).toNat = 0; dsimp only [argReg]; rw [hTX0]; rfl : (project e f _).status = 0) hst
    noFailedEffects := fun _ => rfl
    calls := fun c hc => by rw [hCls] at hc; simp at hc
    stack := hStkLe
    steps := by
      change allEvs.length ≤ stepBound m a
      rw [show allEvs.length = (project e f allEvs).steps from rfl, hStp]
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hFull)]
        cases a.preset <;> simp [stepBound]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hFull)]
        cases a.preset <;> simp [stepBound]
    effects := rfl }
  refine ⟨by change (f.readReg64 (argReg 0)).toNat = 0; dsimp only [argReg]; rw [hTX0]; rfl, ?_, ?_⟩
  · by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
    · have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
      have hNoOvPos : lastValidatorIndex m a + 1 < 2 ^ 64 := hNoOvFull hFull
      let newVal := lastValidatorIndex m a + 1
      refine ⟨newVal % validatorsCount m a,
        expectedNextWithdrawalValidatorIndex_full hCntPos hFull hNoOvPos,
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvPos, ?_⟩
      change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) =
        newVal % validatorsCount m a
      rw [hTMem newVal (by dsimp only [newVal]; simp only [hFull, ↓reduceIte]), readLE_write64 _ _ _ (fits_next_idx a hSFit)]
      have hlt : newVal % validatorsCount m a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvPos
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · have hNoOvSw := hNoOvSweep hFull
      let newVal := nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset
      refine ⟨newVal % validatorsCount m a,
        expectedNextWithdrawalValidatorIndex_sweep hCntPos hFull hNoOvSw,
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvSw, ?_⟩
      change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) =
        newVal % validatorsCount m a
      rw [hTMem newVal (by dsimp only [newVal]; simp only [hFull, ↓reduceIte]), readLE_write64 _ _ _ (fits_next_idx a hSFit)]
      have hlt : newVal % validatorsCount m a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvSw
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · intro i _ hnot
    change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
    have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 (addr (a.state + i)) := by
      intro hw; unfold Within at hw
      have hfitS := fits_next_idx a hSFit; unfold Fits at hfitS
      have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw; omega
    by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
    · rw [hTMem (lastValidatorIndex m a + 1) (by simp only [hFull, ↓reduceIte]),
        read8_write64_outside _ _ (fits_next_idx a hSFit) _ _ hnotW, hadm.memory]
    · rw [hTMem (nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) (by simp only [hFull, ↓reduceIte]),
        read8_write64_outside _ _ (fits_next_idx a hSFit) _ _ hnotW, hadm.memory]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset a.fork) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          (match a.preset with | .mainnet => 19 | .minimal => 15)
        else
          (match a.preset with | .mainnet => 18 | .minimal => 12)) := by
  obtain ⟨_, _hSal, hSFit, hCntPos, _hWal, hWmax, hWFit, _hApart, hNoOvFull, hNoOvSweep⟩ := hent
  obtain ⟨v, hv, hpv, hfkv, hprog, htext, hmkEv, hentry⟩ := hvMatch
  have hws : variantWords v = forkPresetWords a.preset a.fork := variantWords_eq_forkPreset hv hpv hfkv
  have hloaded := hadm.loaded
  rw [hprog, hws] at hloaded
  rw [hws] at htext hprog
  have hRun0 : e.state.status = .Running := hadm.running
  have hPc0 : e.state.pc = e.base := by rw [hadm.pc, hentry, BitVec.add_zero]
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, UpdateNextWithdrawalValidatorIndex.argsList, argReg, addr] using hadm.argRegs 0 (by simp [argsList, UpdateNextWithdrawalValidatorIndex.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.withdrawals := by
    simpa [argsList, UpdateNextWithdrawalValidatorIndex.argsList, argReg, addr] using hadm.argRegs 1 (by simp [argsList, UpdateNextWithdrawalValidatorIndex.argsList])
  have hBndEq : e.stackBytes = 0 := hadm.stackBytes
  have hCanR_vcnt : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem _ fun j hj =>
      hadm.readPerm _ (Or.inl (within_validators_count a hSFit j hj))
  let vCntNat := validatorsCount m a
  let vCntVal := BitVec.ofNat 64 vCntNat
  have hvcnt_read : e.state.mem.read64 (addr (a.state + validatorsCountOffset a.preset)) = vCntVal :=
    read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have hX30_0 : e.state.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := rfl
  have hOth0 : ∀ k, 18 ≤ k → k ≤ 29 → e.state.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun _ _ _ => rfl
  have hSp0 : e.state.sp = e.state.sp := rfl
  cases hPre : a.preset
  · -- Mainnet: 0: im0, 1: im1, 2: im2 -> sB at idx0 = 3
    have hProgM : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList := hPre ▸ hprog
    have hLoadedM : (Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList).CodeLoaded e.state.mem :=
      hPre ▸ hloaded
    have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some im0 := by
      rw [hPc0, show e.base = e.base + BitVec.ofNat 64 (4 * 0) by simp, hProgM,
        fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
          ⟨0, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m0 a.fork
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst im0 e.state := ⟨_, rfl⟩
    have s1_eq : s1 = { e.state with
        regs := e.state.regs.write 16#5 0x130#64
        pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
      rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (16#5 == 31#5) = false from rfl, Arm64.State.advancePC]
      rw [hPc0]; rfl
    have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hRun0
    have hs1_mem : s1.mem = e.state.mem := by rw [s1_eq]
    have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
    have hs1_x16 : s1.readReg64 (.gpr 16#5) = 0x130#64 := by
      rw [s1_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some im1 := by
      rw [hs1_mem, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProgM,
        fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
          ⟨1, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m1 a.fork
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst im1 s1 := ⟨_, rfl⟩
    have s2_eq : s2 = { s1 with
        regs := s1.regs.write 16#5 (BitVec.ofNat 64 (validatorsCountOffset .mainnet))
        pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execMoveWide, Arm64.State.readReg, hs1_x16,
        Arm64.State.writeReg, Arm64.State.writeReg64,
        show (16#5 == 31#5) = false from rfl, Arm64.State.advancePC]
      have hpc2 : s1.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [s1_eq, BitVec.add_assoc]; rfl
      rw [hpc2]; rfl
    have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
    have hs2_mem : s2.mem = e.state.mem := by rw [s2_eq, hs1_mem]
    have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s2_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hX0
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.withdrawals := by
      rw [s2_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 16#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 16#5)]; exact hX1
    have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
      rw [s2_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [s2_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5)]
    have hs2_oth : ∀ k, 18 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s2_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk16, s1_eq, regFile_read_write_ne _ _ hk16]
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some im2 := by
      rw [hs2_mem, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProgM,
        fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
          ⟨2, by rw [forkPresetWords_size]; decide⟩]
      exact dec_m2 a.fork
    obtain ⟨sB, hsB⟩ : ∃ sB, sB = e.prog.evalInst im2 s2 := ⟨_, rfl⟩
    have hEa2 : evalAddrMode s2 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
        (addr (a.state + validatorsCountOffset a.preset), none) := by
      have hfs := fits_validators_count a hSFit; rw [hPre] at hfs; unfold Fits at hfs
      rw [show validatorsCountOffset .mainnet = 0x80130 from rfl] at hfs
      have hadd2 : addr a.state + BitVec.ofNat 64 0x80130 =
          addr (a.state + validatorsCountOffset a.preset) := by
        rw [hPre, show validatorsCountOffset .mainnet = 0x80130 from rfl]
        exact addr_add_nat a.state 0x80130 (by omega)
      dsimp only [evalAddrMode, extendVal]
      rw [hs2_x0, hs2_x16, show validatorsCountOffset .mainnet = 0x80130 from rfl,
        BitVec.shiftLeft_zero, hadd2]
    have sB_eq : sB = { s2 with
        regs := s2.regs.write 4#5 vCntVal
        pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
      rw [hsB]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa2, MemWidth.bytes, hs2_mem, hCanR_vcnt, Bool.not_true, Bool.false_eq_true, ite_false,
        show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hvcnt_read,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      have hpcB : s2.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * 3) := by rw [s2_eq, BitVec.add_assoc]; rfl
      rw [hpcB]
    have hsB_run : sB.status = .Running := by rw [sB_eq]; exact hs2_run
    have hsB_mem : sB.mem = e.state.mem := by rw [sB_eq, hs2_mem]
    have hsB_sp : sB.sp = e.state.sp := by rw [sB_eq, hs2_sp]
    have hsB_x0 : sB.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sB_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hs2_x0
    have hsB_x1 : sB.readReg64 (.gpr 1#5) = addr a.withdrawals := by
      rw [sB_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hs2_x1
    have hsB_x4 : sB.readReg64 (.gpr 4#5) = vCntVal := by
      rw [sB_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 4#5 _
    have hsB_x30 : sB.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sB_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 4#5)]; exact hs2_x30
    have hsB_oth : ∀ k, 18 ≤ k → k ≤ 29 → sB.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (4#5 : BitVec 5).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sB_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk4]
      have hm := hs2_oth k hk1 hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    obtain ⟨tEvs, f, hWalkT, hTLen, hTX0, hTMem, hTRet, hTSp, hTRd, hTWr, hTCalls⟩ :=
      shared_tail_exec e m a hprog htext hmkEv hloaded hadm hSFit hWFit hCntPos hWmax hNoOvFull hNoOvSweep
        sB 3 (by simp [hPre]) hsB_run (by rw [sB_eq]) hsB_mem hsB_sp hsB_x0 hsB_x1 hsB_x4 hsB_x30 hsB_oth
    let ev0 := e.mkEvent im0 e.state
    let ev1 := e.mkEvent im1 s1
    let ev2 := e.mkEvent im2 s2
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [], none⟩ := by simp [ev0, hmkEv, mkEv, dataAccesses, callTarget]
    have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by simp [ev1, hmkEv, mkEv, dataAccesses, callTarget, hs1_sp]
    have hev2 : ev2 = ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
      simp [ev2, hmkEv, mkEv, dataAccesses, hEa2, callTarget, hs2_sp]
    obtain ⟨allEvs, hallEvs⟩ : ∃ allEvs, allEvs = [ev0, ev1, ev2] ++ tEvs := ⟨_, rfl⟩
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
      rw [hallEvs]
      refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hsB]
      exact hWalkT
    have hRds : (project e f allEvs).reads =
        (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change dataBytes e false allEvs = _
      rw [hallEvs, dataBytes_append, hTRd]
      have hpfxR : dataBytes e false [ev0, ev1, ev2] =
          ((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
        simp [dataBytes, hev0, hev1, hev2]; rfl
      rw [hpfxR, ← List.filter_append]
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · simp only [hFull, ↓reduceIte, List.append_assoc]
      · simp only [hFull, ↓reduceIte, List.append_assoc]
    have hWrs : (project e f allEvs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e true allEvs = _
      rw [hallEvs, dataBytes_append, hTWr]
      have hpfxW : dataBytes e true [ev0, ev1, ev2] = [] := by simp [dataBytes, hev0, hev1, hev2]
      rw [hpfxW, List.nil_append]
    have hCls : (project e f allEvs).calls = [] := by
      change calls e allEvs = _
      rw [hallEvs, calls_append, hTCalls, List.append_nil]
      simp [calls, hev0, hev1, hev2]
    have hStkLe : (project e f allEvs).stack ≤ spec.stackBound .arm64 m a := by
      change stackUse e allEvs ≤ 0
      apply stackUse_le_of_all
      intro ev hev
      change (e.state.sp - ev.low).toNat ≤ 0
      have hev_sp : ev.low = e.state.sp := by
        rw [hallEvs] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl) | hev
        · rw [hev0]
        · rw [hev1]
        · rw [hev2]
        · exact hTSp ev hev
      rw [hev_sp]; simp
    have hStp : (project e f allEvs).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          (match a.preset with | .mainnet => 19 | .minimal => 15)
        else
          (match a.preset with | .mainnet => 18 | .minimal => 12)) := by
      change allEvs.length = _
      rw [hallEvs]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hPre] at hTLen ⊢
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload .mainnet
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull)] at hTLen ⊢; simp only [hTLen]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull)] at hTLen ⊢; simp only [hTLen]
    have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f allEvs) :=
      guarantees_of_summary e m a hadm hSFit hCntPos hWFit hNoOvFull hNoOvSweep f allEvs
        hTX0 hTMem hRds hWrs hCls hStkLe hStp
    refine ⟨f, allEvs, hWalk, hGuar, hTRet, ?_, ?_, ?_, rfl, ?_⟩
    · rw [← hPre]; exact hRds
    · rw [← hPre]; exact hWrs
    · exact hCls
    · rw [← hPre]; exact hStp
  · -- Minimal: 0: in0 -> sB at idx0 = 1
    have hProgN : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList := hPre ▸ hprog
    have hLoadedN : (Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList).CodeLoaded e.state.mem :=
      hPre ▸ hloaded
    have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some in0 := by
      rw [hPc0, show e.base = e.base + BitVec.ofNat 64 (4 * 0) by simp, hProgN,
        fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem hLoadedN
          ⟨0, by rw [forkPresetWords_size]; decide⟩]
      exact dec_n0 a.fork
    obtain ⟨sB, hsB⟩ : ∃ sB, sB = e.prog.evalInst in0 e.state := ⟨_, rfl⟩
    have hEa0 : evalAddrMode e.state (.Offset (.gpr 0#5) 0x1130#64) =
        (addr (a.state + validatorsCountOffset a.preset), none) := by
      have hfs := fits_validators_count a hSFit; rw [hPre] at hfs
      unfold Fits at hfs
      rw [show validatorsCountOffset .minimal = 0x1130 from rfl] at hfs
      have hadd0 : addr a.state + 0x1130#64 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hPre, show validatorsCountOffset .minimal = 0x1130 from rfl]
        exact addr_add_nat a.state 0x1130 (by omega)
      dsimp only [evalAddrMode]; rw [hX0, hadd0]
    have sB_eq : sB = { e.state with
        regs := e.state.regs.write 4#5 vCntVal
        pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
      rw [hsB]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa0, MemWidth.bytes, hCanR_vcnt, Bool.not_true, Bool.false_eq_true, ite_false,
        show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hvcnt_read,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [hPc0]
    have hsB_run : sB.status = .Running := by rw [sB_eq]; exact hRun0
    have hsB_mem : sB.mem = e.state.mem := by rw [sB_eq]
    have hsB_sp : sB.sp = e.state.sp := by rw [sB_eq]
    have hsB_x0 : sB.readReg64 (.gpr 0#5) = addr a.state := by
      rw [sB_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hX0
    have hsB_x1 : sB.readReg64 (.gpr 1#5) = addr a.withdrawals := by
      rw [sB_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hX1
    have hsB_x4 : sB.readReg64 (.gpr 4#5) = vCntVal := by
      rw [sB_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 4#5 _
    have hsB_x30 : sB.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [sB_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 4#5)]
    have hsB_oth : ∀ k, 18 ≤ k → k ≤ 29 → sB.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (4#5 : BitVec 5).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [sB_eq]; dsimp only [argReg, Arm64.State.readReg64]; simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk4]
    obtain ⟨tEvs, f, hWalkT, hTLen, hTX0, hTMem, hTRet, hTSp, hTRd, hTWr, hTCalls⟩ :=
      shared_tail_exec e m a hprog htext hmkEv hloaded hadm hSFit hWFit hCntPos hWmax hNoOvFull hNoOvSweep
        sB 1 (by simp [hPre]) hsB_run (by rw [sB_eq]) hsB_mem hsB_sp hsB_x0 hsB_x1 hsB_x4 hsB_x30 hsB_oth
    let ev0 := e.mkEvent in0 e.state
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
      simp [ev0, hmkEv, mkEv, dataAccesses, hEa0, callTarget]
    obtain ⟨allEvs, hallEvs⟩ : ∃ allEvs, allEvs = [ev0] ++ tEvs := ⟨_, rfl⟩
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
      rw [hallEvs]
      refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hsB]; exact hWalkT
    have hRds : (project e f allEvs).reads =
        (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change dataBytes e false allEvs = _
      rw [hallEvs, dataBytes_append, hTRd]
      have hpfxR : dataBytes e false [ev0] =
          ((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
        simp [dataBytes, hev0]; rfl
      rw [hpfxR, ← List.filter_append]
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · simp only [hFull, ↓reduceIte, List.append_assoc]
      · simp only [hFull, ↓reduceIte, List.append_assoc]
    have hWrs : (project e f allEvs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e true allEvs = _
      rw [hallEvs, dataBytes_append, hTWr]
      have hpfxW : dataBytes e true [ev0] = [] := by simp [dataBytes, hev0]
      rw [hpfxW, List.nil_append]
    have hCls : (project e f allEvs).calls = [] := by
      change calls e allEvs = _
      rw [hallEvs, calls_append, hTCalls, List.append_nil]
      simp [calls, hev0]
    have hStkLe : (project e f allEvs).stack ≤ spec.stackBound .arm64 m a := by
      change stackUse e allEvs ≤ 0
      apply stackUse_le_of_all
      intro ev hev
      change (e.state.sp - ev.low).toNat ≤ 0
      have hev_sp : ev.low = e.state.sp := by
        rw [hallEvs] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | hev
        · rw [hev0]
        · exact hTSp ev hev
      rw [hev_sp]; simp
    have hStp : (project e f allEvs).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          (match a.preset with | .mainnet => 19 | .minimal => 15)
        else
          (match a.preset with | .mainnet => 18 | .minimal => 12)) := by
      change allEvs.length = _
      rw [hallEvs]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hPre] at hTLen ⊢
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload .minimal
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull)] at hTLen ⊢; simp only [hTLen]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull)] at hTLen ⊢; simp only [hTLen]
    have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f allEvs) :=
      guarantees_of_summary e m a hadm hSFit hCntPos hWFit hNoOvFull hNoOvSweep f allEvs
        hTX0 hTMem hRds hWrs hCls hStkLe hStp
    refine ⟨f, allEvs, hWalk, hGuar, hTRet, ?_, ?_, ?_, rfl, ?_⟩
    · rw [← hPre]; exact hRds
    · rw [← hPre]; exact hWrs
    · exact hCls
    · rw [← hPre]; exact hStp

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvMatch⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hvMatch
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hv1⟩
    ⟨⟨hfix2, hadm2⟩, hv2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', evs₁', hw₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hv1
  obtain ⟨f₂', evs₂', hw₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hv2
  rcases hex1 with ⟨evs₁, hw₁, hproj₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
  have hcnt_eq : listCount m₁ a.withdrawals = listCount m₂ a.withdrawals := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_count a m₁ hent1.2.2.2.2.2.2.1 j hj
    have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
      addr_add_nat _ j (by have := fits_count a m₁ hent1.2.2.2.2.2.2.1; unfold Fits at this; omega)
    rw [← hadd]
    exact hnonsec _ (Or.inr hw) (fun hsec => False.elim hsec)
  have hpf : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [hproj₁, hproj₂]
  refine ⟨hrds₁.trans (by rw [hcnt_eq, hpf]; exact hrds₂.symm),
    hwrs₁.trans (by rw [hpf]; exact hwrs₂.symm),
    hcls₁.trans hcls₂.symm,
    heff₁.trans heff₂.symm,
    hstp₁.trans (by rw [hcnt_eq]; exact hstp₂.symm)⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, .capella, 0x100000, 0x400000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words2.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if p = addr (a.state + validatorsCountOffset .minimal) then
          some (some Perm.rw, 1#8)
        else if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal .capella then
          some (some Perm.rw, 0#8)
        else if 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 24 then
          some (some Perm.ro, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    ((Arm64.RegFile.empty.write 0#5 0x100000#64).write 1#5 0x400000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words2.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 72 := by decide
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi72 : i < 72 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      change (base + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub]; change 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + prog.code.length; omega
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [hsub]; change 0x1000 + i - 0x1000 = i; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      simp only [hcond, and_self, ↓reduceDIte, hidx]
      rfl
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have hcell_state (p : Lantern.Reference.Address)
      (hp : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal .capella) :
      mem.cells p = some (some Perm.rw, if p = addr (a.state + validatorsCountOffset .minimal) then 1#8 else 0#8) := by
    have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
      rw [hlen]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 72); omega
    dsimp only [mem]
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases hvc : p = addr (a.state + validatorsCountOffset .minimal)
    · simp only [hvc, ↓reduceIte]
    · simp only [hvc, hp, and_self, ↓reduceIte]
  have hvc1 : validatorsCount (fun p => mem.read8 p) a = 1 := by
    have hread0 : mem.read8 (addr (0x100000 + validatorsCountOffset .minimal)) = 1#8 := by
      have hp : 0x100000 ≤ (addr (0x100000 + validatorsCountOffset .minimal)).toNat ∧
          (addr (0x100000 + validatorsCountOffset .minimal)).toNat < 0x100000 + beaconStateMinBytes .minimal .capella := by
        rw [show validatorsCountOffset .minimal = 0x1130 from rfl,
          show beaconStateMinBytes .minimal .capella = 10360 from by decide]
        decide
      have hc := hcell_state _ hp
      dsimp only [a] at hc
      simp only [↓reduceIte] at hc
      dsimp only [Arm64.Memory.read8]; rw [hc]
    have hread_rest : ∀ j, 1 ≤ j → j < 8 → mem.read8 (addr (0x100000 + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj1 hj8
      have hnat : (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat =
          0x100000 + 0x1130 + j := by
        rw [show validatorsCountOffset .minimal = 0x1130 from rfl]
        change (BitVec.ofNat 64 (0x100000 + 0x1130 + j)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hp : 0x100000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧
          (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x100000 + beaconStateMinBytes .minimal .capella := by
        rw [hnat, show beaconStateMinBytes .minimal .capella = 10360 from by decide]; omega
      have hne : addr (0x100000 + validatorsCountOffset .minimal + j) ≠ addr (a.state + validatorsCountOffset .minimal) := by
        intro h
        have ht := congrArg BitVec.toNat h
        rw [hnat] at ht
        have hnat0 : (addr (a.state + validatorsCountOffset .minimal)).toNat = 0x100000 + 0x1130 := by
          dsimp only [a]; rw [show validatorsCountOffset .minimal = 0x1130 from rfl]; decide
        rw [hnat0] at ht; omega
      have hc := hcell_state _ hp
      simp only [hne, ↓reduceIte] at hc
      dsimp only [Arm64.Memory.read8]; rw [hc]
    unfold validatorsCount u64At
    dsimp only [a]
    simp only [readLE, byteAt]
    rw [hread0, hread_rest 1 (by omega) (by omega), hread_rest 2 (by omega) (by omega),
      hread_rest 3 (by omega) (by omega), hread_rest 4 (by omega) (by omega),
      hread_rest 5 (by omega) (by omega), hread_rest 6 (by omega) (by omega),
      hread_rest 7 (by omega) (by omega)]
    decide
  have hcnt0 : listCount (fun p => mem.read8 p) a.withdrawals = 0 := by
    have hb : ∀ j < 8, mem.read8 (addr (0x400000 + 16 + j)) = 0#8 := fun j hj => by
      have hnat : (addr (0x400000 + 16 + j)).toNat = 0x400000 + 16 + j := by
        change (BitVec.ofNat 64 (0x400000 + 16 + j)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1 : ¬(base.toNat ≤ (addr (0x400000 + 16 + j)).toNat ∧
          (addr (0x400000 + 16 + j)).toNat < base.toNat + prog.code.length) := by
        rw [hlen, hnat, show base.toNat = 4096 from rfl]; omega
      have h2 : addr (0x400000 + 16 + j) ≠ addr (a.state + validatorsCountOffset .minimal) := by
        intro h; have ht := congrArg BitVec.toNat h
        rw [hnat] at ht
        have hnat0 : (addr (a.state + validatorsCountOffset .minimal)).toNat = 0x100000 + 0x1130 := by
          dsimp only [a]; rw [show validatorsCountOffset .minimal = 0x1130 from rfl]; decide
        rw [hnat0] at ht; omega
      have h3 : ¬(0x100000 ≤ (addr (0x400000 + 16 + j)).toNat ∧
          (addr (0x400000 + 16 + j)).toNat < 0x100000 + beaconStateMinBytes .minimal .capella) := by
        rw [hnat, show beaconStateMinBytes .minimal .capella = 10360 from by decide]; omega
      have h4 : 0x400000 ≤ (addr (0x400000 + 16 + j)).toNat ∧
          (addr (0x400000 + 16 + j)).toNat < 0x400000 + 24 := by
        rw [hnat]; omega
      have hcell : mem.cells (addr (0x400000 + 16 + j)) = some (some Perm.ro, 0#8) := by
        dsimp only [mem]
        rw [dite_eq_right_of_eq_false (eq_false h1)]
        simp only [h2, h3, h4, ↓reduceIte, and_self]
      dsimp only [Arm64.Memory.read8]; rw [hcell]
    unfold listCount u64At
    dsimp only [a]
    simp only [readLE, byteAt]
    rw [show mem.read8 (addr (0x400000 + 16)) = 0#8 from by simpa using hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    decide
  have hcur0 : nextValidatorIndex (fun p => mem.read8 p) a = 0 := by
    have hb : ∀ j < 8, mem.read8 (addr (0x100000 + nextWithdrawalValidatorIndexOffset .minimal .capella + j)) = 0#8 := fun j hj => by
      have hnat : (addr (0x100000 + nextWithdrawalValidatorIndexOffset .minimal .capella + j)).toNat =
          0x100000 + 0x2870 + j := by
        rw [show nextWithdrawalValidatorIndexOffset .minimal .capella = 0x2870 from rfl]
        change (BitVec.ofNat 64 (0x100000 + 0x2870 + j)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hp : 0x100000 ≤ (addr (0x100000 + nextWithdrawalValidatorIndexOffset .minimal .capella + j)).toNat ∧
          (addr (0x100000 + nextWithdrawalValidatorIndexOffset .minimal .capella + j)).toNat <
            0x100000 + beaconStateMinBytes .minimal .capella := by
        rw [hnat, show beaconStateMinBytes .minimal .capella = 10360 from by decide]; omega
      have hne : addr (0x100000 + nextWithdrawalValidatorIndexOffset .minimal .capella + j) ≠
          addr (a.state + validatorsCountOffset .minimal) := by
        intro h; have ht := congrArg BitVec.toNat h
        rw [hnat] at ht
        have hnat0 : (addr (a.state + validatorsCountOffset .minimal)).toNat = 0x100000 + 0x1130 := by
          dsimp only [a]; rw [show validatorsCountOffset .minimal = 0x1130 from rfl]; decide
        rw [hnat0] at ht; omega
      have hc := hcell_state _ hp
      simp only [hne, ↓reduceIte] at hc
      dsimp only [Arm64.Memory.read8]; rw [hc]
    unfold nextValidatorIndex u64At
    dsimp only [a]
    simp only [readLE, byteAt]
    rw [show mem.read8 (addr (0x100000 + nextWithdrawalValidatorIndexOffset .minimal .capella)) = 0#8 from by simpa using hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    decide
  have hv : ⟨none, .minimal, some .capella, 2⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .capella, 2⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨rfl, by decide, by unfold Fits a beaconStateMinBytes nextWithdrawalValidatorIndexOffset; decide,
     by rw [hvc1]; decide, by decide, by rw [hcnt0]; decide,
     by unfold Fits withdrawalsBytes a; rw [hcnt0]; decide,
     Or.inl (by unfold a beaconStateMinBytes nextWithdrawalValidatorIndexOffset; decide),
     fun h => by rw [hcnt0] at h; simp [maxWithdrawalsPerPayload] at h,
     fun _ => by change nextValidatorIndex (fun p => mem.read8 p) a + maxValidatorsPerWithdrawalsSweep .minimal < 2 ^ 64
                 rw [hcur0]; decide⟩,
    ⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, rfl, himg⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 72 from by decide]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := by simpa [argsList, UpdateNextWithdrawalValidatorIndex.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, UpdateNextWithdrawalValidatorIndex.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, UpdateNextWithdrawalValidatorIndex.argsList, a,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      dataApart := fun p hp hw => by
        change Within a.state (beaconStateMinBytes .minimal .capella) p at hp
        change Within 0x1000 72 p at hw
        dsimp only [a] at hp
        unfold Within at hp hw
        rw [show beaconStateMinBytes .minimal .capella = 10360 from by decide] at hp
        omega
      stackPerm := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      readPerm := fun p hw => by
        unfold spec UpdateNextWithdrawalValidatorIndex.spec Contract.Spec.readable readable at hw
        dsimp only [a] at hw
        rcases hw with hw | hw
        · unfold Within at hw
          have hc := hcell_state p hw
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hc]; by_cases hvc : p = addr (a.state + validatorsCountOffset .minimal) <;>
            simp <;> decide
        · rw [withdrawalsBytes, hcnt0] at hw
          unfold Within withdrawalStride at hw
          have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 72); omega
          have h2 : p ≠ addr (a.state + validatorsCountOffset .minimal) := by
            intro h; have ht := congrArg BitVec.toNat h
            have hnat0 : (addr (a.state + validatorsCountOffset .minimal)).toNat =
                0x100000 + validatorsCountOffset .minimal := by
              dsimp only [a]; unfold validatorsCountOffset; decide
            rw [hnat0] at ht
            have : validatorsCountOffset .minimal < 0x100000 := by unfold validatorsCountOffset; decide
            omega
          have h3 : ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal .capella) := by
            rw [show beaconStateMinBytes .minimal .capella = 10360 from by decide]; omega
          have h4 : 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 24 := by omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            rw [dite_eq_right_of_eq_false (eq_false h1)]
            simp only [h2, h3, h4, ↓reduceIte, and_self]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide

      writePerm := fun p hp => by
        unfold spec UpdateNextWithdrawalValidatorIndex.spec Contract.Spec.writable writable at hp
        dsimp only [a] at hp
        unfold Within at hp
        have hc := hcell_state p hp
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hc]; by_cases hvc : p = addr (a.state + validatorsCountOffset .minimal)
        · simp; decide
        · simp; decide }

end Lantern.ARM64.lantern_update_next_withdrawal_validator_index
