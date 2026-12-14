import LanternReference.GetPendingBalanceToWithdraw
import LanternModels.ARM64.lantern_get_pending_balance_to_withdrawImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_pending_balance_to_withdraw` (`fork` object, `electra..gloas` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw
open Lantern.Reference
open Lantern.Reference.GetPendingBalanceToWithdraw
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetPendingBalanceToWithdraw.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetPendingBalanceToWithdraw.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  13 + 10 * partCount m a

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .electra, _⟩ => words0
  | ⟨none, .mainnet, some .fulu, _⟩ => words0
  | ⟨none, .mainnet, some .gloas, _⟩ => words1
  | ⟨none, .minimal, some .electra, _⟩ => words2
  | ⟨none, .minimal, some .fulu, _⟩ => words2
  | ⟨none, .minimal, some .gloas, _⟩ => words3
  | _ => words0

def forkPresetWords : Preset → Fork → Array (BitVec 32)
  | .mainnet, .gloas => words1
  | .mainnet, _ => words0
  | .minimal, .gloas => words3
  | .minimal, _ => words2

private theorem forkPresetWords_size (p : Preset) (fk : Fork) :
    (forkPresetWords p fk).size = match p with | .mainnet => 24 | .minimal => 20 := by
  cases p <;> cases fk <;> decide

private theorem relocs_empty :
    relocations0 = [] ∧ relocations1 = [] ∧ relocations2 = [] ∧ relocations3 = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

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

private theorem variantWords_eq_forkPresetWords {v : Variant} (hv : v ∈ variants)
    {p : Preset} {fk : Fork} (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantWords v = forkPresetWords p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> · subst hp; cases hfk; rfl

/-! ### Decoded Machine Instructions -/

private def offLo : Fork → BitVec 16
  | .gloas => 0xc2d8#16
  | _ => 0xc2c8#16

private def cntLo : Fork → BitVec 16
  | .gloas => 0xc2e0#16
  | _ => 0xc2d0#16

private def offMin : Fork → BitVec 64
  | .gloas => 0x28d8#64
  | _ => 0x28c8#64

private def cntMin : Fork → BitVec 64
  | .gloas => 0x28e0#64
  | _ => 0x28d0#64

@[reducible] private def iLdrValIdx  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0
@[reducible] private def iMovZeroAcc : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0

-- Mainnet prologue instructions
@[reducible] private def imMovzOff (fk : Fork) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) (offLo fk) 0
@[reducible] private def imMovk                : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrOff              : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt (fk : Fork) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) (cntLo fk) 0
@[reducible] private def imLdrCnt              : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal prologue instructions
@[reducible] private def inLdrOff (fk : Fork) : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) (offMin fk))
@[reducible] private def inLdrCnt (fk : Fork) : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) (cntMin fk))

-- Shared loop and tail instructions
@[reducible] private def iCbzExit     : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x28#64
@[reducible] private def iLdrEntryIdx : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.Offset (.gpr 4#5) 0#64)
@[reducible] private def iCmpIdx      : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 3#5) .LSL 0
@[reducible] private def iBneNext     : Arm64.Instr := .bCond .NE 0x10#64
@[reducible] private def iLdrAmt      : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.Offset (.gpr 4#5) 8#64)
@[reducible] private def iAddsAcc     : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 6#5) (.gpr 6#5) (.gpr 7#5) .LSL 0
@[reducible] private def iBhsOvfl     : Arm64.Instr := .bCond .CS 0x1c#64
@[reducible] private def iAddPtr      : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x018#12 false
@[reducible] private def iSubCnt      : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 0x001#12 false
@[reducible] private def iLoopB       : Arm64.Instr := .b 0xffffffffffffffdc#64
@[reducible] private def iStrOut      : Arm64.Instr := .str .X64 (.gpr 6#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iRetMov0     : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet         : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def iRetMov4     : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
@[reducible] private def iRetOvfl     : Arm64.Instr := .ret (.gpr 30#5)

private def loopBase : Preset → Nat
  | .mainnet => 9
  | .minimal => 5

-- Mainnet decodes
private theorem dec_m0 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[0]'(by cases fk <;> decide)) = some iLdrValIdx := by cases fk <;> decide
private theorem dec_m1 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[1]'(by cases fk <;> decide)) = some (imMovzOff fk) := by cases fk <;> decide
private theorem dec_m2 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[2]'(by cases fk <;> decide)) = some imMovk := by cases fk <;> decide
private theorem dec_m3 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[3]'(by cases fk <;> decide)) = some imLdrOff := by cases fk <;> decide
private theorem dec_m4 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[4]'(by cases fk <;> decide)) = some (imMovzCnt fk) := by cases fk <;> decide
private theorem dec_m5 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[5]'(by cases fk <;> decide)) = some imMovk := by cases fk <;> decide
private theorem dec_m6 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[6]'(by cases fk <;> decide)) = some imLdrCnt := by cases fk <;> decide
private theorem dec_m7 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[7]'(by cases fk <;> decide)) = some iAddBase := by cases fk <;> decide
private theorem dec_m8 (fk : Fork) : Arm64.decode ((forkPresetWords .mainnet fk)[8]'(by cases fk <;> decide)) = some iMovZeroAcc := by cases fk <;> decide

-- Minimal decodes
private theorem dec_n0 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[0]'(by cases fk <;> decide)) = some iLdrValIdx := by cases fk <;> decide
private theorem dec_n1 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[1]'(by cases fk <;> decide)) = some (inLdrOff fk) := by cases fk <;> decide
private theorem dec_n2 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[2]'(by cases fk <;> decide)) = some (inLdrCnt fk) := by cases fk <;> decide
private theorem dec_n3 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[3]'(by cases fk <;> decide)) = some iAddBase := by cases fk <;> decide
private theorem dec_n4 (fk : Fork) : Arm64.decode ((forkPresetWords .minimal fk)[4]'(by cases fk <;> decide)) = some iMovZeroAcc := by cases fk <;> decide

-- Shared loop/tail decodes parameterized by preset and fork
private theorem dec_lt0  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 0]'(by cases p <;> cases fk <;> decide))  = some iCbzExit     := by cases p <;> cases fk <;> decide
private theorem dec_lt1  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 1]'(by cases p <;> cases fk <;> decide))  = some iLdrEntryIdx := by cases p <;> cases fk <;> decide
private theorem dec_lt2  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 2]'(by cases p <;> cases fk <;> decide))  = some iCmpIdx      := by cases p <;> cases fk <;> decide
private theorem dec_lt3  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 3]'(by cases p <;> cases fk <;> decide))  = some iBneNext     := by cases p <;> cases fk <;> decide
private theorem dec_lt4  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 4]'(by cases p <;> cases fk <;> decide))  = some iLdrAmt      := by cases p <;> cases fk <;> decide
private theorem dec_lt5  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 5]'(by cases p <;> cases fk <;> decide))  = some iAddsAcc     := by cases p <;> cases fk <;> decide
private theorem dec_lt6  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 6]'(by cases p <;> cases fk <;> decide))  = some iBhsOvfl     := by cases p <;> cases fk <;> decide
private theorem dec_lt7  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 7]'(by cases p <;> cases fk <;> decide))  = some iAddPtr      := by cases p <;> cases fk <;> decide
private theorem dec_lt8  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 8]'(by cases p <;> cases fk <;> decide))  = some iSubCnt      := by cases p <;> cases fk <;> decide
private theorem dec_lt9  (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 9]'(by cases p <;> cases fk <;> decide))  = some iLoopB       := by cases p <;> cases fk <;> decide
private theorem dec_lt10 (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 10]'(by cases p <;> cases fk <;> decide)) = some iStrOut      := by cases p <;> cases fk <;> decide
private theorem dec_lt11 (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 11]'(by cases p <;> cases fk <;> decide)) = some iRetMov0     := by cases p <;> cases fk <;> decide
private theorem dec_lt12 (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 12]'(by cases p <;> cases fk <;> decide)) = some iRet         := by cases p <;> cases fk <;> decide
private theorem dec_lt13 (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 13]'(by cases p <;> cases fk <;> decide)) = some iRetMov4     := by cases p <;> cases fk <;> decide
private theorem dec_lt14 (p : Preset) (fk : Fork) : Arm64.decode ((forkPresetWords p fk)[loopBase p + 14]'(by cases p <;> cases fk <;> decide)) = some iRetOvfl     := by cases p <;> cases fk <;> decide

/-! ### Bitvector, Arithmetic & Memory Helpers -/

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem readReg64_gpr_ne {s : Arm64.State} {i j : BitVec 5} (hi : i ≠ 31#5) (hj : j ≠ 31#5)
    (hne : i ≠ j) (v : BitVec 64) :
    (s.writeReg64 (.gpr j) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi, hj, regFile_read_write_ne _ _ hne]

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem pc_jump (base : BitVec 64) (k off : Nat) :
    base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * off) =
      base + BitVec.ofNat 64 (4 * (k + off)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem pc_back_jump (base : BitVec 64) (lb : Nat) :
    base + BitVec.ofNat 64 (4 * (lb + 9)) + 0xffffffffffffffdc#64 =
      base + BitVec.ofNat 64 (4 * lb) := by
  have hneg : (0xffffffffffffffdc#64 : BitVec 64) = -(36#64) := by decide
  have hsum : BitVec.ofNat 64 (4 * (lb + 9)) = BitVec.ofNat 64 (4 * lb) + 36#64 := by
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hzero : (36#64 : BitVec 64) + -(36#64) = 0#64 := by decide
  rw [BitVec.add_assoc, hneg, hsum, BitVec.add_assoc (BitVec.ofNat 64 (4 * lb)) 36#64 (-(36#64)),
    hzero, BitVec.add_zero]

private theorem read64_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetPendingBalanceToWithdraw.u64At_lt m a)]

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
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub')
      simp only [readLE, byteAt, h0]
      rw [show a + off + 1 = a + (off + 1) from by omega, hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem canRead8_of_within (m : Arm64.Memory) (base off : Nat)
    (h : ∀ p, Within base off p → m.canRead p 1 = true)
    (a : Nat) (hfit : Fits a 8) (hw : ∀ j < 8, Within base off (addr (a + j))) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  exact h _ (hw j hj)

private theorem canWrite8_of_within (m : Arm64.Memory) (a : Nat)
    (h : ∀ p, Within a 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (hfit : Fits a 8) (hw : ∀ j < 8, Within a 8 (addr (a + j))) :
    m.canWrite (addr a) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  exact (h _ (hw j hj)).2

private theorem testBit_add_shift16 (lo hi i : Nat) (hlo : lo < 2 ^ 16) :
    (hi * 65536 + lo).testBit i = (if i < 16 then lo.testBit i else hi.testBit (i - 16)) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi16 : i < 16
  · simp only [hi16, ↓reduceIte]
    have hpow : 65536 = 2 ^ i * 2 ^ (16 - i) := by
      rw [← Nat.pow_add, show i + (16 - i) = 16 by omega]
    have h2 : 2 ^ (16 - i) = 2 * 2 ^ (16 - i - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hand1 : ∀ a b, 1 &&& (a + 2 * b) = 1 &&& a := by
      intro a b; apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k => simp
    rw [hpow, Nat.mul_left_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), h2,
      Nat.mul_left_comm hi 2 (2 ^ (16 - i - 1)), hand1]
  · simp only [hi16, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by
      rw [← Nat.pow_add, show 16 + (i - 16) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, show hi * 65536 + lo = lo + 2 ^ 16 * hi by omega,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem movk16_pack (lo hi : BitVec 16) :
    (((lo.setWidth 64) &&& ~~~(0xffff#64 <<< 16)) ||| ((hi.setWidth 64) <<< 16)) =
      BitVec.ofNat 64 (hi.toNat * 65536 + lo.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hlo : lo.toNat < 65536 := lo.isLt
  have hhi : hi.toNat < 65536 := hi.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_not]
  have hm1 : lo.toNat % 2 ^ 64 = lo.toNat := by omega
  have hm2 : hi.toNat % 2 ^ 64 = hi.toNat := by omega
  rw [hm1, hm2]
  have hmask : 2 ^ 64 - 1 - ((65535 : Nat) <<< 16 % 2 ^ 64) = 0xffffffff0000ffff := by decide
  change (lo.toNat &&& (2 ^ 64 - 1 - ((0xffff#64 : BitVec 64).toNat <<< 16 % 2 ^ 64))) |||
      (hi.toNat <<< 16 % 2 ^ 64) = (hi.toNat * 65536 + lo.toNat) % 2 ^ 64
  have h0xffff : (0xffff#64 : BitVec 64).toNat = 65535 := rfl
  rw [h0xffff, hmask]
  have hsh : hi.toNat <<< 16 % 2 ^ 64 = hi.toNat * 65536 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [hsh]
  have hand : lo.toNat &&& 0xffffffff0000ffff = lo.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi16 : i < 16
    · have ht : Nat.testBit 0xffffffff0000ffff i = true := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [ht, Bool.and_true]
    · have hl0 : lo.toNat.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have hp : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hl0, Bool.false_and]
  rw [hand]
  have hor : lo.toNat ||| hi.toNat * 65536 = hi.toNat * 65536 + lo.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, testBit_add_shift16 lo.toNat hi.toNat i hlo,
      ← Nat.add_zero (hi.toNat * 65536), testBit_add_shift16 0 hi.toNat i (by decide)]
    by_cases hi16 : i < 16
    · simp [hi16]
    · have hl0 : lo.toNat.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have hp : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hi16, hl0]
  rw [hor, Nat.mod_eq_of_lt (by omega)]

private theorem subs_z_iff (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h1 : (AddWithCarry64 x (~~~y) true).1 = x - y := by
    unfold AddWithCarry64; dsimp only
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
    simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, hnot,
      show (1#65 : BitVec 65).toNat = 1 from rfl]
    omega
  have h2 : (AddWithCarry64 x (~~~y) true).2.z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [h2, h1]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [← BitVec.sub_add_cancel x y, h, BitVec.zero_add], fun h => by rw [h, BitVec.sub_self]⟩

private theorem addWithCarry64_sub1_res (x : BitVec 64) :
    (AddWithCarry64 x (~~~1#64) true).1 = x - 1#64 := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~1#64 : BitVec 64).toNat = 2 ^ 64 - 2 := rfl
  simp only [ite_true, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, hnot,
    show (1#65 : BitVec 65).toNat = 1 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

private theorem pending_off_pack (fk : Fork) :
    (0x0029#16 : BitVec 16).toNat * 65536 + (offLo fk).toNat =
      pendingPartialWithdrawalsOffset .mainnet fk := by
  cases fk <;> decide

private theorem pending_cnt_pack (fk : Fork) :
    (0x0029#16 : BitVec 16).toNat * 65536 + (cntLo fk).toNat =
      pendingPartialWithdrawalsCountOffset .mainnet fk := by
  cases fk <;> decide

private theorem pending_off_min (fk : Fork) :
    offMin fk = BitVec.ofNat 64 (pendingPartialWithdrawalsOffset .minimal fk) := by
  cases fk <;> decide

private theorem pending_cnt_min (fk : Fork) :
    cntMin fk = BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset .minimal fk) := by
  cases fk <;> decide

private theorem pending_off_fits (p : Preset) (fk : Fork) :
    pendingPartialWithdrawalsOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem pending_cnt_fits (p : Preset) (fk : Fork) :
    pendingPartialWithdrawalsCountOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset a.fork) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx : Nat} (hidx : idx < partCount m a)
    (off : Nat) (hoff : off + 8 ≤ withdrawalMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
      (addr (withdrawalAddr m a idx + off + j)) := by
  unfold Fits at hfit
  unfold withdrawalAddr withdrawalMemBytes at *
  have hmul : 24 * (idx + 1) ≤ 24 * partCount m a := Nat.mul_le_mul_left 24 hidx
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hlt : a.state + partOffset m a + 24 * idx + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem fits_of_sub {base len off sub : Nat} (hfit : Fits base len) (hle : off + sub ≤ len) :
    Fits (base + off) sub := by
  unfold Fits at hfit ⊢; omega

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

/-! ### DWalk & Trace Helpers -/

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest)

private theorem calls_append (e : Contract.Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp [calls, List.filterMap_append]

private theorem stackUse_append (e : Contract.Env) (l1 l2 : List Event)
    (h1 : stackUse e l1 = 0) : stackUse e (l1 ++ l2) = stackUse e l2 := by
  simp only [stackUse, List.map_append, List.foldl_append]
  change (List.map (fun ev => (e.state.sp - ev.low).toNat) l2).foldl max (stackUse e l1) = _
  rw [h1]

private theorem fetch_at (e : Env) (p : Preset) (fk : Fork) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords p fk).toList)
    (hload : e.prog.CodeLoaded mem) (k : Nat) (hk : k < (forkPresetWords p fk).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((forkPresetWords p fk)[k]'hk) := by
  rw [himg]
  exact fetch_word_at e.base (forkPresetWords p fk) mem (himg ▸ hload) ⟨k, hk⟩

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {base : BitVec 64} {mem : Arm64.Memory}
    {len : Nat} (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = len)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat len p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within
    have hlen_lt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlen_lt]
    rw [hlen] at hi
    exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp],
    isLazyFree_write64_false _ _ _ _ hl⟩

/-! ### Opaque Per-Instruction Step Lemmas -/

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s =
      (s.writeReg64 (.gpr rd) (imm.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, BitVec.shiftLeft_zero]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk16 (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s
    let oldVal := s.readReg64 (.gpr rd)
    let newVal := (oldVal &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = newVal ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5)
    (ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_adds_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat) ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd)
          (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Bool.false_eq_true, ite_false, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk => ?_⟩
  · change (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2.c = _
    exact addWithCarry64_false_c _ _
  · change (s.writeReg64 (.gpr rd)
      (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).1).readReg64 (.gpr rd) = _
    rw [writeReg64_readReg64_same _ _ hrd _, addWithCarry64_false_res]
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, BitVec.zeroExtend, addWithCarry64_false_res,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_sub_imm1 (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) 1#12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) 1#12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - 1#64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend, Arm64.State.readReg, Arm64.State.writeReg,
      show (1#12 : BitVec 12).setWidth 64 = 1#64 from rfl, addWithCarry64_sub1_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cmp_subs (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = s.readReg64 (.gpr rm)) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact subs_z_iff _ _

private theorem step_bcond_ne (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .NE off) s
    s'.pc = (if !s.pstate.z then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hne : (!s.pstate.z) = true
  · have heq : prog.evalInst (.bCond .NE off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hne]
    rw [heq]; simp only [hne, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hnef : (!s.pstate.z) = false := Bool.eq_false_iff.mpr hne
    have heq : prog.evalInst (.bCond .NE off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hnef]
    rw [heq]; simp only [hnef, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_cs (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hcf]
    rw [heq]; simp only [hcf, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Expected Trace Accesses & Step Counts -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    let accIdx : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), 8⟩
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      let accAmt : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩
      [accIdx, accAmt] ++ loopAccesses m a (idx + 1) rem
    else
      [accIdx] ++ loopAccesses m a (idx + 1) rem

private def loopAccessesAcc (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let accIdx : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), 8⟩
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      let accAmt : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩
      if acc + entryAmount m a idx < 2 ^ 64 then
        [accIdx, accAmt] ++ loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem
      else
        [accIdx, accAmt]
    else
      [accIdx] ++ loopAccessesAcc m a acc (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr a.validatorIndex, 8⟩,
   ⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩,
   ⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩] ++
    loopAccessesAcc m a 0 0 (partCount m a) ++
    match loopOutcome m a 0 0 (partCount m a) with
    | some _ => [⟨true, addr a.out, 8⟩]
    | none => []

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | acc, idx, rem + 1 =>
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      if acc + entryAmount m a idx < 2 ^ 64 then
        10 + loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem
      else
        7
    else
      7 + loopSteps m a acc (idx + 1) rem

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      loopSteps m a acc idx rem ≤
        match loopOutcome m a acc idx rem with
        | some _ => 1 + 10 * rem
        | none => 10 * rem
  | 0, acc, _ => by simp [loopSteps, loopOutcome]
  | rem + 1, acc, idx => by
    simp only [loopSteps, loopOutcome]
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte]
        have ih := loopSteps_le m a rem (acc + entryAmount m a idx) (idx + 1)
        cases hres : loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
        | some _ =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + (1 + 10 * rem) = 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
        | none =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + 10 * rem = 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
      · simp only [hstep, ↓reduceIte]
        rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [hmatch, ↓reduceIte]
      have ih := loopSteps_le m a rem acc (idx + 1)
      cases hres : loopOutcome m a acc (idx + 1) rem with
      | some _ =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h7 : 7 + (1 + 10 * rem) ≤ 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 7) h7
      | none =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h7 : 7 + 10 * rem ≤ 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 7) h7

private theorem loopAccessesAcc_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx accd, accd ∈ loopAccessesAcc m a acc idx rem → accd.write = false
  | 0, _, _, _, h => by simp [loopAccessesAcc] at h
  | rem + 1, acc, idx, accd, h => by
    simp only [loopAccessesAcc] at h
    by_cases hm : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | hrest
        · rfl
        · rfl
        · exact loopAccessesAcc_writes_empty m a rem _ _ accd hrest
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hrest
      · rfl
      · exact loopAccessesAcc_writes_empty m a rem acc (idx + 1) accd hrest

private theorem loopAccessesAcc_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx accd, idx + rem = partCount m a →
      Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) →
      accd ∈ loopAccessesAcc m a acc idx rem →
      ∀ p ∈ accd.addresses, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p
  | 0, _, _, _, _, _, h, _, _ => by simp [loopAccessesAcc] at h
  | rem + 1, acc, idx, accd, hsum, hfit, h, p, hp => by
    have hidx : idx < partCount m a := by omega
    simp only [loopAccessesAcc] at h
    by_cases hm : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) j (by
            unfold Fits at hfit; unfold withdrawalAddr withdrawalMemBytes withdrawalValidatorIndexOffset at *
            have hmul : 24 * (idx + 1) ≤ 24 * partCount m a := Nat.mul_le_mul_left 24 hidx
            omega)]
          exact within_withdrawal_field m a hfit hidx withdrawalValidatorIndexOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat (withdrawalAddr m a idx + withdrawalAmountOffset) j (by
            unfold Fits at hfit; unfold withdrawalAddr withdrawalMemBytes withdrawalAmountOffset at *
            have hmul : 24 * (idx + 1) ≤ 24 * partCount m a := Nat.mul_le_mul_left 24 hidx
            omega)]
          exact within_withdrawal_field m a hfit hidx withdrawalAmountOffset (by decide) j hj
        · exact loopAccessesAcc_reads_subset m a rem _ (idx + 1) accd (by omega) hfit hrest p hp
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) j (by
            unfold Fits at hfit; unfold withdrawalAddr withdrawalMemBytes withdrawalValidatorIndexOffset at *
            have hmul : 24 * (idx + 1) ≤ 24 * partCount m a := Nat.mul_le_mul_left 24 hidx
            omega)]
          exact within_withdrawal_field m a hfit hidx withdrawalValidatorIndexOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat (withdrawalAddr m a idx + withdrawalAmountOffset) j (by
            unfold Fits at hfit; unfold withdrawalAddr withdrawalMemBytes withdrawalAmountOffset at *
            have hmul : 24 * (idx + 1) ≤ 24 * partCount m a := Nat.mul_le_mul_left 24 hidx
            omega)]
          exact within_withdrawal_field m a hfit hidx withdrawalAmountOffset (by decide) j hj
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [addr_add_nat (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) j (by
          unfold Fits at hfit; unfold withdrawalAddr withdrawalMemBytes withdrawalValidatorIndexOffset at *
          have hmul : 24 * (idx + 1) ≤ 24 * partCount m a := Nat.mul_le_mul_left 24 hidx
          omega)]
        exact within_withdrawal_field m a hfit hidx withdrawalValidatorIndexOffset (by decide) j hj
      · exact loopAccessesAcc_reads_subset m a rem acc (idx + 1) accd (by omega) hfit hrest p hp

/-! ### Tail & Loop Execution -/

private theorem tail_ok_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (htb : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hmk : e.mkEvent = mkEv)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (resVal : Nat) (_hres_lt : resVal < 2 ^ 64)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 resVal)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩] ∧
      evs.length = 3 ∧
      calls e evs = [] ∧
      stackUse e evs = 0 := by
  -- +10: str x6, [x2]
  have hea10 : s.readReg64 (.gpr 2#5) + 0#64 = addr a.out := by rw [hx2, BitVec.add_zero]
  have hf10 : e.prog.fetchMem s.mem s.pc = some iStrOut := by
    rw [hmem, hpc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 10)
      (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
    exact dec_lt10 a.preset a.fork
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iStrOut s := ⟨_, rfl⟩
  have hs1_st := step_str_off e.prog s 6#5 2#5 0#64 (addr a.out) (BitVec.ofNat 64 resVal)
    hea10 hx6 (by rw [hmem]; exact hcanW_out)
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 11)) := by
    rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset + 10)
  have hs1_mem : s1.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) := by
    rw [hs1_mem_raw, hmem]
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  have hs1_load : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem]
    refine codeLoaded_write64_outside hlod (by rw [himg]) ?_ a.out (BitVec.ofNat 64 resVal) hfit_out
      (fun p hp => by have h := hdataApart p hp; unfold image at h; rwa [htb] at h)
    rw [himg, ofWords_code_length, Array.length_toList, Nat.mul_comm]
  -- +11: mov x0, #0
  have hf11 : e.prog.fetchMem s1.mem s1.pc = some iRetMov0 := by
    rw [hs1_pc, fetch_at e a.preset a.fork s1.mem himg hs1_load (loopBase a.preset + 11)
      (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
    exact dec_lt11 a.preset a.fork
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRetMov0 s1 := ⟨_, rfl⟩
  have hs2_st := step_movz e.prog s1 0#5 (by decide) 0#16
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x0_raw, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 11)
  have hs2_mem : s2.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) := hs2_mem_raw.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hs2_load : e.prog.CodeLoaded s2.mem := by rw [hs2_mem_raw]; exact hs1_load
  -- +12: ret
  have hf12 : e.prog.fetchMem s2.mem s2.pc = some iRet := by
    rw [hs2_pc, fetch_at e a.preset a.fork s2.mem himg hs2_load (loopBase a.preset + 12)
      (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
    exact dec_lt12 a.preset a.fork
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet s2 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog s2
  rw [← hf] at hf_st
  obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
  have hwalk2 : DWalk e.prog e.mkEvent 0 s2 f [e.mkEvent iRet s2] :=
    hf ▸ DWalk.last hs2_run hf12 rfl (hf ▸ hf_run_raw.trans hs2_run)
  have hwalk1 : DWalk e.prog e.mkEvent 0 s1 f [e.mkEvent iRetMov0 s1, e.mkEvent iRet s2] :=
    dwalk_step_nc hs1_run hf11 rfl rfl (hs2 ▸ hwalk2)
  have hwalk : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent iStrOut s, e.mkEvent iRetMov0 s1, e.mkEvent iRet s2] :=
    dwalk_step_nc hrun hf10 rfl rfl (hs1 ▸ hwalk1)
  have hev0 : e.mkEvent iStrOut s = ⟨s.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hsp, hea10]
  have hev1 : e.mkEvent iRetMov0 s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  have hev2 : e.mkEvent iRet s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  refine ⟨f, [e.mkEvent iStrOut s, e.mkEvent iRetMov0 s1, e.mkEvent iRet s2], hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · dsimp only [argReg] at hx30
    rw [hf_pc_raw, hs2_reg 30#5 (by decide), hs1_reg 30#5, hx30]
  · exact hf_sp_raw.trans hs2_sp
  · intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg] at hsaved ⊢
    rw [hf_reg _, hs2_reg _ hne0, hs1_reg _, hsaved k hk1 hk2]
  · dsimp only [argReg] at hx18 ⊢
    rw [hf_reg _, hs2_reg _ (by decide), hs1_reg _, hx18]
  · rw [hf_reg 0#5, hs2_x0_raw]; rfl
  · exact hf_mem_raw.trans hs2_mem
  · rw [hev0, hev1, hev2]; simp
  · rw [hev0, hev1, hev2]; simp [calls]
  · rw [hev0, hev1, hev2]
    exact stackUse_eq_zero_of_sp e _ (by simp)

private theorem tail_ovfl_eval (e : Env) (_m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hmk : e.mkEvent = mkEv)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 13)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (.gpr 0#5) = 4#64 ∧
      f.mem = e.state.mem ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      calls e evs = [] ∧
      stackUse e evs = 0 := by
  -- +13: mov x0, #4
  have hf13 : e.prog.fetchMem s.mem s.pc = some iRetMov4 := by
    rw [hmem, hpc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 13)
      (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
    exact dec_lt13 a.preset a.fork
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iRetMov4 s := ⟨_, rfl⟩
  have hs1_st := step_movz e.prog s 0#5 (by decide) 4#16
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_x0_raw, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 14)) := by
    rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset + 13)
  have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  -- +14: ret
  have hf14 : e.prog.fetchMem s1.mem s1.pc = some iRetOvfl := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 14)
      (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
    exact dec_lt14 a.preset a.fork
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRetOvfl s1 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog s1
  rw [← hf] at hf_st
  obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
  have hwalk1 : DWalk e.prog e.mkEvent 0 s1 f [e.mkEvent iRetOvfl s1] :=
    hf ▸ DWalk.last hs1_run hf14 rfl (hf ▸ hf_run_raw.trans hs1_run)
  have hwalk : DWalk e.prog e.mkEvent 0 s f [e.mkEvent iRetMov4 s, e.mkEvent iRetOvfl s1] :=
    dwalk_step_nc hrun hf13 rfl rfl (hs1 ▸ hwalk1)
  have hev0 : e.mkEvent iRetMov4 s = ⟨s.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
  have hev1 : e.mkEvent iRetOvfl s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  refine ⟨f, [e.mkEvent iRetMov4 s, e.mkEvent iRetOvfl s1], hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · dsimp only [argReg] at hx30
    rw [hf_pc_raw, hs1_reg 30#5 (by decide), hx30]
  · exact hf_sp_raw.trans hs1_sp
  · intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg] at hsaved ⊢
    rw [hf_reg _, hs1_reg _ hne0, hsaved k hk1 hk2]
  · dsimp only [argReg] at hx18 ⊢
    rw [hf_reg _, hs1_reg _ (by decide), hx18]
  · rw [hf_reg 0#5, hs1_x0_raw]; rfl
  · exact hf_mem_raw.trans hs1_mem
  · rw [hev0, hev1]; simp
  · rw [hev0, hev1]; simp [calls]
  · rw [hev0, hev1]
    exact stackUse_eq_zero_of_sp e _ (by simp)

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (htb : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hmk : e.mkEvent = mkEv)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_part : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    (hcan_part : ∀ p, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p →
      e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true) :
    ∀ rem acc idx, idx + rem = partCount m a → acc < 2 ^ 64 →
    ∀ s : Arm64.State,
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) →
      s.mem = e.state.mem →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) →
      s.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a idx) →
      s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        f.pc = e.state.readReg64 (.gpr 30#5) ∧
        f.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        evs.flatMap Event.accesses = loopAccessesAcc m a acc idx rem ++
          (match loopOutcome m a acc idx rem with
           | some _ => [⟨true, addr a.out, 8⟩]
           | none => []) ∧
        evs.length = loopSteps m a acc idx rem +
          (match loopOutcome m a acc idx rem with
           | some _ => 3
           | none => 2) ∧
        calls e evs = [] ∧
        stackUse e evs = 0 ∧
        match loopOutcome m a acc idx rem with
        | some total =>
          total < 2 ^ 64 ∧
          f.readReg64 (.gpr 0#5) = 0#64 ∧
          f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 total)
        | none =>
          f.readReg64 (.gpr 0#5) = 4#64 ∧
          f.mem = e.state.mem := by
  intro rem
  induction rem with
  | zero =>
    intro acc idx _ hacc_lt s hrun hpc hmem hsp hx2 hx3 hx4 hx5 hx6 hsaved hx18 hx30
    -- +0: cbz x5, +0x28 (-> +10)
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
      rw [hmem, hpc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset)
        (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
      exact dec_lt0 a.preset a.fork
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz e.prog s 5#5 0x28#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
    have hx5_z : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)) := by
      rw [hs1_pc_raw, hpc, hx5_z, ite_eq_left rfl]
      simpa [show (0x28#64 : BitVec 64) = BitVec.ofNat 64 (4 * 10) from rfl] using
        pc_jump e.base (loopBase a.preset) 10
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_reg 2#5, hx2]
    have hs1_x6 : s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc := by rw [hs1_reg 6#5, hx6]
    have hs1_saved : ∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; dsimp only [argReg] at hsaved ⊢; rw [hs1_reg _, hsaved k hk1 hk2]
    have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      dsimp only [argReg] at hx18 ⊢; rw [hs1_reg _, hx18]
    have hs1_x30 : s1.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      dsimp only [argReg] at hx30 ⊢; rw [hs1_reg _, hx30]
    obtain ⟨f, evsT, hwT, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, hf_mem, haccT, hlenT, hcallsT, hsuT⟩ :=
      tail_ok_eval e m a himg htb hmk hfit_out hdataApart hlod acc hacc_lt s1 hs1_run hs1_pc hs1_mem hs1_sp
        hs1_x2 hs1_x6 hcanW_out hs1_saved hs1_x18 hs1_x30
    have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent iCbzExit s :: evsT) :=
      dwalk_step_nc hrun hf0 rfl rfl (hs1 ▸ hwT)
    have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    refine ⟨f, e.mkEvent iCbzExit s :: evsT, hwalk, hf_pc, hf_sp, hf_saved, hf_x18, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopOutcome, loopAccessesAcc, List.nil_append, List.flatMap_cons, hev0, haccT]
    · simp only [loopOutcome, loopSteps, List.length_cons, hlenT]
    · rw [← List.singleton_append, calls_append, hcallsT]; simp [calls, hev0]
    · rw [← List.singleton_append, stackUse_append e [e.mkEvent iCbzExit s] evsT
        (stackUse_eq_zero_of_sp e [e.mkEvent iCbzExit s] (by simp [hev0]))]
      exact hsuT
    · simp only [loopOutcome]
      exact ⟨hacc_lt, hf_x0, hf_mem⟩
  | succ rem ih =>
    intro acc idx hsum hacc_lt s hrun hpc hmem hsp hx2 hx3 hx4 hx5 hx6 hsaved hx18 hx30
    have hidx : idx < partCount m a := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hp_lt := GetPendingBalanceToWithdraw.u64At_lt m (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork)
      change partCount m a < 2 ^ 64 at hp_lt
      omega
    -- +0: cbz x5, +0x28 (NOT taken since rem + 1 ≠ 0)
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
      rw [hmem, hpc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset)
        (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
      exact dec_lt0 a.preset a.fork
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz e.prog s 5#5 0x28#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
    have hx5_nz : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5]
      apply Bool.eq_false_iff.mpr
      intro h
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)) := by
      rw [hs1_pc_raw, hpc, hx5_nz, ite_eq_right Bool.false_ne_true]
      exact pc_step e.base (loopBase a.preset)
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    -- +1: ldr x7, [x4]
    have hfit_vi : Fits (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) 8 := by
      have hmul : withdrawalMemBytes * (idx + 1) ≤ withdrawalMemBytes * partCount m a :=
        Nat.mul_le_mul_left _ hidx
      unfold Fits at hfit_part ⊢
      unfold withdrawalAddr withdrawalMemBytes withdrawalValidatorIndexOffset at *
      omega
    have hea1 : s1.readReg64 (.gpr 4#5) + 0#64 = addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) := by
      rw [hs1_reg 4#5, hx4, BitVec.add_zero]; rfl
    have hcan1 : e.state.mem.canRead (addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset)) 8 = true :=
      canRead8_of_within e.state.mem (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
        hcan_part _ hfit_vi
        (fun j hj => within_withdrawal_field m a hfit_part hidx withdrawalValidatorIndexOffset (by decide) j hj)
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrEntryIdx := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 1)
        (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
      exact dec_lt1 a.preset a.fork
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrEntryIdx s1 := ⟨_, rfl⟩
    have hs2_st := step_ldr_off e.prog s1 7#5 4#5 (by decide) 0#64 _ hea1 (by rw [hs1_mem]; exact hcan1)
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x7_raw, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 2)) := by
      rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
    have hs2_x7 : s2.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (entryValidatorIndex m a idx) := by
      rw [hs2_x7_raw, hs1_mem]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- +2: cmp x7, x3 (subs xzr, x7, x3)
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iCmpIdx := by
      rw [hs2_mem, hs2_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 2)
        (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
      exact dec_lt2 a.preset a.fork
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCmpIdx s2 := ⟨_, rfl⟩
    have hs3_st := step_cmp_subs e.prog s2 7#5 3#5
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, hs3_z_raw, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 3)) := by
      rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base (loopBase a.preset + 2)
    have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
    have hs3_z : s3.pstate.z = decide (entryValidatorIndex m a idx = validatorIndexVal m a) := by
      rw [hs3_z_raw, hs2_x7, hs2_reg 3#5 (by decide), hs1_reg 3#5, hx3]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hv_lt := GetPendingBalanceToWithdraw.u64At_lt m a.validatorIndex
      have he_lt := GetPendingBalanceToWithdraw.u64At_lt m (withdrawalAddr m a idx + withdrawalValidatorIndexOffset)
      change validatorIndexVal m a < 2 ^ 64 at hv_lt
      change entryValidatorIndex m a idx < 2 ^ 64 at he_lt
      constructor
      · intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt, Nat.mod_eq_of_lt hv_lt] at ht
        exact ht
      · intro h; rw [h]
    -- +3: b.ne +0x10 (-> +7)
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iBneNext := by
      rw [hs3_mem, hs3_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 3)
        (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
      exact dec_lt3 a.preset a.fork
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iBneNext s3 := ⟨_, rfl⟩
    have hs4_st := step_bcond_ne e.prog s3 0x10#64
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_reg⟩ := hs4_st
    have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iLdrEntryIdx s1 =
        ⟨s1.pc, e.state.sp, [⟨false, addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea1]
    have hev2 : e.mkEvent iCmpIdx s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    have hev3 : e.mkEvent iBneNext s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · -- Match: b.ne NOT taken -> +4
      have hz_t : s3.pstate.z = true := by rw [hs3_z, decide_eq_true hmatch]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 4)) := by
        rw [hs4_pc_raw, hs3_pc, hz_t]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact pc_step e.base (loopBase a.preset + 3)
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      -- +4: ldr x7, [x4, #8]
      have hfit_amt : Fits (withdrawalAddr m a idx + withdrawalAmountOffset) 8 := by
        have hmul : withdrawalMemBytes * (idx + 1) ≤ withdrawalMemBytes * partCount m a :=
          Nat.mul_le_mul_left _ hidx
        unfold Fits at hfit_part ⊢
        unfold withdrawalAddr withdrawalMemBytes withdrawalAmountOffset at *
        omega
      have hea4 : s4.readReg64 (.gpr 4#5) + 8#64 = addr (withdrawalAddr m a idx + withdrawalAmountOffset) := by
        rw [hs4_reg 4#5, hs3_reg 4#5, hs2_reg 4#5 (by decide), hs1_reg 4#5, hx4]
        exact addr_add_nat _ 8 (by unfold Fits withdrawalAmountOffset at hfit_amt; omega)
      have hcan4 : e.state.mem.canRead (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) 8 = true :=
        canRead8_of_within e.state.mem (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
          hcan_part _ hfit_amt
          (fun j hj => within_withdrawal_field m a hfit_part hidx withdrawalAmountOffset (by decide) j hj)
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iLdrAmt := by
        rw [hs4_mem, hs4_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 4)
          (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
        exact dec_lt4 a.preset a.fork
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iLdrAmt s4 := ⟨_, rfl⟩
      have hs5_st := step_ldr_off e.prog s4 7#5 4#5 (by decide) 8#64 _ hea4 (by rw [hs4_mem]; exact hcan4)
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x7_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 5)) := by
        rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base (loopBase a.preset + 4)
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hs5_x7 : s5.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (entryAmount m a idx) := by
        rw [hs5_x7_raw, hs4_mem]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- +5: adds x6, x6, x7
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iAddsAcc := by
        rw [hs5_mem, hs5_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 5)
          (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
        exact dec_lt5 a.preset a.fork
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iAddsAcc s5 := ⟨_, rfl⟩
      have hs6_st := step_adds_shift e.prog s5 6#5 6#5 7#5 (by decide)
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, hs6_c_raw, hs6_x6_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)) := by
        rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base (loopBase a.preset + 5)
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc := by
        rw [hs5_reg 6#5 (by decide), hs4_reg 6#5, hs3_reg 6#5, hs2_reg 6#5 (by decide), hs1_reg 6#5, hx6]
      have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ acc + entryAmount m a idx) := by
        have hamt_lt := GetPendingBalanceToWithdraw.u64At_lt m (withdrawalAddr m a idx + withdrawalAmountOffset)
        change entryAmount m a idx < 2 ^ 64 at hamt_lt
        rw [hs6_c_raw, hs5_x6, hs5_x7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      -- +6: b.hs +0x1c (-> +13)
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some iBhsOvfl := by
        rw [hs6_mem, hs6_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 6)
          (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
        exact dec_lt6 a.preset a.fork
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iBhsOvfl s6 := ⟨_, rfl⟩
      have hs7_st := step_bcond_cs e.prog s6 0x1c#64
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_reg⟩ := hs7_st
      have hev4 : e.mkEvent iLdrAmt s4 =
          ⟨s4.pc, e.state.sp, [⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs4_sp, hea4]
      have hev5 : e.mkEvent iAddsAcc s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent iBhsOvfl s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · -- No overflow: b.hs NOT taken -> +7
        have hc_f : s6.pstate.c = false := by rw [hs6_c, decide_eq_false (by omega)]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
          rw [hs7_pc_raw, hs6_pc, hc_f, ite_eq_right Bool.false_ne_true]
          exact pc_step e.base (loopBase a.preset + 6)
        have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
        have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
        have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
        -- +7: add x4, x4, #0x18
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iAddPtr := by
          rw [hs7_mem, hs7_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 7)
            (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
          exact dec_lt7 a.preset a.fork
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iAddPtr s7 := ⟨_, rfl⟩
        have hs8_st := step_add_imm e.prog s7 4#5 4#5 (by decide) 0x018#12
        rw [← hs8] at hs8_st
        obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x4_raw, hs8_reg⟩ := hs8_st
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
          rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base (loopBase a.preset + 7)
        have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
        have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
        have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
        -- +8: sub x5, x5, #1
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some iSubCnt := by
          rw [hs8_mem, hs8_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 8)
            (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
          exact dec_lt8 a.preset a.fork
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iSubCnt s8 := ⟨_, rfl⟩
        have hs9_st := step_sub_imm1 e.prog s8 5#5 5#5 (by decide)
        rw [← hs9] at hs9_st
        obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x5_raw, hs9_reg⟩ := hs9_st
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
          rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base (loopBase a.preset + 8)
        have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
        have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
        have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
        -- +9: b -> +0
        have hf9 : e.prog.fetchMem s9.mem s9.pc = some iLoopB := by
          rw [hs9_mem, hs9_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 9)
            (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
          exact dec_lt9 a.preset a.fork
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iLoopB s9 := ⟨_, rfl⟩
        have hs10_st := step_b e.prog s9 0xffffffffffffffdc#64
        rw [← hs10] at hs10_st
        obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_reg⟩ := hs10_st
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
          rw [hs10_pc_raw, hs9_pc]; exact pc_back_jump e.base (loopBase a.preset)
        have hs10_mem : s10.mem = e.state.mem := hs10_mem_raw.trans hs9_mem
        have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
        have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
        have hs10_other : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 →
            s10.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
          intro j hj4 hj5 hj6 hj7
          rw [hs10_reg j, hs9_reg j hj5, hs8_reg j hj4, hs7_reg j, hs6_reg j hj6,
            hs5_reg j hj7, hs4_reg j, hs3_reg j, hs2_reg j hj7, hs1_reg j]
        have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr a.out := by
          rw [hs10_other 2#5 (by decide) (by decide) (by decide) (by decide), hx2]
        have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) := by
          rw [hs10_other 3#5 (by decide) (by decide) (by decide) (by decide), hx3]
        have hs10_x4 : s10.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a (idx + 1)) := by
          have hwm : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
            unfold withdrawalAddr withdrawalMemBytes; omega
          rw [hs10_reg 4#5, hs9_reg 4#5 (by decide), hs8_x4_raw, hs7_reg 4#5, hs6_reg 4#5 (by decide),
            hs5_reg 4#5 (by decide), hs4_reg 4#5, hs3_reg 4#5, hs2_reg 4#5 (by decide), hs1_reg 4#5, hx4,
            show (0x018#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 withdrawalMemBytes from rfl]
          change addr (withdrawalAddr m a idx) + BitVec.ofNat 64 withdrawalMemBytes = _
          dsimp only [addr]
          rw [← BitVec.ofNat_add, hwm]
        have hs10_x5 : s10.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
          rw [hs10_reg 5#5, hs9_x5_raw, hs8_reg 5#5 (by decide), hs7_reg 5#5, hs6_reg 5#5 (by decide),
            hs5_reg 5#5 (by decide), hs4_reg 5#5, hs3_reg 5#5, hs2_reg 5#5 (by decide), hs1_reg 5#5, hx5]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt,
            Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
          rw [show 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem from by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hs10_x6 : s10.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (acc + entryAmount m a idx) := by
          rw [hs10_reg 6#5, hs9_reg 6#5 (by decide), hs8_reg 6#5 (by decide), hs7_reg 6#5, hs6_x6_raw,
            hs5_x6, hs5_x7, ← BitVec.ofNat_add]
        have hs10_saved : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          dsimp only [argReg] at hsaved ⊢; rw [hs10_other _ hne4 hne5 hne6 hne7, hsaved k hk1 hk2]
        have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          dsimp only [argReg] at hx18 ⊢; rw [hs10_other _ (by decide) (by decide) (by decide) (by decide), hx18]
        have hs10_x30 : s10.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at hx30 ⊢; rw [hs10_other _ (by decide) (by decide) (by decide) (by decide), hx30]
        obtain ⟨f, evsR, hwR, hf_pc, hf_sp, hf_saved, hf_x18, haccR, hlenR, hcallsR, hsuR, houtR⟩ :=
          ih (acc + entryAmount m a idx) (idx + 1) (by omega) hstep s10
            hs10_run hs10_pc hs10_mem hs10_sp hs10_x2 hs10_x3 hs10_x4 hs10_x5 hs10_x6 hs10_saved hs10_x18 hs10_x30
        have hwalk : DWalk e.prog e.mkEvent 0 s f
            (e.mkEvent iCbzExit s :: e.mkEvent iLdrEntryIdx s1 :: e.mkEvent iCmpIdx s2 ::
             e.mkEvent iBneNext s3 :: e.mkEvent iLdrAmt s4 :: e.mkEvent iAddsAcc s5 ::
             e.mkEvent iBhsOvfl s6 :: e.mkEvent iAddPtr s7 :: e.mkEvent iSubCnt s8 ::
             e.mkEvent iLoopB s9 :: evsR) := by
          apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
          apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
          apply dwalk_step_nc hs7_run hf7 rfl rfl; rw [← hs8]
          apply dwalk_step_nc hs8_run hf8 rfl rfl; rw [← hs9]
          apply dwalk_step_nc hs9_run hf9 rfl rfl; rw [← hs10]
          exact hwR
        have hev7 : e.mkEvent iAddPtr s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
        have hev8 : e.mkEvent iSubCnt s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        have hev9 : e.mkEvent iLoopB s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
        refine ⟨f, _, hwalk, hf_pc, hf_sp, hf_saved, hf_x18, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [loopOutcome, loopAccessesAcc, hmatch, hstep, ↓reduceIte,
            List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
            List.nil_append, List.cons_append, haccR]
        · simp only [loopOutcome, loopSteps, hmatch, hstep, ↓reduceIte, List.length_cons, hlenR]
          omega
        · change calls e ([e.mkEvent iCbzExit s, e.mkEvent iLdrEntryIdx s1, e.mkEvent iCmpIdx s2,
            e.mkEvent iBneNext s3, e.mkEvent iLdrAmt s4, e.mkEvent iAddsAcc s5,
            e.mkEvent iBhsOvfl s6, e.mkEvent iAddPtr s7, e.mkEvent iSubCnt s8, e.mkEvent iLoopB s9] ++ evsR) = []
          rw [calls_append, hcallsR]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
        · change stackUse e ([e.mkEvent iCbzExit s, e.mkEvent iLdrEntryIdx s1, e.mkEvent iCmpIdx s2,
            e.mkEvent iBneNext s3, e.mkEvent iLdrAmt s4, e.mkEvent iAddsAcc s5,
            e.mkEvent iBhsOvfl s6, e.mkEvent iAddPtr s7, e.mkEvent iSubCnt s8, e.mkEvent iLoopB s9] ++ evsR) = 0
          rw [stackUse_append e _ evsR (stackUse_eq_zero_of_sp e _ (by
            simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9])), hsuR]
        · simp only [loopOutcome, hmatch, hstep, ↓reduceIte]
          exact houtR
      · -- Overflow: b.hs TAKEN -> +13
        have hc_t : s6.pstate.c = true := by rw [hs6_c, decide_eq_true (by omega)]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 13)) := by
          rw [hs7_pc_raw, hs6_pc, hc_t, ite_eq_left rfl]
          simpa [show (0x1c#64 : BitVec 64) = BitVec.ofNat 64 (4 * 7) from rfl] using
            pc_jump e.base (loopBase a.preset + 6) 7
        have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
        have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
        have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
        have hs7_other : ∀ j : BitVec 5, j ≠ 6#5 → j ≠ 7#5 → s7.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
          intro j hj6 hj7
          rw [hs7_reg j, hs6_reg j hj6, hs5_reg j hj7, hs4_reg j, hs3_reg j, hs2_reg j hj7, hs1_reg j]
        have hs7_saved : ∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          dsimp only [argReg] at hsaved ⊢; rw [hs7_other _ hne6 hne7, hsaved k hk1 hk2]
        have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          dsimp only [argReg] at hx18 ⊢; rw [hs7_other _ (by decide) (by decide), hx18]
        have hs7_x30 : s7.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at hx30 ⊢; rw [hs7_other _ (by decide) (by decide), hx30]
        obtain ⟨f, evsT, hwT, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, hf_mem, haccT, hlenT, hcallsT, hsuT⟩ :=
          tail_ovfl_eval e m a himg hmk hlod s7 hs7_run hs7_pc hs7_mem hs7_sp hs7_saved hs7_x18 hs7_x30
        have hwalk : DWalk e.prog e.mkEvent 0 s f
            (e.mkEvent iCbzExit s :: e.mkEvent iLdrEntryIdx s1 :: e.mkEvent iCmpIdx s2 ::
             e.mkEvent iBneNext s3 :: e.mkEvent iLdrAmt s4 :: e.mkEvent iAddsAcc s5 ::
             e.mkEvent iBhsOvfl s6 :: evsT) := by
          apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
          apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
          exact hwT
        refine ⟨f, _, hwalk, hf_pc, hf_sp, hf_saved, hf_x18, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [loopOutcome, loopAccessesAcc, hmatch, hstep, ↓reduceIte,
            List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6,
            List.nil_append, List.cons_append, List.append_nil, haccT]
        · simp only [loopOutcome, loopSteps, hmatch, hstep, ↓reduceIte, List.length_cons, hlenT]
        · change calls e ([e.mkEvent iCbzExit s, e.mkEvent iLdrEntryIdx s1, e.mkEvent iCmpIdx s2,
            e.mkEvent iBneNext s3, e.mkEvent iLdrAmt s4, e.mkEvent iAddsAcc s5, e.mkEvent iBhsOvfl s6] ++ evsT) = []
          rw [calls_append, hcallsT]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
        · change stackUse e ([e.mkEvent iCbzExit s, e.mkEvent iLdrEntryIdx s1, e.mkEvent iCmpIdx s2,
            e.mkEvent iBneNext s3, e.mkEvent iLdrAmt s4, e.mkEvent iAddsAcc s5, e.mkEvent iBhsOvfl s6] ++ evsT) = 0
          rw [stackUse_append e _ evsT (stackUse_eq_zero_of_sp e _ (by
            simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6])), hsuT]
        · simp only [loopOutcome, hmatch, hstep, ↓reduceIte]
          exact ⟨hf_x0, hf_mem⟩
    · -- Mismatch: b.ne TAKEN -> +7
      have hz_f : s3.pstate.z = false := by rw [hs3_z, decide_eq_false hmatch]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
        rw [hs4_pc_raw, hs3_pc, hz_f]
        simp only [Bool.not_false, ↓reduceIte]
        simpa [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl] using
          pc_jump e.base (loopBase a.preset + 3) 4
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      -- +7: add x4, x4, #0x18
      have hf7 : e.prog.fetchMem s4.mem s4.pc = some iAddPtr := by
        rw [hs4_mem, hs4_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 7)
          (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
        exact dec_lt7 a.preset a.fork
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddPtr s4 := ⟨_, rfl⟩
      have hs5_st := step_add_imm e.prog s4 4#5 4#5 (by decide) 0x018#12
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x4_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
        rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base (loopBase a.preset + 7)
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      -- +8: sub x5, x5, #1
      have hf8 : e.prog.fetchMem s5.mem s5.pc = some iSubCnt := by
        rw [hs5_mem, hs5_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 8)
          (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
        exact dec_lt8 a.preset a.fork
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iSubCnt s5 := ⟨_, rfl⟩
      have hs6_st := step_sub_imm1 e.prog s5 5#5 5#5 (by decide)
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x5_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
        rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base (loopBase a.preset + 8)
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      -- +9: b -> +0
      have hf9 : e.prog.fetchMem s6.mem s6.pc = some iLoopB := by
        rw [hs6_mem, hs6_pc, fetch_at e a.preset a.fork e.state.mem himg hlod (loopBase a.preset + 9)
          (by cases a.preset <;> cases a.fork <;> simp [loopBase, forkPresetWords_size])]
        exact dec_lt9 a.preset a.fork
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iLoopB s6 := ⟨_, rfl⟩
      have hs7_st := step_b e.prog s6 0xffffffffffffffdc#64
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_reg⟩ := hs7_st
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs7_pc_raw, hs6_pc]; exact pc_back_jump e.base (loopBase a.preset)
      have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
      have hs7_other : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → j ≠ 7#5 →
          s7.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj4 hj5 hj7
        rw [hs7_reg j, hs6_reg j hj5, hs5_reg j hj4, hs4_reg j, hs3_reg j, hs2_reg j hj7, hs1_reg j]
      have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out := by
        rw [hs7_other 2#5 (by decide) (by decide) (by decide), hx2]
      have hs7_x3 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) := by
        rw [hs7_other 3#5 (by decide) (by decide) (by decide), hx3]
      have hs7_x4 : s7.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a (idx + 1)) := by
        have hwm : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
          unfold withdrawalAddr withdrawalMemBytes; omega
        rw [hs7_reg 4#5, hs6_reg 4#5 (by decide), hs5_x4_raw, hs4_reg 4#5, hs3_reg 4#5,
          hs2_reg 4#5 (by decide), hs1_reg 4#5, hx4,
          show (0x018#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 withdrawalMemBytes from rfl]
        change addr (withdrawalAddr m a idx) + BitVec.ofNat 64 withdrawalMemBytes = _
        dsimp only [addr]
        rw [← BitVec.ofNat_add, hwm]
      have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
        rw [hs7_reg 5#5, hs6_x5_raw, hs5_reg 5#5 (by decide), hs4_reg 5#5, hs3_reg 5#5,
          hs2_reg 5#5 (by decide), hs1_reg 5#5, hx5]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
        rw [show 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem from by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hs7_x6 : s7.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc := by
        rw [hs7_other 6#5 (by decide) (by decide) (by decide), hx6]
      have hs7_saved : ∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg] at hsaved ⊢; rw [hs7_other _ hne4 hne5 hne7, hsaved k hk1 hk2]
      have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg] at hx18 ⊢; rw [hs7_other _ (by decide) (by decide) (by decide), hx18]
      have hs7_x30 : s7.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at hx30 ⊢; rw [hs7_other _ (by decide) (by decide) (by decide), hx30]
      obtain ⟨f, evsR, hwR, hf_pc, hf_sp, hf_saved, hf_x18, haccR, hlenR, hcallsR, hsuR, houtR⟩ :=
        ih acc (idx + 1) (by omega) hacc_lt s7
          hs7_run hs7_pc hs7_mem hs7_sp hs7_x2 hs7_x3 hs7_x4 hs7_x5 hs7_x6 hs7_saved hs7_x18 hs7_x30
      have hwalk : DWalk e.prog e.mkEvent 0 s f
          (e.mkEvent iCbzExit s :: e.mkEvent iLdrEntryIdx s1 :: e.mkEvent iCmpIdx s2 ::
           e.mkEvent iBneNext s3 :: e.mkEvent iAddPtr s4 :: e.mkEvent iSubCnt s5 ::
           e.mkEvent iLoopB s6 :: evsR) := by
        apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
        apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
        apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
        apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
        apply dwalk_step_nc hs4_run hf7 rfl rfl; rw [← hs5]
        apply dwalk_step_nc hs5_run hf8 rfl rfl; rw [← hs6]
        apply dwalk_step_nc hs6_run hf9 rfl rfl; rw [← hs7]
        exact hwR
      have hev4 : e.mkEvent iAddPtr s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent iSubCnt s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent iLoopB s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      refine ⟨f, _, hwalk, hf_pc, hf_sp, hf_saved, hf_x18, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [loopOutcome, loopAccessesAcc, hmatch, ↓reduceIte,
          List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6,
          List.nil_append, List.cons_append, haccR]
      · simp only [loopOutcome, loopSteps, hmatch, ↓reduceIte, List.length_cons, hlenR]
        omega
      · change calls e ([e.mkEvent iCbzExit s, e.mkEvent iLdrEntryIdx s1, e.mkEvent iCmpIdx s2,
          e.mkEvent iBneNext s3, e.mkEvent iAddPtr s4, e.mkEvent iSubCnt s5, e.mkEvent iLoopB s6] ++ evsR) = []
        rw [calls_append, hcallsR]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
      · change stackUse e ([e.mkEvent iCbzExit s, e.mkEvent iLdrEntryIdx s1, e.mkEvent iCmpIdx s2,
          e.mkEvent iBneNext s3, e.mkEvent iAddPtr s4, e.mkEvent iSubCnt s5, e.mkEvent iLoopB s6] ++ evsR) = 0
        rw [stackUse_append e _ evsR (stackUse_eq_zero_of_sp e _ (by
          simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6])), hsuR]
      · simp only [loopOutcome, hmatch, ↓reduceIte]
        exact houtR

/-! ### Full Function Evaluation -/

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : machine.admissible e m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = (match a.preset with | .mainnet => 9 | .minimal => 5) +
        loopSteps m a 0 0 (partCount m a) +
        (match loopOutcome m a 0 0 (partCount m a) with | some _ => 3 | none => 2) ∧
      evs.length ≤ stepBound m a ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨⟨_hfix, hadm_base⟩, ⟨v, hv, hp, hfk_v, himg_v⟩⟩ := hadm
  obtain ⟨_hfork, _hsalign, hfit_st, _hpoff_align, _hpoff_le, hfit_part,
    _hvalign, hfit_vi, _hoalign, hfit_out, _hap_st, _hap_pt, _hap_vi⟩ := hent
  obtain ⟨hprog_v, htb_v, hmk, hentry⟩ := himg_v
  have hvw := variantWords_eq_forkPresetWords hv hp hfk_v
  have himg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList := by
    rw [hprog_v, hvw]
  have htb : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size := by
    rw [htb_v, hvw]
  have hlod : e.prog.CodeLoaded e.state.mem := hadm_base.loaded
  have hrun0 : e.state.status = .Running := hadm_base.running
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm_base.pc, hentry]
  have hmem0 : ∀ p, e.state.mem.read8 p = m p := hadm_base.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argReg, argsList, GetPendingBalanceToWithdraw.argsList] using
      hadm_base.argRegs 0 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.validatorIndex := by
    simpa [argReg, argsList, GetPendingBalanceToWithdraw.argsList] using
      hadm_base.argRegs 1 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argReg, argsList, GetPendingBalanceToWithdraw.argsList] using
      hadm_base.argRegs 2 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have hdataApart : ∀ p, spec.writable m a p → ¬image e p := hadm_base.dataApart
  have hfit_off : Fits (a.state + pendingPartialWithdrawalsOffset a.preset a.fork) 8 :=
    fits_of_sub hfit_st (pending_off_fits a.preset a.fork)
  have hfit_cnt : Fits (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork) 8 :=
    fits_of_sub hfit_st (pending_cnt_fits a.preset a.fork)
  have hcan_vi : e.state.mem.canRead (addr a.validatorIndex) 8 = true :=
    canRead8_of_within e.state.mem a.validatorIndex 8
      (fun p hp => hadm_base.readPerm p (Or.inr (Or.inr hp)))
      a.validatorIndex hfit_vi (fun j hj => by
        rw [← addr_add_nat _ j (by unfold Fits at hfit_vi; omega)]
        exact within_of_add hfit_vi hj)
  have hcan_off : e.state.mem.canRead (addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset a.fork)
      (fun p hp => hadm_base.readPerm p (Or.inl hp))
      _ hfit_off (fun j hj => within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj)
  have hcan_cnt : e.state.mem.canRead (addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset a.fork)
      (fun p hp => hadm_base.readPerm p (Or.inl hp))
      _ hfit_cnt (fun j hj => within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj)
  have hcan_part : ∀ p, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p →
      e.state.mem.canRead p 1 = true :=
    fun p hp => hadm_base.readPerm p (Or.inr (Or.inl hp))
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_within e.state.mem a.out
      (fun p hp => hadm_base.writePerm p hp)
      hfit_out (fun j hj => by
        rw [← addr_add_nat _ j (by unfold Fits at hfit_out; omega)]
        exact within_of_add hfit_out hj)
  -- Execute preset-specific prologue and loop via DWalk
  have hmain_walk : ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = (match a.preset with | .mainnet => 9 | .minimal => 5) +
        loopSteps m a 0 0 (partCount m a) +
        (match loopOutcome m a 0 0 (partCount m a) with | some _ => 3 | none => 2) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      match loopOutcome m a 0 0 (partCount m a) with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (.gpr 0#5) = 0#64 ∧
        f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (.gpr 0#5) = 4#64 ∧
        f.mem = e.state.mem := by
    cases hp_eq : a.preset with
    | mainnet =>
      -- 0: ldr x3, [x1]
      have hea0 : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.validatorIndex := by
        rw [hx1, BitVec.add_zero]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrValIdx := by
        rw [hpc0, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 0
          (by simp [forkPresetWords_size])]
        exact dec_m0 a.fork
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrValIdx e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 3#5 1#5 (by decide) 0#64 _ hea0 hcan_vi
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_x3_raw, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
      have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw
      have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
      have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw
      have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) := by
        rw [hs1_x3_raw]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 1: movz x16, #offLo
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some (imMovzOff a.fork) := by
        rw [hs1_mem, hs1_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 1
          (by simp [forkPresetWords_size])]
        exact dec_m1 a.fork
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst (imMovzOff a.fork) s1 := ⟨_, rfl⟩
      have hs2_st := step_movz e.prog s1 16#5 (by decide) (offLo a.fork)
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x16_raw, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
      -- 2: movk x16, #0x29, lsl #16
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some imMovk := by
        rw [hs2_mem, hs2_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 2
          (by simp [forkPresetWords_size])]
        exact dec_m2 a.fork
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovk s2 := ⟨_, rfl⟩
      have hs3_st := step_movk16 e.prog s2 16#5 (by decide) 0x0029#16
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x16_raw, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
      have hs3_x16 : s3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (pendingPartialWithdrawalsOffset .mainnet a.fork) := by
        rw [hs3_x16_raw, hs2_x16_raw, movk16_pack, pending_off_pack]
      -- 3: ldr x4, [x0, x16]
      have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs3_reg 0#5 (by decide), hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
      have hea3 : s3.readReg64 (.gpr 0#5) + s3.readReg64 (.gpr 16#5) =
          addr (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork) := by
        rw [hs3_x0, hs3_x16]
        exact addr_add_nat _ _ (by unfold Fits at hfit_off; rw [hp_eq] at hfit_off; omega)
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some imLdrOff := by
        rw [hs3_mem, hs3_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 3
          (by simp [forkPresetWords_size])]
        exact dec_m3 a.fork
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imLdrOff s3 := ⟨_, rfl⟩
      have hs4_st := step_ldr_reg e.prog s3 4#5 0#5 16#5 (by decide) _ hea3
        (by rw [hs3_mem, ← hp_eq]; exact hcan_off)
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x4_raw, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (partOffset m a) := by
        rw [hs4_x4_raw, hs3_mem, ← hp_eq]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 4: movz x16, #cntLo
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some (imMovzCnt a.fork) := by
        rw [hs4_mem, hs4_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 4
          (by simp [forkPresetWords_size])]
        exact dec_m4 a.fork
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst (imMovzCnt a.fork) s4 := ⟨_, rfl⟩
      have hs5_st := step_movz e.prog s4 16#5 (by decide) (cntLo a.fork)
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x16_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      -- 5: movk x16, #0x29, lsl #16
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovk := by
        rw [hs5_mem, hs5_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 5
          (by simp [forkPresetWords_size])]
        exact dec_m5 a.fork
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovk s5 := ⟨_, rfl⟩
      have hs6_st := step_movk16 e.prog s5 16#5 (by decide) 0x0029#16
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x16_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
        rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      have hs6_x16 : s6.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset .mainnet a.fork) := by
        rw [hs6_x16_raw, hs5_x16_raw, movk16_pack, pending_cnt_pack]
      -- 6: ldr x5, [x0, x16]
      have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs6_reg 0#5 (by decide), hs5_reg 0#5 (by decide), hs4_reg 0#5 (by decide), hs3_x0]
      have hea6 : s6.readReg64 (.gpr 0#5) + s6.readReg64 (.gpr 16#5) =
          addr (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork) := by
        rw [hs6_x0, hs6_x16]
        exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp_eq] at hfit_cnt; omega)
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some imLdrCnt := by
        rw [hs6_mem, hs6_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 6
          (by simp [forkPresetWords_size])]
        exact dec_m6 a.fork
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imLdrCnt s6 := ⟨_, rfl⟩
      have hs7_st := step_ldr_reg e.prog s6 5#5 0#5 16#5 (by decide) _ hea6
        (by rw [hs6_mem, ← hp_eq]; exact hcan_cnt)
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x5_raw, hs7_reg⟩ := hs7_st
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base 6
      have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
      have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (partCount m a) := by
        rw [hs7_x5_raw, hs6_mem, ← hp_eq]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 7: add x4, x0, x4
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some iAddBase := by
        rw [hs7_mem, hs7_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 7
          (by simp [forkPresetWords_size])]
        exact dec_m7 a.fork
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iAddBase s7 := ⟨_, rfl⟩
      have hs8_st := step_add_shift e.prog s7 4#5 0#5 4#5 (by decide)
      rw [← hs8] at hs8_st
      obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x4_raw, hs8_reg⟩ := hs8_st
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
      have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a 0) := by
        have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by rw [hs7_reg 0#5 (by decide), hs6_x0]
        have hs7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (partOffset m a) := by
          rw [hs7_reg 4#5 (by decide), hs6_reg 4#5 (by decide), hs5_reg 4#5 (by decide), hs4_x4]
        rw [hs8_x4_raw, hs7_x0, hs7_x4]
        dsimp only [withdrawalAddr, addr]
        rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add]
      -- 8: mov x6, #0
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iMovZeroAcc := by
        rw [hs8_mem, hs8_pc, fetch_at e .mainnet a.fork e.state.mem (hp_eq ▸ himg) hlod 8
          (by simp [forkPresetWords_size])]
        exact dec_m8 a.fork
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iMovZeroAcc s8 := ⟨_, rfl⟩
      have hs9_st := step_movz e.prog s8 6#5 (by decide) 0#16
      rw [← hs9] at hs9_st
      obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x6_raw, hs9_reg⟩ := hs9_st
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs9_pc_raw, hs8_pc, hp_eq]; exact pc_step e.base 8
      have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
      have hs9_other : ∀ j : BitVec 5, j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 16#5 →
          s9.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
        intro j hj3 hj4 hj5 hj6 hj16
        rw [hs9_reg j hj6, hs8_reg j hj4, hs7_reg j hj5, hs6_reg j hj16, hs5_reg j hj16,
          hs4_reg j hj4, hs3_reg j hj16, hs2_reg j hj16, hs1_reg j hj3]
      let evsP := [e.mkEvent iLdrValIdx e.state, e.mkEvent (imMovzOff a.fork) s1, e.mkEvent imMovk s2,
        e.mkEvent imLdrOff s3, e.mkEvent (imMovzCnt a.fork) s4, e.mkEvent imMovk s5,
        e.mkEvent imLdrCnt s6, e.mkEvent iAddBase s7, e.mkEvent iMovZeroAcc s8]
      have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out := by
        rw [hs9_other 2#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx2]
      have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) := by
        rw [hs9_reg 3#5 (by decide), hs8_reg 3#5 (by decide), hs7_reg 3#5 (by decide),
          hs6_reg 3#5 (by decide), hs5_reg 3#5 (by decide), hs4_reg 3#5 (by decide),
          hs3_reg 3#5 (by decide), hs2_reg 3#5 (by decide), hs1_x3]
      have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a 0) := by
        rw [hs9_reg 4#5 (by decide), hs8_x4]
      have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (partCount m a) := by
        rw [hs9_reg 5#5 (by decide), hs8_reg 5#5 (by decide), hs7_x5]
      have hs9_x6 : s9.readReg64 (.gpr 6#5) = BitVec.ofNat 64 0 := by rw [hs9_x6_raw]; rfl
      have hs9_saved : ∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        exact hs9_other _ hne3 hne4 hne5 hne6 hne16
      have hs9_x18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        hs9_other _ (by decide) (by decide) (by decide) (by decide) (by decide)
      have hs9_x30 : s9.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
        hs9_other _ (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨f, evsL, hwL, hf_pc, hf_sp, hf_saved, hf_x18, haccL, hlenL, hcallsL, hsuL, houtL⟩ :=
        loop_eval e m a himg htb hmk hfit_out hdataApart hlod hmem0 hfit_part hcan_part hcanW_out
          (partCount m a) 0 0 (Nat.zero_add _) (by decide) s9 hs9_run hs9_pc hs9_mem hs9_sp
          hs9_x2 hs9_x3 hs9_x4 hs9_x5 hs9_x6 hs9_saved hs9_x18 hs9_x30
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f (evsP ++ evsL) :=
        dwalk_step_nc hrun0 hf0 rfl rfl (hs1 ▸
        dwalk_step_nc hs1_run hf1 rfl rfl (hs2 ▸
        dwalk_step_nc hs2_run hf2 rfl rfl (hs3 ▸
        dwalk_step_nc hs3_run hf3 rfl rfl (hs4 ▸
        dwalk_step_nc hs4_run hf4 rfl rfl (hs5 ▸
        dwalk_step_nc hs5_run hf5 rfl rfl (hs6 ▸
        dwalk_step_nc hs6_run hf6 rfl rfl (hs7 ▸
        dwalk_step_nc hs7_run hf7 rfl rfl (hs8 ▸
        dwalk_step_nc hs8_run hf8 rfl rfl (hs9 ▸ hwL)))))))))
      have hev0 : e.mkEvent iLdrValIdx e.state =
          ⟨e.state.pc, e.state.sp, [⟨false, addr a.validatorIndex, 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
      have hev1 : e.mkEvent (imMovzOff a.fork) s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent imMovk s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
      have hev3 : e.mkEvent imLdrOff s3 =
          ⟨s3.pc, e.state.sp, [⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]
        rw [BitVec.shiftLeft_zero, hs3_sp, hea3, hp_eq]
      have hev4 : e.mkEvent (imMovzCnt a.fork) s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent imMovk s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent imLdrCnt s6 =
          ⟨s6.pc, e.state.sp, [⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]
        rw [BitVec.shiftLeft_zero, hs6_sp, hea6, hp_eq]
      have hev7 : e.mkEvent iAddBase s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
      have hev8 : e.mkEvent iMovZeroAcc s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
      have haccP : evsP.flatMap Event.accesses =
          [⟨false, addr a.validatorIndex, 8⟩,
           ⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩,
           ⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩] := by
        simp [evsP, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
      have hlenP : evsP.length = 9 := rfl
      have hcallsP : calls e evsP = [] := by
        simp [evsP, calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
      have hsuP : stackUse e evsP = 0 :=
        stackUse_eq_zero_of_sp e evsP (by simp [evsP, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8])
      refine ⟨f, evsP ++ evsL, hwalk, ?_, ?_, ?_, ?_, hf_pc, hf_sp, hf_saved, hf_x18, houtL⟩
      · simp only [List.flatMap_append, haccP, haccL, fullAccesses, List.append_assoc]
      · simp only [List.length_append, hlenP, hlenL, Nat.add_assoc]
      · rw [calls_append, hcallsP, hcallsL, List.nil_append]
      · rw [stackUse_append e evsP evsL hsuP, hsuL]
    | minimal =>
      -- 0: ldr x3, [x1]
      have hea0 : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.validatorIndex := by
        rw [hx1, BitVec.add_zero]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrValIdx := by
        rw [hpc0, fetch_at e .minimal a.fork e.state.mem (hp_eq ▸ himg) hlod 0
          (by simp [forkPresetWords_size])]
        exact dec_n0 a.fork
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrValIdx e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 3#5 1#5 (by decide) 0#64 _ hea0 hcan_vi
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_x3_raw, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
      have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw
      have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
      have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw
      have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) := by
        rw [hs1_x3_raw]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 1: ldr x4, [x0, #offMin]
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by rw [hs1_reg 0#5 (by decide), hx0]
      have hea1 : s1.readReg64 (.gpr 0#5) + offMin a.fork =
          addr (a.state + pendingPartialWithdrawalsOffset .minimal a.fork) := by
        rw [hs1_x0, pending_off_min]
        exact addr_add_nat _ _ (by unfold Fits at hfit_off; rw [hp_eq] at hfit_off; omega)
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some (inLdrOff a.fork) := by
        rw [hs1_mem, hs1_pc, fetch_at e .minimal a.fork e.state.mem (hp_eq ▸ himg) hlod 1
          (by simp [forkPresetWords_size])]
        exact dec_n1 a.fork
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst (inLdrOff a.fork) s1 := ⟨_, rfl⟩
      have hs2_st := step_ldr_off e.prog s1 4#5 0#5 (by decide) (offMin a.fork) _ hea1
        (by rw [hs1_mem, ← hp_eq]; exact hcan_off)
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x4_raw, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
      have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (partOffset m a) := by
        rw [hs2_x4_raw, hs1_mem, ← hp_eq]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 2: ldr x5, [x0, #cntMin]
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by rw [hs2_reg 0#5 (by decide), hs1_x0]
      have hea2 : s2.readReg64 (.gpr 0#5) + cntMin a.fork =
          addr (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork) := by
        rw [hs2_x0, pending_cnt_min]
        exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp_eq] at hfit_cnt; omega)
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some (inLdrCnt a.fork) := by
        rw [hs2_mem, hs2_pc, fetch_at e .minimal a.fork e.state.mem (hp_eq ▸ himg) hlod 2
          (by simp [forkPresetWords_size])]
        exact dec_n2 a.fork
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst (inLdrCnt a.fork) s2 := ⟨_, rfl⟩
      have hs3_st := step_ldr_off e.prog s2 5#5 0#5 (by decide) (cntMin a.fork) _ hea2
        (by rw [hs2_mem, ← hp_eq]; exact hcan_cnt)
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x5_raw, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
      have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (partCount m a) := by
        rw [hs3_x5_raw, hs2_mem, ← hp_eq]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 3: add x4, x0, x4
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some iAddBase := by
        rw [hs3_mem, hs3_pc, fetch_at e .minimal a.fork e.state.mem (hp_eq ▸ himg) hlod 3
          (by simp [forkPresetWords_size])]
        exact dec_n3 a.fork
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iAddBase s3 := ⟨_, rfl⟩
      have hs4_st := step_add_shift e.prog s3 4#5 0#5 4#5 (by decide)
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x4_raw, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      have hs4_x4 : s4.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a 0) := by
        have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by rw [hs3_reg 0#5 (by decide), hs2_x0]
        have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (partOffset m a) := by
          rw [hs3_reg 4#5 (by decide), hs2_x4]
        rw [hs4_x4_raw, hs3_x0, hs3_x4]
        dsimp only [withdrawalAddr, addr]
        rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add]
      -- 4: mov x6, #0
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iMovZeroAcc := by
        rw [hs4_mem, hs4_pc, fetch_at e .minimal a.fork e.state.mem (hp_eq ▸ himg) hlod 4
          (by simp [forkPresetWords_size])]
        exact dec_n4 a.fork
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iMovZeroAcc s4 := ⟨_, rfl⟩
      have hs5_st := step_movz e.prog s4 6#5 (by decide) 0#16
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x6_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs5_pc_raw, hs4_pc, hp_eq]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hs5_other : ∀ j : BitVec 5, j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 →
          s5.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
        intro j hj3 hj4 hj5 hj6
        rw [hs5_reg j hj6, hs4_reg j hj4, hs3_reg j hj5, hs2_reg j hj4, hs1_reg j hj3]
      let evsP := [e.mkEvent iLdrValIdx e.state, e.mkEvent (inLdrOff a.fork) s1,
        e.mkEvent (inLdrCnt a.fork) s2, e.mkEvent iAddBase s3, e.mkEvent iMovZeroAcc s4]
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by
        rw [hs5_other 2#5 (by decide) (by decide) (by decide) (by decide), hx2]
      have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorIndexVal m a) := by
        rw [hs5_reg 3#5 (by decide), hs4_reg 3#5 (by decide), hs3_reg 3#5 (by decide),
          hs2_reg 3#5 (by decide), hs1_x3]
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a 0) := by
        rw [hs5_reg 4#5 (by decide), hs4_x4]
      have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (partCount m a) := by
        rw [hs5_reg 5#5 (by decide), hs4_reg 5#5 (by decide), hs3_x5]
      have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 0 := by rw [hs5_x6_raw]; rfl
      have hs5_saved : ∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        exact hs5_other _ hne3 hne4 hne5 hne6
      have hs5_x18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        hs5_other _ (by decide) (by decide) (by decide) (by decide)
      have hs5_x30 : s5.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
        hs5_other _ (by decide) (by decide) (by decide) (by decide)
      obtain ⟨f, evsL, hwL, hf_pc, hf_sp, hf_saved, hf_x18, haccL, hlenL, hcallsL, hsuL, houtL⟩ :=
        loop_eval e m a himg htb hmk hfit_out hdataApart hlod hmem0 hfit_part hcan_part hcanW_out
          (partCount m a) 0 0 (Nat.zero_add _) (by decide) s5 hs5_run hs5_pc hs5_mem hs5_sp
          hs5_x2 hs5_x3 hs5_x4 hs5_x5 hs5_x6 hs5_saved hs5_x18 hs5_x30
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f (evsP ++ evsL) :=
        dwalk_step_nc hrun0 hf0 rfl rfl (hs1 ▸
        dwalk_step_nc hs1_run hf1 rfl rfl (hs2 ▸
        dwalk_step_nc hs2_run hf2 rfl rfl (hs3 ▸
        dwalk_step_nc hs3_run hf3 rfl rfl (hs4 ▸
        dwalk_step_nc hs4_run hf4 rfl rfl (hs5 ▸ hwL)))))
      have hev0 : e.mkEvent iLdrValIdx e.state =
          ⟨e.state.pc, e.state.sp, [⟨false, addr a.validatorIndex, 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
      have hev1 : e.mkEvent (inLdrOff a.fork) s1 =
          ⟨s1.pc, e.state.sp, [⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea1, hp_eq]
      have hev2 : e.mkEvent (inLdrCnt a.fork) s2 =
          ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs2_sp, hea2, hp_eq]
      have hev3 : e.mkEvent iAddBase s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev4 : e.mkEvent iMovZeroAcc s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have haccP : evsP.flatMap Event.accesses =
          [⟨false, addr a.validatorIndex, 8⟩,
           ⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩,
           ⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩] := by
        simp [evsP, hev0, hev1, hev2, hev3, hev4]
      have hlenP : evsP.length = 5 := rfl
      have hcallsP : calls e evsP = [] := by
        simp [evsP, calls, hev0, hev1, hev2, hev3, hev4]
      have hsuP : stackUse e evsP = 0 :=
        stackUse_eq_zero_of_sp e evsP (by simp [evsP, hev0, hev1, hev2, hev3, hev4])
      refine ⟨f, evsP ++ evsL, hwalk, ?_, ?_, ?_, ?_, hf_pc, hf_sp, hf_saved, hf_x18, houtL⟩
      · simp only [List.flatMap_append, haccP, haccL, fullAccesses, List.append_assoc]
      · simp only [List.length_append, hlenP, hlenL, Nat.add_assoc]
      · rw [calls_append, hcallsP, hcallsL, List.nil_append]
      · rw [stackUse_append e evsP evsL hsuP, hsuL]
  rcases hmain_walk with ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack,
    hf_pc, hf_sp, hf_saved, hf_x18, houtL⟩
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_saved, hf_x18⟩
  cases hres : loopOutcome m a 0 0 (partCount m a) with
  | some total =>
    have hacc_raw := hacc_full
    unfold fullAccesses at hacc_raw
    rw [hres] at houtL hacc_raw
    obtain ⟨htotal_lt, hf_x0, hf_mem⟩ := houtL
    have hst : (project e f evs).status = Status.OK := by
      dsimp only [project, Status.OK, argReg]; rw [hf_x0]; rfl
    have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
      change GetPendingBalanceToWithdraw.result m a _ _
      rw [result_eq_loopOutcome, hres]
      refine ⟨hst, htotal_lt, ?_⟩
      change u64At (fun p => f.mem.read8 p) a.out = total
      rw [hf_mem]
      exact (readLE_write64 e.state.mem a.out (BitVec.ofNat 64 total) hfit_out).trans
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotal_lt])
    have hguar_writes : ∀ p ∈ (project e f evs).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | htail
      · rcases hpro with (rfl | rfl | rfl) | hlp
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · have hw := loopAccessesAcc_writes_empty m a (partCount m a) 0 0 acc hlp
          rw [hw] at hacc_w; simp at hacc_w
      · rw [htail] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hfit_out hj)
    have hguar_reads : ∀ p ∈ (project e f evs).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | htail
      · rcases hpro with (rfl | rfl | rfl) | hlp
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_of_add hfit_vi hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          rw [addr_add_nat _ j (by unfold Fits at hfit_off; omega)]
          exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          rw [addr_add_nat _ j (by unfold Fits at hfit_cnt; omega)]
          exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj))
        · exact Or.inl (Or.inr (Or.inl (loopAccessesAcc_reads_subset m a (partCount m a) 0 0 acc
            (Nat.zero_add _) hfit_part hlp p hp_acc)))
      · rw [htail] at hacc_r; simp at hacc_r
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e f evs).after p = m p := by
      intro p hnw _ _
      change f.mem.read8 p = m p
      rw [hf_mem, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem0 p]
    have hsteps : evs.length ≤ stepBound m a := by
      have hlp := loopSteps_le m a (partCount m a) 0 0
      rw [hres] at hlp; dsimp only at hlp
      have hlen_raw := hlen_full
      rw [hres] at hlen_raw; dsimp only at hlen_raw
      dsimp only [stepBound]
      cases hp2 : a.preset <;> rw [hp2] at hlen_raw <;> dsimp only at hlen_raw
      · exact Nat.le_trans (Nat.le_of_eq hlen_raw) (by
          calc 9 + loopSteps m a 0 0 (partCount m a) + 3
              ≤ 9 + (1 + 10 * partCount m a) + 3 := Nat.add_le_add_right (Nat.add_le_add_left hlp 9) 3
            _ = 13 + 10 * partCount m a := by omega)
      · exact Nat.le_trans (Nat.le_of_eq hlen_raw) (by
          calc 5 + loopSteps m a 0 0 (partCount m a) + 3
              ≤ 5 + (1 + 10 * partCount m a) + 3 := Nat.add_le_add_right (Nat.add_le_add_left hlp 5) 3
            _ ≤ 13 + 10 * partCount m a := by omega)
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hguar_result
        writes := hguar_writes
        reads := hguar_reads
        unchanged := hguar_unchanged
        rollback := fun hnz _ => absurd hst hnz
        noFailedEffects := fun hnz => absurd hst hnz
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetPendingBalanceToWithdraw.spec]
        stack := by simp [project, hstack, spec, GetPendingBalanceToWithdraw.spec]
        steps := by simp only [project]; exact hsteps }
    exact ⟨f, evs, hwalk, hacc_full, by rw [hlen_full, hres], hsteps, hcalls, hstack, hguar, hret⟩
  | none =>
    have hacc_raw := hacc_full
    unfold fullAccesses at hacc_raw
    rw [hres] at houtL hacc_raw
    obtain ⟨hf_x0, hf_mem⟩ := houtL
    have hst : (project e f evs).status = Status.INVALID_OVERFLOW := by
      dsimp only [project, Status.INVALID_OVERFLOW, argReg]; rw [hf_x0]; rfl
    have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
      change GetPendingBalanceToWithdraw.result m a _ _
      rw [result_eq_loopOutcome, hres]
      refine ⟨hst, fun i _ => ?_⟩
      change f.mem.read8 (addr (a.out + i)) = m (addr (a.out + i))
      rw [hf_mem, hmem0]
    have hguar_writes : ∀ p ∈ (project e f evs).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.append_nil] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, _⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with (rfl | rfl | rfl) | hlp
      · simp at hacc_w
      · simp at hacc_w
      · simp at hacc_w
      · have hw := loopAccessesAcc_writes_empty m a (partCount m a) 0 0 acc hlp
        rw [hw] at hacc_w; simp at hacc_w
    have hguar_reads : ∀ p ∈ (project e f evs).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.append_nil] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, _⟩, hp_acc⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with (rfl | rfl | rfl) | hlp
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inr (Or.inr (within_of_add hfit_vi hj)))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hfit_off; omega)]
        exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hfit_cnt; omega)]
        exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj))
      · exact Or.inl (Or.inr (Or.inl (loopAccessesAcc_reads_subset m a (partCount m a) 0 0 acc
          (Nat.zero_add _) hfit_part hlp p hp_acc)))
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e f evs).after p = m p := by
      intro p _ _ _
      change f.mem.read8 p = m p
      rw [hf_mem, hmem0 p]
    have hsteps : evs.length ≤ stepBound m a := by
      have hlp := loopSteps_le m a (partCount m a) 0 0
      rw [hres] at hlp; dsimp only at hlp
      have hlen_raw := hlen_full
      rw [hres] at hlen_raw; dsimp only at hlen_raw
      dsimp only [stepBound]
      cases hp2 : a.preset <;> rw [hp2] at hlen_raw <;> dsimp only at hlen_raw
      · exact Nat.le_trans (Nat.le_of_eq hlen_raw) (by
          calc 9 + loopSteps m a 0 0 (partCount m a) + 2
              ≤ 9 + (10 * partCount m a) + 2 := Nat.add_le_add_right (Nat.add_le_add_left hlp 9) 2
            _ ≤ 13 + 10 * partCount m a := by omega)
      · exact Nat.le_trans (Nat.le_of_eq hlen_raw) (by
          calc 5 + loopSteps m a 0 0 (partCount m a) + 2
              ≤ 5 + (10 * partCount m a) + 2 := Nat.add_le_add_right (Nat.add_le_add_left hlp 5) 2
            _ ≤ 13 + 10 * partCount m a := by omega)
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hguar_result
        writes := hguar_writes
        reads := hguar_reads
        unchanged := hguar_unchanged
        rollback := fun _ _ hf => False.elim hf
        noFailedEffects := fun _ => rfl
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetPendingBalanceToWithdraw.spec]
        stack := by simp [project, hstack, spec, GetPendingBalanceToWithdraw.spec]
        steps := by simp only [project]; exact hsteps }
    exact ⟨f, evs, hwalk, hacc_full, by rw [hlen_full, hres], hsteps, hcalls, hstack, hguar, hret⟩

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, _, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  obtain ⟨hb, ht, _, hsb, _, hsp, _⟩ := hpub
  have hpred : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    simp only [stack, image, hb, ht, hsp, hsb]
  simp only [dataBytes, hacc, hpred]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', evs₁, hwalk₁, hacc₁, hlen₁, _, hcalls₁, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs₂, hwalk₂, hacc₂, hlen₂, _, hcalls₂, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1, hw1, hproj1⟩
  rcases hexec2 with ⟨evs2, hw2, hproj2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₁ hw1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₂ hw2
  rw [hproj1, hproj2]
  obtain ⟨_, _, hfit_st, _, _, hfit_part, _, hfit_vi, _, _, _, _, _⟩ := hent1
  have hvi_eq : validatorIndexVal m₁ a = validatorIndexVal m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    rw [← addr_add_nat _ j (by unfold Fits at hfit_vi; omega)]
    exact hmem_agree _ (Or.inr (Or.inr (within_of_add hfit_vi hj))) id
  have hpart_eq : partOffset m₁ a = partOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj)) id
  have hcnt_eq : partCount m₁ a = partCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj)) id
  have hwa_eq : ∀ i, withdrawalAddr m₁ a i = withdrawalAddr m₂ a i := by
    intro i; unfold withdrawalAddr; rw [hpart_eq]
  have hevi_eq : ∀ i < partCount m₁ a, entryValidatorIndex m₁ a i = entryValidatorIndex m₂ a i := by
    intro i hi
    unfold entryValidatorIndex; rw [hwa_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_withdrawal_field m₁ a hfit_part hi withdrawalValidatorIndexOffset (by decide) j hj
      rwa [hwa_eq i] at hw))) id
  have heamt_eq : ∀ i < partCount m₁ a, entryAmount m₁ a i = entryAmount m₂ a i := by
    intro i hi
    unfold entryAmount; rw [hwa_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_withdrawal_field m₁ a hfit_part hi withdrawalAmountOffset (by decide) j hj
      rwa [hwa_eq i] at hw))) id
  have hloop_eq : ∀ rem acc idx, idx + rem = partCount m₁ a →
      loopOutcome m₁ a acc idx rem = loopOutcome m₂ a acc idx rem ∧
      loopAccessesAcc m₁ a acc idx rem = loopAccessesAcc m₂ a acc idx rem ∧
      loopSteps m₁ a acc idx rem = loopSteps m₂ a acc idx rem := by
    intro rem
    induction rem with
    | zero => intro acc idx _; simp [loopOutcome, loopAccessesAcc, loopSteps]
    | succ rem ih =>
      intro acc idx hsum
      have hi : idx < partCount m₁ a := by omega
      dsimp only [loopOutcome, loopAccessesAcc, loopSteps]
      rw [hevi_eq idx hi, hvi_eq, heamt_eq idx hi, hwa_eq idx]
      by_cases hm : entryValidatorIndex m₂ a idx = validatorIndexVal m₂ a
      · simp only [hm, ↓reduceIte]
        by_cases hs : acc + entryAmount m₂ a idx < 2 ^ 64
        · have ⟨ihO, ihA, ihS⟩ := ih (acc + entryAmount m₂ a idx) (idx + 1) (by omega)
          simp only [hs, ↓reduceIte, ihO, ihA, ihS, and_self]
        · simp [hs]
      · have ⟨ihO, ihA, ihS⟩ := ih acc (idx + 1) (by omega)
        simp only [hm, ↓reduceIte, ihO, ihA, ihS, and_self]
  obtain ⟨hlO, hlA, hlS⟩ := hloop_eq (partCount m₁ a) 0 0 (by omega)
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [hlO, hlA, ← hcnt_eq]
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, hfull_eq]
  have hreads : (project e₁ f₁' evs₁).reads = (project e₂ f₂' evs₂).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs₁ evs₂ hacc_eq
  have hwrites : (project e₁ f₁' evs₁).writes = (project e₂ f₂' evs₂).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs₁ evs₂ hacc_eq
  have hcalls : (project e₁ f₁' evs₁).calls = (project e₂ f₂' evs₂).calls := by
    dsimp only [project]; rw [hcalls₁, hcalls₂]
  have hsteps : (project e₁ f₁' evs₁).steps = (project e₂ f₂' evs₂).steps := by
    dsimp only [project]
    rw [hlen₁, hlen₂, hlS, hlO, hcnt_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (forkPresetWords .minimal .electra).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x103000) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + pendingPartialWithdrawalsOffset .minimal .electra))
    (BitVec.ofNat 64 0x3000)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, .electra, 0x100000, 0x200000, 0x300000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    (((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.validatorIndex)).write 2#5 (addr a.out)
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      mem := nvMem
      status := .Running }
  let e : Env :=
    { base := base
      textBytes := 4 * (forkPresetWords .minimal .electra).size
      prog := nvProg
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0
      state := s }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded 0x400000#64 (forkPresetWords .minimal .electra) (by decide) (by decide)
  have hLoaded : nvProg.CodeLoaded nvMem := by
    have hbase : nvProg.CodeLoaded nvBaseMem := by
      unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
      obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
      refine ⟨hal, hfit, fun i hi => ?_⟩
      have hlen : nvProg.code.length = 80 := by
        dsimp only [nvProg]; rw [ofWords_code_length, Array.length_toList]; decide
      have hi80 : i < 80 := by rw [hlen] at hi; exact hi
      have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
        change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
      have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x103000) ∨
          (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008) ∨
          (0x300000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x300008)) := by
        rw [haddr]; omega
      have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
          nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
        dsimp only [nvBaseMem]; rw [ite_eq_right hnot]
      change nvBaseMem.read8 _ = nvProg.code[i] ∧ nvBaseMem.perm _ = some Perm.rx ∧ nvBaseMem.isLazyFree _ = false
      simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
      exact hbytes i hi
    apply @codeLoaded_write64_outside nvProg base nvBaseMem 80 hbase rfl
      (by dsimp only [nvProg]; rw [ofWords_code_length, Array.length_toList]; decide)
      (0x100000 + pendingPartialWithdrawalsOffset .minimal .electra) (BitVec.ofNat 64 0x3000)
      (by unfold Fits pendingPartialWithdrawalsOffset; decide)
    intro p hp hw
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 80 at hw
    unfold Within pendingPartialWithdrawalsOffset at hp
    change 0x100000 + 10440 ≤ p.toNat ∧ p.toNat < 0x100000 + 10440 + 8 at hp
    omega
  have hpart_val : partOffset (fun p => nvMem.read8 p) a = 0x3000 := by
    dsimp only [partOffset, nvMem, a]
    exact (readLE_write64 nvBaseMem (0x100000 + pendingPartialWithdrawalsOffset .minimal .electra)
      (BitVec.ofNat 64 0x3000) (by unfold Fits pendingPartialWithdrawalsOffset; decide)).trans (by decide)
  have hcnt_val : partCount (fun p => nvMem.read8 p) a = 0 := by
    have hdisj : ∀ j < 8, ¬Within (0x100000 + pendingPartialWithdrawalsOffset .minimal .electra) 8
        (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) := by
      intro j hj hw
      dsimp only [Within, addr] at hw
      have hcnt_off : pendingPartialWithdrawalsCountOffset .minimal .electra = 10448 := by decide
      have hoff_off : pendingPartialWithdrawalsOffset .minimal .electra = 10440 := by decide
      rw [hcnt_off, hoff_off] at hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
      omega
    have heq : u64At (fun p => nvMem.read8 p) (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra) =
        u64At (fun p => nvBaseMem.read8 p) (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra) := by
      apply u64At_eq_of_agree
      intro j hj
      exact read8_write64_outside nvBaseMem _ (by unfold Fits pendingPartialWithdrawalsOffset; decide) _ _ (hdisj j hj)
    have hbase0 : u64At (fun p => nvBaseMem.read8 p) (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra) = 0 := by
      have hb : ∀ j < 8, nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) = 0#8 := by
        intro j hj
        have hcnt_off : pendingPartialWithdrawalsCountOffset .minimal .electra = 10448 := by decide
        have hm : 0x100000 ≤ (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + j)).toNat ∧
            (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + j)).toNat < 0x103000 := by
          dsimp only [addr]; rw [hcnt_off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hcell : nvBaseMem.cells (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) =
            some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; rw [ite_eq_left (Or.inl hm)]
        simp [Arm64.Memory.read8, hcell]
      change readLE (fun p => nvBaseMem.read8 p) (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra) 8 = 0
      simp only [readLE, byteAt]
      have hb0 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra)) = 0#8 := by
        simpa using hb 0 (by omega)
      have hb1 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1)) = 0#8 := hb 1 (by omega)
      have hb2 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1 + 1)) = 0#8 := hb 2 (by omega)
      have hb3 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1 + 1 + 1)) = 0#8 := hb 3 (by omega)
      have hb4 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1 + 1 + 1 + 1)) = 0#8 := hb 4 (by omega)
      have hb5 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 5 (by omega)
      have hb6 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 6 (by omega)
      have hb7 : nvBaseMem.read8 (addr (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 7 (by omega)
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      decide
    change u64At (fun p => nvMem.read8 p) (0x100000 + pendingPartialWithdrawalsCountOffset .minimal .electra) = 0
    rw [heq, hbase0]
  have hv : ⟨none, .minimal, some .electra, 2⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .electra, 2⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_, ⟨_, hv, rfl, rfl, himg⟩⟩
  · refine ⟨rfl, by decide, by unfold Fits beaconStateMinBytes; decide, ?_, ?_, ?_,
      by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      Or.inr (by unfold beaconStateMinBytes; decide), ?_, Or.inr (by decide)⟩
    · rw [hpart_val]
    · rw [hpart_val]; unfold beaconStateMinBytes; decide
    · rw [hpart_val, hcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hpart_val, hcnt_val]; right; dsimp only [a]; decide
  · refine ⟨⟨_, hv, himg⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 80 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetPendingBalanceToWithdraw.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetPendingBalanceToWithdraw.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400050 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x103000) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by
            rcases hp with h1 | h2 | h3
            · left
              unfold Within at h1
              have hmin : beaconStateMinBytes .minimal .electra ≤ 0x3000 := by decide
              change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal .electra at h1
              omega
            · left; unfold Within at h2; rw [hpart_val, hcnt_val] at h2; omega
            · right; left; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at h3; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp only [Arm64.Memory.perm, hcell]; decide
          · simp only [Arm64.Memory.isLazyFree, hcell]; rfl
        writePerm := fun p hp => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hp
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x103000) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := Or.inr (Or.inr hp)
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp only [Arm64.Memory.perm, hcell]; decide
          · simp only [Arm64.Memory.isLazyFree, hcell]; rfl }

end Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw

namespace Lantern.ARM64.lantern_get_pending_balance_to_withdraw

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPendingBalanceToWithdraw.Args :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetPendingBalanceToWithdraw.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw.stepBound

theorem equal : Lantern.Reference.GetPendingBalanceToWithdraw.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw.equal

theorem publicTrace : Lantern.Reference.GetPendingBalanceToWithdraw.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetPendingBalanceToWithdraw.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw.nonVacuity

end Lantern.ARM64.lantern_get_pending_balance_to_withdraw

