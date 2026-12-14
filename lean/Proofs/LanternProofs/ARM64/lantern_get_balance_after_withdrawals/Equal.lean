import LanternReference.GetBalanceAfterWithdrawals
import LanternModels.ARM64.lantern_get_balance_after_withdrawalsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal equivalence proof (`spec.Equal`, `spec.PublicTrace`, `nonVacuity`) for
`lantern_get_balance_after_withdrawals` on ARM64 (`Armv8.0-A`, AAPCS64) across all
10 `(preset, fork)` variants (`capella..gloas` × `mainnet`/`minimal`, 3 OS targets).
-/
namespace Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_balance_after_withdrawals
open Lantern.Reference
open Lantern.Reference.GetBalanceAfterWithdrawals
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBalanceAfterWithdrawals.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (match a.preset with | .mainnet => 18 | .minimal => 14) + 10 * withdrawalsCount m a

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def variantWords (v : Variant) : Array (BitVec 32) :=
  match v.imageIdx with
  | 0 => words0
  | _ => words1

def presetWords (p : Preset) : Array (BitVec 32) :=
  match p with
  | .mainnet => words0
  | .minimal => words1

private theorem words0_size : words0.size = 29 := rfl
private theorem words1_size : words1.size = 25 := rfl

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 29 | .minimal => 25 := by
  cases p <;> decide

theorem relocs_empty : relocations0 = [] ∧ relocations1 = [] := ⟨rfl, rfl⟩

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 4 * (variantWords v).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private theorem variantWords_eq_presetWords {v : Variant} (hv : v ∈ variants)
    {p : Preset} (hp : v.preset = p) : variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; rfl

/-! ### Decoded Machine Instructions -/

@[reducible] private def iLdrValIdx : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iLdrWdrCnt : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 2#5) 0x10#64)
@[reducible] private def iAddWdrPtr : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 6#5) (.gpr 2#5) 0x18#12 false
@[reducible] private def iMovZeroSum : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0
@[reducible] private def iCbzLoop : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x28#64
@[reducible] private def iLdrWdrVal : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 6#5) 0x8#64)
@[reducible] private def iCmpVal : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 4#5) .LSL 0
@[reducible] private def iBneNext : Arm64.Instr := .bCond .NE 0x10#64
@[reducible] private def iLdrWdrAmt : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 6#5) 0x28#64)
@[reducible] private def iAddsSum : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 7#5) (.gpr 7#5) (.gpr 8#5) .LSL 0
@[reducible] private def iBcsErr (p : Preset) : Arm64.Instr :=
  .bCond .CS (match p with | .mainnet => 0x44#64 | .minimal => 0x34#64)
@[reducible] private def iAddWdrStep : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 6#5) (.gpr 6#5) 0x30#12 false
@[reducible] private def iSubRem : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 1#12 false
@[reducible] private def iBLoop : Arm64.Instr := .b 0xffffffffffffffdc#64

-- Mainnet-only balances PartRef load (`words0` indices 14..19)
@[reducible] private def imMovzOff : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x138#16 0
@[reducible] private def imMovkOff : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def imLdrOff : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x140#16 0
@[reducible] private def imMovkCnt : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def imLdrCnt : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal-only balances PartRef load (`words1` indices 14..15)
@[reducible] private def inLdrOff : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x1138#64)
@[reducible] private def inLdrCnt : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x1140#64)

-- Shared tail (`words0` indices 20..28, `words1` indices 16..24)
@[reducible] private def itAddBase : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0
@[reducible] private def itLdrBal : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.RegOffset (.gpr 8#5) (.gpr 4#5) .UXTX 3)
@[reducible] private def itSubsBal : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 8#5) (.gpr 8#5) (.gpr 7#5) .LSL 0
@[reducible] private def itBccErr : Arm64.Instr := .bCond .CC 0x10#64
@[reducible] private def itStrOut : Arm64.Instr := .str .X64 (.gpr 8#5) (.Offset (.gpr 3#5) 0#64)
@[reducible] private def itMovOk : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def itRetOk : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def itMovErr : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
@[reducible] private def itRetErr : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_mainnet :
    Arm64.decode words0[0] = some iLdrValIdx ∧
    Arm64.decode words0[1] = some iLdrWdrCnt ∧
    Arm64.decode words0[2] = some iAddWdrPtr ∧
    Arm64.decode words0[3] = some iMovZeroSum ∧
    Arm64.decode words0[4] = some iCbzLoop ∧
    Arm64.decode words0[5] = some iLdrWdrVal ∧
    Arm64.decode words0[6] = some iCmpVal ∧
    Arm64.decode words0[7] = some iBneNext ∧
    Arm64.decode words0[8] = some iLdrWdrAmt ∧
    Arm64.decode words0[9] = some iAddsSum ∧
    Arm64.decode words0[10] = some (iBcsErr .mainnet) ∧
    Arm64.decode words0[11] = some iAddWdrStep ∧
    Arm64.decode words0[12] = some iSubRem ∧
    Arm64.decode words0[13] = some iBLoop ∧
    Arm64.decode words0[14] = some imMovzOff ∧
    Arm64.decode words0[15] = some imMovkOff ∧
    Arm64.decode words0[16] = some imLdrOff ∧
    Arm64.decode words0[17] = some imMovzCnt ∧
    Arm64.decode words0[18] = some imMovkCnt ∧
    Arm64.decode words0[19] = some imLdrCnt ∧
    Arm64.decode words0[20] = some itAddBase ∧
    Arm64.decode words0[21] = some itLdrBal ∧
    Arm64.decode words0[22] = some itSubsBal ∧
    Arm64.decode words0[23] = some itBccErr ∧
    Arm64.decode words0[24] = some itStrOut ∧
    Arm64.decode words0[25] = some itMovOk ∧
    Arm64.decode words0[26] = some itRetOk ∧
    Arm64.decode words0[27] = some itMovErr ∧
    Arm64.decode words0[28] = some itRetErr := by
  decide

private theorem dec_minimal :
    Arm64.decode words1[0] = some iLdrValIdx ∧
    Arm64.decode words1[1] = some iLdrWdrCnt ∧
    Arm64.decode words1[2] = some iAddWdrPtr ∧
    Arm64.decode words1[3] = some iMovZeroSum ∧
    Arm64.decode words1[4] = some iCbzLoop ∧
    Arm64.decode words1[5] = some iLdrWdrVal ∧
    Arm64.decode words1[6] = some iCmpVal ∧
    Arm64.decode words1[7] = some iBneNext ∧
    Arm64.decode words1[8] = some iLdrWdrAmt ∧
    Arm64.decode words1[9] = some iAddsSum ∧
    Arm64.decode words1[10] = some (iBcsErr .minimal) ∧
    Arm64.decode words1[11] = some iAddWdrStep ∧
    Arm64.decode words1[12] = some iSubRem ∧
    Arm64.decode words1[13] = some iBLoop ∧
    Arm64.decode words1[14] = some inLdrOff ∧
    Arm64.decode words1[15] = some inLdrCnt ∧
    Arm64.decode words1[16] = some itAddBase ∧
    Arm64.decode words1[17] = some itLdrBal ∧
    Arm64.decode words1[18] = some itSubsBal ∧
    Arm64.decode words1[19] = some itBccErr ∧
    Arm64.decode words1[20] = some itStrOut ∧
    Arm64.decode words1[21] = some itMovOk ∧
    Arm64.decode words1[22] = some itRetOk ∧
    Arm64.decode words1[23] = some itMovErr ∧
    Arm64.decode words1[24] = some itRetErr := by
  decide

@[simp] private def sharedInstr (p : Preset) (k : Nat) : Arm64.Instr :=
  match k with
  | 0 => iLdrValIdx
  | 1 => iLdrWdrCnt
  | 2 => iAddWdrPtr
  | 3 => iMovZeroSum
  | 4 => iCbzLoop
  | 5 => iLdrWdrVal
  | 6 => iCmpVal
  | 7 => iBneNext
  | 8 => iLdrWdrAmt
  | 9 => iAddsSum
  | 10 => iBcsErr p
  | 11 => iAddWdrStep
  | 12 => iSubRem
  | _ => iBLoop

@[simp] private def tailInstr (j : Nat) : Arm64.Instr :=
  match j with
  | 0 => itAddBase
  | 1 => itLdrBal
  | 2 => itSubsBal
  | 3 => itBccErr
  | 4 => itStrOut
  | 5 => itMovOk
  | 6 => itRetOk
  | 7 => itMovErr
  | _ => itRetErr

private def tailIdx (p : Preset) (j : Nat) : Nat :=
  (match p with | .mainnet => 20 | .minimal => 16) + j

private theorem base_tail_step (base : BitVec 64) (p : Preset) (j : Nat) :
    base + BitVec.ofNat 64 (4 * tailIdx p j) + 4#64 =
      base + BitVec.ofNat 64 (4 * tailIdx p (j + 1)) := by
  cases p <;> simp only [tailIdx] <;> bv_omega

private theorem base_tail_bcc (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * tailIdx p 3) + 0x10#64 =
      base + BitVec.ofNat 64 (4 * tailIdx p 7) := by
  cases p <;> simp only [tailIdx] <;> bv_omega

private theorem base_tail_start (base : BitVec 64) (p : Preset) :
    (match p with | .mainnet => base + 0x4c#64 + 4#64 | .minimal => base + 0x3c#64 + 4#64) =
      base + BitVec.ofNat 64 (4 * tailIdx p 0) := by
  cases p <;> simp only [tailIdx] <;> bv_omega

private theorem base_add_eq (base x y z : BitVec 64) (h : x + y = z) :
    base + x + y = base + z := by
  subst h; bv_omega

private theorem base_loop_bcs_err (base : BitVec 64) (p : Preset) :
    base + 0x28#64 + (match p with | .mainnet => 0x44#64 | .minimal => 0x34#64) =
      base + BitVec.ofNat 64 (4 * tailIdx p 7) := by
  cases p <;> simp only [tailIdx] <;> bv_omega

private theorem fetch_shared {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {k : Nat} (hk : k < 14) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m (base + BitVec.ofNat 64 (4 * k)) =
      some (sharedInstr p k) := by
  have hsz : k < (presetWords p).size := by
    cases p <;> simp only [presetWords, words0_size, words1_size] <;> omega
  have hf := fetch_word_at base (presetWords p) m hload ⟨k, hsz⟩
  rw [hf]
  cases p
  · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec_mainnet.1
    · exact dec_mainnet.2.1
    · exact dec_mainnet.2.2.1
    · exact dec_mainnet.2.2.2.1
    · exact dec_mainnet.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec_minimal.1
    · exact dec_minimal.2.1
    · exact dec_minimal.2.2.1
    · exact dec_minimal.2.2.2.1
    · exact dec_minimal.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem fetch_tail {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 9) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * tailIdx p j)) =
      some (tailInstr j) := by
  have hsz : tailIdx p j < (presetWords p).size := by
    cases p <;> simp only [presetWords, words0_size, words1_size, tailIdx] <;> omega
  have hf := fetch_word_at base (presetWords p) m hload ⟨tailIdx p j, hsz⟩
  rw [hf]
  cases p
  · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem fetch_mainnet {base : BitVec 64} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base words0.toList).CodeLoaded m) :
    (Arm64.Program.ofWords base words0.toList).fetchMem m (base + 0x38#64) = some imMovzOff ∧
    (Arm64.Program.ofWords base words0.toList).fetchMem m (base + 0x3c#64) = some imMovkOff ∧
    (Arm64.Program.ofWords base words0.toList).fetchMem m (base + 0x40#64) = some imLdrOff ∧
    (Arm64.Program.ofWords base words0.toList).fetchMem m (base + 0x44#64) = some imMovzCnt ∧
    (Arm64.Program.ofWords base words0.toList).fetchMem m (base + 0x48#64) = some imMovkCnt ∧
    (Arm64.Program.ofWords base words0.toList).fetchMem m (base + 0x4c#64) = some imLdrCnt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (fetch_word_at base words0 m hload ⟨14, by decide⟩).trans dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa using (fetch_word_at base words0 m hload ⟨15, by decide⟩).trans dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa using (fetch_word_at base words0 m hload ⟨16, by decide⟩).trans dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa using (fetch_word_at base words0 m hload ⟨17, by decide⟩).trans dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa using (fetch_word_at base words0 m hload ⟨18, by decide⟩).trans dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa using (fetch_word_at base words0 m hload ⟨19, by decide⟩).trans dec_mainnet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem fetch_minimal {base : BitVec 64} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base words1.toList).CodeLoaded m) :
    (Arm64.Program.ofWords base words1.toList).fetchMem m (base + 0x38#64) = some inLdrOff ∧
    (Arm64.Program.ofWords base words1.toList).fetchMem m (base + 0x3c#64) = some inLdrCnt := by
  refine ⟨?_, ?_⟩
  · simpa using (fetch_word_at base words1 m hload ⟨14, by decide⟩).trans dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa using (fetch_word_at base words1 m hload ⟨15, by decide⟩).trans dec_minimal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ### BitVec & Arithmetic Lemmas -/

private theorem addWithCarry64_sub_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65,
    show (1#65 : BitVec 65).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = (x - y).toNat
  rw [BitVec.truncate, BitVec.toNat_setWidth, addWithCarry64_sub_sum x y, BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  by_cases hle : y.toNat ≤ x.toNat
  · have h1 : 2 ^ 64 + x.toNat - y.toNat = 2 ^ 64 + (x.toNat - y.toNat) := by omega
    have h2 : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + (x.toNat - y.toNat) := by omega
    rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have h1 : 2 ^ 64 + x.toNat - y.toNat = 2 ^ 64 - y.toNat + x.toNat := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y :=
    addWithCarry64_sub_res x y
  rw [hres]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0#64 := fun h => hxy (by bv_omega)
    simp [hxy, hne]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  rw [BitVec.msb_eq_decide, addWithCarry64_sub_sum x y]
  have hx := x.isLt
  have hy := y.isLt
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem codeLoaded_write64 {base : BitVec 64} {words : Array (BitVec 32)}
    {mem : Arm64.Memory} {out : Nat}
    (hload : (Arm64.Program.ofWords base words.toList).CodeLoaded mem)
    (hfit_out : Fits out 8)
    (hdisj : ∀ p, Within out 8 p → ¬Within base.toNat (4 * words.size) p)
    (v : BitVec 64) :
    (Arm64.Program.ofWords base words.toList).CodeLoaded (mem.write64 (addr out) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨halign, hfit, hcells⟩ := hload
  have hlen : (Arm64.Program.ofWords base words.toList).code.length = 4 * words.size := by
    simpa [Array.length_toList] using ofWords_code_length base words.toList
  change base.toNat + (Arm64.Program.ofWords base words.toList).code.length ≤ 2 ^ 64 at hfit
  rw [hlen] at hfit
  refine ⟨halign, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  have hnot : ¬Within out 8 (base + BitVec.ofNat 64 i) := by
    intro hw
    apply hdisj _ hw
    change base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < base.toNat + 4 * words.size
    have hi_lt : i < 4 * words.size := by rw [← hlen]; exact hi
    have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; omega
  rcases hcells i hi with ⟨hr, hp, hlf⟩
  exact ⟨(read8_write64_outside mem out hfit_out v _ hnot).trans hr,
    by rw [perm_write64]; exact hp,
    isLazyFree_write64_false mem (addr out) _ v hlf⟩

/-! ### Instruction Step Lemmas -/

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (rn : BitVec 5) (off ea : BitVec 64)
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

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (rn rm : BitVec 5) (shift : Nat) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< shift) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX shift)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX shift) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea (s.readReg64 (.gpr rt)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false,
    Arm64.State.advancePC, Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn : BitVec 5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_sub_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn : BitVec 5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsub := addWithCarry64_sub_res (s.readReg64 (.gpr rn)) (imm12.zeroExtend 64)
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, Arm64.State.readReg, Arm64.State.writeReg]
    rw [hsub]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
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

private theorem step_adds_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      ite_true, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, addWithCarry64_false_c _ _, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_subs_xzr (prog : Arm64.Program) (s : Arm64.State)
    (rn rm : BitVec 5) :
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
  exact ⟨rfl, rfl, rfl, rfl, addWithCarry64_sub_z _ _, fun _ => rfl⟩

private theorem step_subs_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm) ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      addWithCarry64_sub_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, addWithCarry64_sub_c _ _, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (hw : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 hw) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = (imm16.zeroExtend 64) <<< hw ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 hw) s =
      (s.writeReg64 (.gpr rd) ((imm16.zeroExtend 64) <<< hw)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (hw : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 hw) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< hw)) ||| ((imm16.zeroExtend 64) <<< hw)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 hw) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< hw)) ||| ((imm16.zeroExtend 64) <<< hw))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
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

private theorem step_bcond (prog : Arm64.Program) (s : Arm64.State)
    (cond : CondCode) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond cond off) s
    s'.pc = (if ConditionHolds cond s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : ConditionHolds cond s.pstate = true
  · have heq : prog.evalInst (.bCond cond off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.bCond cond off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.ret (.gpr 30#5)) s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧
    s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Permission & Memory Helpers -/

private theorem addr_add_wrap (x y : Nat) :
    addr x + BitVec.ofNat 64 y = addr (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem addr_add_bal (m : Lantern.Reference.Memory) (a : Args)
    (hbal : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    (hlt : targetValidatorIndex m a < balancesCount m a) :
    addr (a.state + balancesPartOffset m a) + (BitVec.ofNat 64 (targetValidatorIndex m a) <<< 3) =
      addr (balanceAddr m a (targetValidatorIndex m a)) := by
  have hidx_lt : targetValidatorIndex m a < 2 ^ 64 := u64At_lt m _
  have hfit_bal : a.state + balancesPartOffset m a + 8 * targetValidatorIndex m a + 8 ≤ 2 ^ 64 := by
    unfold Fits at hbal; omega
  have hshift : (BitVec.ofNat 64 (targetValidatorIndex m a) <<< 3) =
      BitVec.ofNat 64 (8 * targetValidatorIndex m a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt]
    rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [hshift, addr_add_nat _ _ (by omega)]
  rfl

private theorem canRead8_within {mem : Arm64.Memory} {R : Lantern.Reference.Address → Prop}
    (hperm : ∀ p, R p → mem.canRead p 1 = true)
    {base : Nat} (hwithin : ∀ j < 8, R (addr base + BitVec.ofNat 64 j)) :
    mem.canRead (addr base) 8 = true :=
  canRead8_of_canRead1 mem (addr base) fun j hj => hperm _ (hwithin j hj)

private theorem canWrite8_within {mem : Arm64.Memory} {W : Lantern.Reference.Address → Prop}
    (hperm : ∀ p, W p → mem.canRead p 1 = true ∧ mem.canWrite p 1 = true)
    {base : Nat} (hwithin : ∀ j < 8, W (addr base + BitVec.ofNat 64 j)) :
    mem.canWrite (addr base) 8 = true :=
  canWrite8_of_canWrite1 mem (addr base) fun j hj => (hperm _ (hwithin j hj)).2

private theorem within_state_field {m : Lantern.Reference.Memory} {a : Args}
    (hst : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (a.state + off) + BitVec.ofNat 64 j) :=
  Or.inl (addr_within_sub hst hoff hj)

private theorem within_bal_elem {m : Lantern.Reference.Memory} {a : Args}
    (hbal : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    (hlt : targetValidatorIndex m a < balancesCount m a) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (balanceAddr m a (targetValidatorIndex m a)) + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inl ?_)
  have h := addr_within_sub (base := a.state + balancesPartOffset m a)
    (off := 8 * targetValidatorIndex m a) (len := 8 * balancesCount m a) hbal (by omega) hj
  simpa only [balanceAddr, Nat.add_assoc] using h

private theorem within_val_idx {m : Lantern.Reference.Memory} {a : Args}
    (hvi : Fits a.validator_index 8) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr a.validator_index + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inr (Or.inl ?_))
  simpa only [Nat.add_zero] using addr_within_sub (base := a.validator_index) (off := 0) (len := 8)
    hvi (by omega) hj

private theorem within_wdr_cnt {m : Lantern.Reference.Memory} {a : Args}
    (hw : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inr (Or.inr ?_))
  have hlen : 16 + 8 ≤ withdrawalsBytes m a.withdrawals := by
    unfold withdrawalsBytes; omega
  exact addr_within_sub hw hlen hj

private theorem within_wdr_field {m : Lantern.Reference.Memory} {a : Args}
    (hw : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {idx : Nat} (hidx : idx < withdrawalsCount m a)
    {foff : Nat} (hfoff : foff + 8 ≤ withdrawalStride) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (withdrawalAddr a idx + foff) + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inr (Or.inr ?_))
  have hoff : (24 + idx * withdrawalStride + foff) + 8 ≤ withdrawalsBytes m a.withdrawals := by
    unfold withdrawalsBytes withdrawalStride at *
    have hmul : (idx + 1) * 48 ≤ listCount m a.withdrawals * 48 :=
      Nat.mul_le_mul_right 48 (by simpa [withdrawalsCount] using Nat.succ_le_of_lt hidx)
    omega
  have h := addr_within_sub (base := a.withdrawals) (off := 24 + idx * withdrawalStride + foff)
    (len := withdrawalsBytes m a.withdrawals) hw hoff hj
  simpa only [withdrawalAddr, Nat.add_assoc] using h

private theorem within_out {m : Lantern.Reference.Memory} {a : Args}
    (hout : Fits a.out 8) (j : Nat) (hj : j < 8) :
    spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
  dsimp only [spec, GetBalanceAfterWithdrawals.spec, writable]
  simpa only [Nat.add_zero] using
    addr_within_sub (base := a.out) (off := 0) (len := 8) hout (by omega) hj

/-! ### Deterministic Trace Functions -/

def expectedLoopAccesses (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) :
    List DataAccess :=
  match rem with
  | 0 => []
  | rem' + 1 =>
    let valAcc := ⟨false, addr (withdrawalAddr a idx + 8), 8⟩
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      let amtAcc := ⟨false, addr (withdrawalAddr a idx + 40), 8⟩
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        valAcc :: amtAcc :: expectedLoopAccesses m a sum rem' (idx + 1)
      else
        [valAcc, amtAcc]
    else
      valAcc :: expectedLoopAccesses m a acc rem' (idx + 1)

def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let pre := [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩]
  let loop := expectedLoopAccesses m a 0 (withdrawalsCount m a) 0
  match expectedWithdrawn m a with
  | .error _ => pre ++ loop
  | .ok sum =>
    let tailReads := [
      ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
      ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
      ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩
    ]
    if sum ≤ targetBalance m a then
      pre ++ loop ++ tailReads ++ [⟨true, addr a.out, 8⟩]
    else
      pre ++ loop ++ tailReads

def expectedLoopSteps (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 =>
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        10 + expectedLoopSteps m a sum rem' (idx + 1)
      else
        9
    else
      7 + expectedLoopSteps m a acc rem' (idx + 1)

def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let loop := expectedLoopSteps m a 0 (withdrawalsCount m a) 0
  let loadBase := match a.preset with | .mainnet => 18 | .minimal => 14
  match expectedWithdrawn m a with
  | .error _ => 4 + loop
  | .ok sum =>
    if sum ≤ targetBalance m a then
      loadBase + loop
    else
      (loadBase - 1) + loop

private theorem expectedLoopSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    ∀ (rem acc idx : Nat),
      expectedLoopSteps m a acc rem idx ≤ 10 * rem := by
  intro rem
  induction rem with
  | zero => intro acc idx; simp [expectedLoopSteps]
  | succ rem' ih =>
    intro acc idx
    unfold expectedLoopSteps
    split
    · dsimp only; split
      · have := ih (acc + withdrawalAmount m a idx) (idx + 1); omega
      · omega
    · have := ih acc (idx + 1); omega

private theorem expectedSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have hlb := expectedLoopSteps_bound m a (withdrawalsCount m a) 0 0
  cases hw : expectedWithdrawn m a <;> cases a.preset <;> dsimp only
  · omega
  · omega
  · split <;> omega
  · split <;> omega

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {off : Nat}
    (h : ∀ j < 8, m₁ (addr off + BitVec.ofNat 64 j) = m₂ (addr off + BitVec.ofNat 64 j)) :
    u64At m₁ off = u64At m₂ off := by
  have hb : ∀ j < 8, byteAt m₁ (off + j) = byteAt m₂ (off + j) := fun j hj => by
    have haddr : addr off + BitVec.ofNat 64 j = addr (off + j) := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
    simpa [byteAt, haddr] using h j hj
  simp only [u64At, readLE]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem public_inputs_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    targetValidatorIndex m₁ a = targetValidatorIndex m₂ a ∧
    balancesPartOffset m₁ a = balancesPartOffset m₂ a ∧
    balancesCount m₁ a = balancesCount m₂ a ∧
    withdrawalsCount m₁ a = withdrawalsCount m₂ a ∧
    targetBalance m₁ a = targetBalance m₂ a := by
  obtain ⟨_, hfit_st, _, _, hfit_bal, _, hfit_vi, hlt_bal, _, hfit_w, _⟩ := hent1
  have hvi : targetValidatorIndex m₁ a = targetValidatorIndex m₂ a :=
    u64At_eq_of_agree fun j hj => hagree _ (within_val_idx hfit_vi j hj)
  have hbo : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hagree _ (within_state_field hfit_st (balancesOffset a.preset)
      (by cases a.preset <;> decide) j hj)
  have hbc : balancesCount m₁ a = balancesCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hagree _ (within_state_field hfit_st (balancesOffset a.preset + 8)
      (by cases a.preset <;> decide) j hj)
  have hwc : withdrawalsCount m₁ a = withdrawalsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hagree _ (within_wdr_cnt hfit_w j hj)
  have hbal : targetBalance m₁ a = targetBalance m₂ a := by
    unfold targetBalance balanceAddr
    rw [← hvi, ← hbo]
    exact u64At_eq_of_agree fun j hj => by
      simpa [balanceAddr] using hagree _ (within_bal_elem hfit_bal hlt_bal j hj)
  exact ⟨hvi, hbo, hbc, hwc, hbal⟩

private theorem loop_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hfit_w : Fits a.withdrawals (withdrawalsBytes m₁ a.withdrawals))
    (hvi : targetValidatorIndex m₁ a = targetValidatorIndex m₂ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    ∀ (rem acc idx : Nat), idx + rem ≤ withdrawalsCount m₁ a →
      withdrawnSumLoop m₁ a acc rem idx = withdrawnSumLoop m₂ a acc rem idx ∧
      expectedLoopAccesses m₁ a acc rem idx = expectedLoopAccesses m₂ a acc rem idx ∧
      expectedLoopSteps m₁ a acc rem idx = expectedLoopSteps m₂ a acc rem idx := by
  intro rem
  induction rem with
  | zero =>
    intro acc idx _
    simp [withdrawnSumLoop, expectedLoopAccesses, expectedLoopSteps]
  | succ rem' ih =>
    intro acc idx hle
    have hidx : idx < withdrawalsCount m₁ a := by omega
    have hwval : withdrawalValidatorIndex m₁ a idx = withdrawalValidatorIndex m₂ a idx :=
      u64At_eq_of_agree fun j hj =>
        hagree _ (within_wdr_field hfit_w hidx (foff := 8) (by decide) j hj)
    have hwamt : withdrawalAmount m₁ a idx = withdrawalAmount m₂ a idx :=
      u64At_eq_of_agree fun j hj =>
        hagree _ (within_wdr_field hfit_w hidx (foff := 40) (by decide) j hj)
    have ih_same := ih acc (idx + 1) (by omega)
    have ih_sum := ih (acc + withdrawalAmount m₁ a idx) (idx + 1) (by omega)
    by_cases heq : withdrawalValidatorIndex m₂ a idx = targetValidatorIndex m₂ a
    · by_cases hov : acc + withdrawalAmount m₂ a idx < 2 ^ 64
      · simp only [withdrawnSumLoop, expectedLoopAccesses, expectedLoopSteps,
          hwval, hvi, hwamt, heq, hov, ↓reduceIte]
        rw [← hwamt]
        exact ⟨ih_sum.1, by rw [ih_sum.2.1], by rw [ih_sum.2.2]⟩
      · simp [withdrawnSumLoop, expectedLoopAccesses, expectedLoopSteps,
          hwval, hvi, hwamt, heq, hov]
    · simp only [withdrawnSumLoop, expectedLoopAccesses, expectedLoopSteps,
        hwval, hvi, heq, ↓reduceIte]
      exact ⟨ih_same.1, by rw [ih_same.2.1], by rw [ih_same.2.2]⟩

private theorem expected_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedAccesses m₁ a = expectedAccesses m₂ a ∧
    expectedSteps m₁ a = expectedSteps m₂ a := by
  obtain ⟨hvi, hbo, _, hwc, hbal⟩ := public_inputs_agree hent1 hagree
  obtain ⟨_, _, _, _, _, _, _, _, _, hfit_w, _⟩ := hent1
  have hl := loop_agree hfit_w hvi hagree (withdrawalsCount m₁ a) 0 0 (by omega)
  have hew : expectedWithdrawn m₁ a = expectedWithdrawn m₂ a := by
    unfold expectedWithdrawn; rw [← hwc]; exact hl.1
  unfold expectedAccesses expectedSteps
  rw [← hwc, hl.2.1, hl.2.2, hew]
  cases expectedWithdrawn m₂ a
  · exact ⟨rfl, rfl⟩
  · dsimp only
    have hbaddr : balanceAddr m₁ a (targetValidatorIndex m₁ a) =
        balanceAddr m₂ a (targetValidatorIndex m₂ a) := by
      unfold balanceAddr; rw [hvi, hbo]
    rw [hbaddr, hbal]
    exact ⟨rfl, rfl⟩

/-! ### Error Tail & Mainnet/Minimal Tail Execution -/

private theorem err_tail_eval (e : Env) (_m : Lantern.Reference.Memory) (a : Args)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 7))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
      f.mem = s.mem ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      Returned e f := by
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  have hfetch7 : e.prog.fetchMem s.mem s.pc = some itMovErr := by
    rw [hp, hmem, hpc]; exact fetch_tail hloadp (j := 7) (by omega)
  have hst7 := step_movz e.prog s 0#5 (by decide) 4#16 0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst itMovErr s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 8) := by
    rw [hs1, hst7.1, hpc]; exact base_tail_step e.base a.preset 7
    
  have hs1_mem : s1.mem = s.mem := by rw [hs1]; exact hst7.2.1
  have hs1_run : s1.status = .Running := by rw [hs1, hst7.2.2.1]; exact hrun
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst7.2.2.2.1]; exact hsp
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 4#64 := by
    rw [hs1]; simpa using hst7.2.2.2.2.2.1
  have hs1_other : ∀ k : BitVec 5, k ≠ 0#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k hk; rw [hs1]; exact hst7.2.2.2.2.2.2 k hk
  have hfetch8 : e.prog.fetchMem s1.mem s1.pc = some itRetErr := by
    rw [hp, hs1_mem, hmem, hs1_pc]; exact fetch_tail hloadp (j := 8) (by omega)
  have hst8 := step_ret e.prog s1
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst itRetErr s1 := ⟨_, rfl⟩
  have hf_run : f.status = .Running := by rw [hf, hst8.2.2.1]; exact hs1_run
  have hf_mem : f.mem = s.mem := by rw [hf, hst8.2.1]; exact hs1_mem
  have hf_pc : f.pc = ret e := by
    rw [hf, hst8.1, hs1_other 30#5 (by decide)]; exact hx30
  have hf_sp : f.sp = e.state.sp := by rw [hf, hst8.2.2.2.1]; exact hs1_sp
  have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW := by
    rw [hf]; change ((e.prog.evalInst itRetErr s1).readReg64 (.gpr 0#5)).toNat = 4
    rw [hst8.2.2.2.2.2, hs1_x0]; decide
  have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hkne : (BitVec.ofNat 5 k) ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    rw [hf]; change (e.prog.evalInst itRetErr s1).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [hst8.2.2.2.2.2, hs1_other _ hkne]; exact hsaved k hk1 hk2
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [hf]; change (e.prog.evalInst itRetErr s1).readReg64 (.gpr 18#5) = _
    rw [hst8.2.2.2.2.2, hs1_other 18#5 (by decide)]; exact hx18
  have hw_last : DWalk e.prog e.mkEvent 0 s1 (e.prog.evalInst itRetErr s1) [e.mkEvent itRetErr s1] :=
    .last hs1_run hfetch8 rfl (by rw [← hf]; exact hf_run)
  have hw_full : DWalk e.prog e.mkEvent 0 s f [e.mkEvent itMovErr s, e.mkEvent itRetErr s1] := by
    refine dwalk_flat_step hrun hfetch7 rfl rfl ?_
    rw [← hs1, hf]; exact hw_last
  have hacc7 : (e.mkEvent itMovErr s).accesses = [] := by rw [hmk]; rfl
  have hacc8 : (e.mkEvent itRetErr s1).accesses = [] := by rw [hmk]; rfl
  refine ⟨f, [e.mkEvent itMovErr s, e.mkEvent itRetErr s1], hw_full, hf_x0, hf_mem,
    by simp [hacc7, hacc8], rfl, ?_, ⟨hf_pc, hf_sp, hf_saved, hf_x18⟩⟩
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl
  · rw [hmk]; exact ⟨hsp, rfl⟩
  · rw [hmk]; exact ⟨hs1_sp, rfl⟩

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : machine.admissible e m a)
    (hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + 0x38#64)
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (.gpr 0#5) = addr a.state)
    (hx3 : s.readReg64 (.gpr 3#5) = addr a.out)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a))
    {sum : Nat} (hsum_lt : sum < 2 ^ 64)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 sum)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (sum ≤ targetBalance m a →
        (f.readReg64 (argReg 0)).toNat = Status.OK ∧
        (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum))).read8 p) ∧
        evs.flatMap Event.accesses =
          [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
           ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
           ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
           ⟨true, addr a.out, 8⟩] ∧
        evs.length = (match a.preset with | .mainnet => 13 | .minimal => 9)) ∧
      (targetBalance m a < sum →
        (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
        (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
        evs.flatMap Event.accesses =
          [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
           ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
           ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
        evs.length = (match a.preset with | .mainnet => 12 | .minimal => 8)) ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p ∧
            (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      Returned e f := by
  obtain ⟨⟨_, hbase⟩, _⟩ := hadm
  have hload := hbase.loaded
  have hmem_m := hbase.memory
  have hrp := hbase.readPerm
  have hwp := hbase.writePerm
  obtain ⟨_, hfit_st, _, _, hfit_bal, _, _, hlt_bal, _, _, _, hfit_out, _⟩ := hent
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  have hbo_off_lt : balancesOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hbc_off_lt : balancesOffset a.preset + 8 + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hea_bo : addr a.state + BitVec.ofNat 64 (balancesOffset a.preset) =
      addr (a.state + balancesOffset a.preset) := by
    apply addr_add_nat; unfold Fits at hfit_st; omega
  have hea_bc : addr a.state + BitVec.ofNat 64 (balancesOffset a.preset + 8) =
      addr (a.state + balancesOffset a.preset + 8) := by
    apply addr_add_nat; unfold Fits at hfit_st; omega
  have hcan_bo : e.state.mem.canRead (addr (a.state + balancesOffset a.preset)) 8 = true :=
    canRead8_within hrp (within_state_field hfit_st _ hbo_off_lt)
  have hcan_bc : e.state.mem.canRead (addr (a.state + balancesOffset a.preset + 8)) 8 = true :=
    canRead8_within hrp (within_state_field hfit_st _ hbc_off_lt)
  have hval_bo : e.state.mem.read64 (addr (a.state + balancesOffset a.preset)) =
      BitVec.ofNat 64 (balancesPartOffset m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hval_bc : e.state.mem.read64 (addr (a.state + balancesOffset a.preset + 8)) =
      BitVec.ofNat 64 (balancesCount m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hcan_bal : e.state.mem.canRead (addr (balanceAddr m a (targetValidatorIndex m a))) 8 = true :=
    canRead8_within hrp (within_bal_elem hfit_bal hlt_bal)
  have hval_bal : e.state.mem.read64 (addr (balanceAddr m a (targetValidatorIndex m a))) =
      BitVec.ofNat 64 (targetBalance m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hcan_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_within hwp (within_out hfit_out)
  have hdisj_out : ∀ p, Within a.out 8 p → ¬Within e.base.toNat (4 * (presetWords a.preset).size) p := by
    intro p hw him
    apply hbase.dataApart p hw
    change Within e.base.toNat e.textBytes p
    rwa [htext]
  -- Shared tail from `tailIdx a.preset 0`
  have htail_cont : ∀ (sT : Arm64.State),
      sT.status = .Running →
      sT.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 0) →
      sT.mem = e.state.mem →
      sT.sp = e.state.sp →
      sT.readReg64 (.gpr 0#5) = addr a.state →
      sT.readReg64 (.gpr 3#5) = addr a.out →
      sT.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sT.readReg64 (.gpr 7#5) = BitVec.ofNat 64 sum →
      sT.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (balancesPartOffset m a) →
      (∀ k, 19 ≤ k → k ≤ 29 → sT.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      sT.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      sT.readReg64 (argReg 30) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 sT f evs ∧
        (sum ≤ targetBalance m a →
          (f.readReg64 (argReg 0)).toNat = Status.OK ∧
          (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum))).read8 p) ∧
          evs.flatMap Event.accesses =
            [⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩, ⟨true, addr a.out, 8⟩] ∧
          evs.length = 7) ∧
        (targetBalance m a < sum →
          (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
          (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
          evs.flatMap Event.accesses =
            [⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
          evs.length = 6) ∧
        (∀ p, f.mem.perm p = e.state.mem.perm p ∧
              (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
        Returned e f := by
    intro sT hT_run hT_pc hT_mem hT_sp hT_x0 hT_x3 hT_x4 hT_x7 hT_x8 hT_saved hT_x18 hT_x30
    -- Step +0: itAddBase (x8 := x0 + x8)
    have hf0 : e.prog.fetchMem sT.mem sT.pc = some itAddBase := by
      rw [hp, hT_mem, hT_pc]; exact fetch_tail hloadp (j := 0) (by omega)
    have hst0 := step_add_reg e.prog sT 8#5 (by decide) 0#5 8#5
    obtain ⟨sU0, hsU0⟩ : ∃ sU0, sU0 = e.prog.evalInst itAddBase sT := ⟨_, rfl⟩
    have hsU0_pc : sU0.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 1) := by
      rw [hsU0, hst0.1, hT_pc]; exact base_tail_step e.base a.preset 0
    
    have hsU0_mem : sU0.mem = e.state.mem := by rw [hsU0, hst0.2.1]; exact hT_mem
    have hsU0_run : sU0.status = .Running := by rw [hsU0, hst0.2.2.1]; exact hT_run
    have hsU0_sp : sU0.sp = e.state.sp := by rw [hsU0, hst0.2.2.2.1]; exact hT_sp
    have hsU0_x8 : sU0.readReg64 (.gpr 8#5) = addr (a.state + balancesPartOffset m a) := by
      rw [hsU0, hst0.2.2.2.2.2.1, hT_x0, hT_x8]
      apply addr_add_nat; unfold Fits at hfit_bal; omega
    have hsU0_other : ∀ k : BitVec 5, k ≠ 8#5 → sU0.readReg64 (.gpr k) = sT.readReg64 (.gpr k) := by
      intro k hk; rw [hsU0]; exact hst0.2.2.2.2.2.2 k hk
    -- Step +1: itLdrBal (x8 := [x8, x4, lsl #3])
    have hea_bal : sU0.readReg64 (.gpr 8#5) + (sU0.readReg64 (.gpr 4#5) <<< 3) =
        addr (balanceAddr m a (targetValidatorIndex m a)) := by
      rw [hsU0_x8, hsU0_other 4#5 (by decide), hT_x4]
      exact addr_add_bal m a hfit_bal hlt_bal
    have hf1 : e.prog.fetchMem sU0.mem sU0.pc = some itLdrBal := by
      rw [hp, hsU0_mem, hsU0_pc]; exact fetch_tail hloadp (j := 1) (by omega)
    have hst1 := step_ldr_reg e.prog sU0 8#5 (by decide) 8#5 4#5 3 _ hea_bal
      (by rw [hsU0_mem]; exact hcan_bal)
    obtain ⟨sU1, hsU1⟩ : ∃ sU1, sU1 = e.prog.evalInst itLdrBal sU0 := ⟨_, rfl⟩
    have hsU1_pc : sU1.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 2) := by
      rw [hsU1, hst1.1, hsU0_pc]; exact base_tail_step e.base a.preset 1
    
    have hsU1_mem : sU1.mem = e.state.mem := by rw [hsU1, hst1.2.1]; exact hsU0_mem
    have hsU1_run : sU1.status = .Running := by rw [hsU1, hst1.2.2.1]; exact hsU0_run
    have hsU1_sp : sU1.sp = e.state.sp := by rw [hsU1, hst1.2.2.2.1]; exact hsU0_sp
    have hsU1_x8 : sU1.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (targetBalance m a) := by
      rw [hsU1, hst1.2.2.2.2.2.1, hsU0_mem]; exact hval_bal
    have hsU1_other : ∀ k : BitVec 5, k ≠ 8#5 → sU1.readReg64 (.gpr k) = sU0.readReg64 (.gpr k) := by
      intro k hk; rw [hsU1]; exact hst1.2.2.2.2.2.2 k hk
    -- Step +2: itSubsBal
    have hf2 : e.prog.fetchMem sU1.mem sU1.pc = some itSubsBal := by
      rw [hp, hsU1_mem, hsU1_pc]; exact fetch_tail hloadp (j := 2) (by omega)
    have hst2 := step_subs_reg e.prog sU1 8#5 (by decide) 8#5 7#5
    obtain ⟨sU2, hsU2⟩ : ∃ sU2, sU2 = e.prog.evalInst itSubsBal sU1 := ⟨_, rfl⟩
    have hsU2_pc : sU2.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 3) := by
      rw [hsU2, hst2.1, hsU1_pc]; exact base_tail_step e.base a.preset 2
    
    have hsU2_mem : sU2.mem = e.state.mem := by rw [hsU2, hst2.2.1]; exact hsU1_mem
    have hsU2_run : sU2.status = .Running := by rw [hsU2, hst2.2.2.1]; exact hsU1_run
    have hsU2_sp : sU2.sp = e.state.sp := by rw [hsU2, hst2.2.2.2.1]; exact hsU1_sp
    have hsU2_other : ∀ k : BitVec 5, k ≠ 8#5 → sU2.readReg64 (.gpr k) = sU1.readReg64 (.gpr k) := by
      intro k hk; rw [hsU2]; exact hst2.2.2.2.2.2.2 k hk
    have hsU2_x3 : sU2.readReg64 (.gpr 3#5) = addr a.out := by
      rw [hsU2_other 3#5 (by decide), hsU1_other 3#5 (by decide), hsU0_other 3#5 (by decide), hT_x3]
    have hsU2_x8 : sU2.readReg64 (.gpr 8#5) =
        BitVec.ofNat 64 (targetBalance m a) - BitVec.ofNat 64 sum := by
      rw [hsU2, hst2.2.2.2.2.1, hsU1_x8, hsU1_other 7#5 (by decide), hsU0_other 7#5 (by decide), hT_x7]
    have hsU2_c : sU2.pstate.c = decide (sum ≤ targetBalance m a) := by
      rw [hsU2, hst2.2.2.2.2.2.1, hsU1_x8, hsU1_other 7#5 (by decide), hsU0_other 7#5 (by decide), hT_x7]
      have hbal_lt : targetBalance m a < 2 ^ 64 := u64At_lt m _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hbal_lt]
    have hsU2_saved : ∀ k, 19 ≤ k → k ≤ 29 → sU2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hkne : (BitVec.ofNat 5 k) ≠ 8#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      change sU2.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hsU2_other _ hkne, hsU1_other _ hkne, hsU0_other _ hkne]; exact hT_saved k hk1 hk2
    have hsU2_x18 : sU2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change sU2.readReg64 (.gpr 18#5) = _
      rw [hsU2_other 18#5 (by decide), hsU1_other 18#5 (by decide), hsU0_other 18#5 (by decide)]
      exact hT_x18
    have hsU2_x30 : sU2.readReg64 (argReg 30) = ret e := by
      change sU2.readReg64 (.gpr 30#5) = _
      rw [hsU2_other 30#5 (by decide), hsU1_other 30#5 (by decide), hsU0_other 30#5 (by decide)]
      exact hT_x30
    -- Step +3: itBccErr
    have hf3 : e.prog.fetchMem sU2.mem sU2.pc = some itBccErr := by
      rw [hp, hsU2_mem, hsU2_pc]; exact fetch_tail hloadp (j := 3) (by omega)
    have hst3 := step_bcond e.prog sU2 .CC 0x10#64
    obtain ⟨sU3, hsU3⟩ : ∃ sU3, sU3 = e.prog.evalInst itBccErr sU2 := ⟨_, rfl⟩
    have hsU3_mem : sU3.mem = e.state.mem := by rw [hsU3, hst3.2.1]; exact hsU2_mem
    have hsU3_run : sU3.status = .Running := by rw [hsU3, hst3.2.2.1]; exact hsU2_run
    have hsU3_sp : sU3.sp = e.state.sp := by rw [hsU3, hst3.2.2.2.1]; exact hsU2_sp
    have hsU3_reg : ∀ k : BitVec 5, sU3.readReg64 (.gpr k) = sU2.readReg64 (.gpr k) := by
      intro k; rw [hsU3]; exact hst3.2.2.2.2.2 k
    have hsU3_saved : ∀ k, 19 ≤ k → k ≤ 29 → sU3.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; change sU3.readReg64 (.gpr _) = _; rw [hsU3_reg]; exact hsU2_saved k hk1 hk2
    have hsU3_x18 : sU3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change sU3.readReg64 (.gpr 18#5) = _; rw [hsU3_reg]; exact hsU2_x18
    have hsU3_x30 : sU3.readReg64 (argReg 30) = ret e := by
      change sU3.readReg64 (.gpr 30#5) = _; rw [hsU3_reg]; exact hsU2_x30
    have hacc0 : (e.mkEvent itAddBase sT).accesses = [] := by rw [hmk]; rfl
    have hacc1 : (e.mkEvent itLdrBal sU0).accesses =
        [⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, itLdrBal, MemWidth.bytes]
      have hm : evalAddrMode sU0 (.RegOffset (.gpr 8#5) (.gpr 4#5) .UXTX 3) =
          (addr (balanceAddr m a (targetValidatorIndex m a)), none) := by
        dsimp only [evalAddrMode, extendVal]; rw [hea_bal]
      rw [hm]
    have hacc2 : (e.mkEvent itSubsBal sU1).accesses = [] := by rw [hmk]; rfl
    have hacc3 : (e.mkEvent itBccErr sU2).accesses = [] := by rw [hmk]; rfl
    by_cases hle : sum ≤ targetBalance m a
    · -- Success branch: +4 str, +5 movz 0, +6 ret
      have hcond : ConditionHolds .CC sU2.pstate = false := by
        simp [ConditionHolds, hsU2_c, hle]
      have hsU3_pc : sU3.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 4) := by
        rw [hsU3, hst3.1, hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hsU2_pc]; exact base_tail_step e.base a.preset 3
        
      have hf4 : e.prog.fetchMem sU3.mem sU3.pc = some itStrOut := by
        rw [hp, hsU3_mem, hsU3_pc]; exact fetch_tail hloadp (j := 4) (by omega)
      have hea_out : sU3.readReg64 (.gpr 3#5) + 0#64 = addr a.out := by
        rw [hsU3_reg, hsU2_x3, BitVec.add_zero]
      have hst4 := step_str_off e.prog sU3 8#5 3#5 0#64 _ hea_out (by rw [hsU3_mem]; exact hcan_out)
      obtain ⟨sU4, hsU4⟩ : ∃ sU4, sU4 = e.prog.evalInst itStrOut sU3 := ⟨_, rfl⟩
      have hsU4_pc : sU4.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 5) := by
        rw [hsU4, hst4.1, hsU3_pc]; exact base_tail_step e.base a.preset 4
      
      have hsU4_run : sU4.status = .Running := by rw [hsU4, hst4.2.2.1]; exact hsU3_run
      have hsU4_sp : sU4.sp = e.state.sp := by rw [hsU4, hst4.2.2.2.1]; exact hsU3_sp
      have hdiff : BitVec.ofNat 64 (targetBalance m a) - BitVec.ofNat 64 sum =
          BitVec.ofNat 64 (targetBalance m a - sum) := by
        apply BitVec.eq_of_toNat_eq
        have hbal_lt := u64At_lt m (balanceAddr m a (targetValidatorIndex m a))
        change targetBalance m a < 2 ^ 64 at hbal_lt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hsum_lt,
          Nat.mod_eq_of_lt (by omega : targetBalance m a - sum < 2 ^ 64)]
        omega
      have hsU4_mem : sU4.mem =
          e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) := by
        rw [hsU4, hst4.2.1, hsU3_mem, hsU3_reg, hsU2_x8, hdiff]
      have hsU4_reg : ∀ k : BitVec 5, sU4.readReg64 (.gpr k) = sU3.readReg64 (.gpr k) := by
        intro k; rw [hsU4]; exact hst4.2.2.2.2.2 k
      have hld4 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded sU4.mem := by
        rw [hsU4_mem]
        exact codeLoaded_write64 hloadp hfit_out hdisj_out _
      have hf5 : e.prog.fetchMem sU4.mem sU4.pc = some itMovOk := by
        rw [hp, hsU4_pc]; exact fetch_tail hld4 (j := 5) (by omega)
      have hst5 := step_movz e.prog sU4 0#5 (by decide) 0#16 0
      obtain ⟨sU5, hsU5⟩ : ∃ sU5, sU5 = e.prog.evalInst itMovOk sU4 := ⟨_, rfl⟩
      have hsU5_pc : sU5.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 6) := by
        rw [hsU5, hst5.1, hsU4_pc]; exact base_tail_step e.base a.preset 5
      
      have hsU5_mem : sU5.mem = sU4.mem := by rw [hsU5]; exact hst5.2.1
      have hsU5_run : sU5.status = .Running := by rw [hsU5, hst5.2.2.1]; exact hsU4_run
      have hsU5_sp : sU5.sp = e.state.sp := by rw [hsU5, hst5.2.2.2.1]; exact hsU4_sp
      have hsU5_x0 : sU5.readReg64 (.gpr 0#5) = 0#64 := by
        rw [hsU5]; simpa using hst5.2.2.2.2.2.1
      have hsU5_other : ∀ k : BitVec 5, k ≠ 0#5 → sU5.readReg64 (.gpr k) = sU4.readReg64 (.gpr k) := by
        intro k hk; rw [hsU5]; exact hst5.2.2.2.2.2.2 k hk
      have hf6 : e.prog.fetchMem sU5.mem sU5.pc = some itRetOk := by
        rw [hp, hsU5_mem, hsU5_pc]; exact fetch_tail hld4 (j := 6) (by omega)
      have hst6 := step_ret e.prog sU5
      obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst itRetOk sU5 := ⟨_, rfl⟩
      have hf_run : f.status = .Running := by rw [hf, hst6.2.2.1]; exact hsU5_run
      have hf_mem : f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) := by
        rw [hf, hst6.2.1, hsU5_mem, hsU4_mem]
      have hf_pc : f.pc = ret e := by
        rw [hf, hst6.1, hsU5_other 30#5 (by decide), hsU4_reg]; exact hsU3_x30
      have hf_sp : f.sp = e.state.sp := by rw [hf, hst6.2.2.2.1]; exact hsU5_sp
      have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
        rw [hf]; change ((e.prog.evalInst itRetOk sU5).readReg64 (.gpr 0#5)).toNat = 0
        rw [hst6.2.2.2.2.2, hsU5_x0]; decide
      have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hkne : (BitVec.ofNat 5 k) ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [hf]; change (e.prog.evalInst itRetOk sU5).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        rw [hst6.2.2.2.2.2, hsU5_other _ hkne, hsU4_reg]; exact hsU3_saved k hk1 hk2
      have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        rw [hf]; change (e.prog.evalInst itRetOk sU5).readReg64 (.gpr 18#5) = _
        rw [hst6.2.2.2.2.2, hsU5_other 18#5 (by decide), hsU4_reg]; exact hsU3_x18
      let evs := [e.mkEvent itAddBase sT, e.mkEvent itLdrBal sU0, e.mkEvent itSubsBal sU1,
        e.mkEvent itBccErr sU2, e.mkEvent itStrOut sU3, e.mkEvent itMovOk sU4, e.mkEvent itRetOk sU5]
      have hw_last : DWalk e.prog e.mkEvent 0 sU5 (e.prog.evalInst itRetOk sU5) [e.mkEvent itRetOk sU5] :=
        .last hsU5_run hf6 rfl (by rw [← hf]; exact hf_run)
      have hwalk : DWalk e.prog e.mkEvent 0 sT f evs := by
        refine dwalk_flat_step hT_run hf0 rfl rfl ?_; rw [← hsU0]
        refine dwalk_flat_step hsU0_run hf1 rfl rfl ?_; rw [← hsU1]
        refine dwalk_flat_step hsU1_run hf2 rfl rfl ?_; rw [← hsU2]
        refine dwalk_flat_step hsU2_run hf3 rfl rfl ?_; rw [← hsU3]
        refine dwalk_flat_step hsU3_run hf4 rfl rfl ?_; rw [← hsU4]
        refine dwalk_flat_step hsU4_run hf5 rfl rfl ?_; rw [← hsU5, hf]
        exact hw_last
      have hacc4 : (e.mkEvent itStrOut sU3).accesses = [⟨true, addr a.out, 8⟩] := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, itStrOut, MemWidth.bytes]
        have hm : evalAddrMode sU3 (.Offset (.gpr 3#5) 0#64) = (addr a.out, none) := by
          dsimp only [evalAddrMode]; rw [hea_out]
        rw [hm]
      have hacc5 : (e.mkEvent itMovOk sU4).accesses = [] := by rw [hmk]; rfl
      have hacc6 : (e.mkEvent itRetOk sU5).accesses = [] := by rw [hmk]; rfl
      refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ⟨hf_pc, hf_sp, hf_saved, hf_x18⟩⟩
      · intro _
        refine ⟨hf_x0, fun p => by rw [hf_mem], ?_, rfl⟩
        simp only [evs, List.flatMap_cons, List.flatMap_nil, hacc0, hacc1, hacc2, hacc3,
          hacc4, hacc5, hacc6, List.nil_append, List.append_nil, List.cons_append]
      · intro hgt; omega
      · intro p
        rw [hf_mem]
        exact ⟨perm_write64 _ _ _ _, fun h => isLazyFree_write64_false _ _ _ _ h⟩
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; exact ⟨hT_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU0_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU1_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU2_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU3_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU4_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU5_sp, rfl⟩
    · -- Underflow branch: jumps to +7 (`itMovErr`, `itRetErr`)
      have hgt : targetBalance m a < sum := by omega
      have hcond : ConditionHolds .CC sU2.pstate = true := by
        simp [ConditionHolds, hsU2_c, hle]
      have hsU3_pc : sU3.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 7) := by
        rw [hsU3, hst3.1, hcond]; simp only [↓reduceIte, hsU2_pc]; exact base_tail_bcc e.base a.preset
        
      obtain ⟨f, evs_err, hw_err, hf_x0, hf_mem, hacc_err, hlen_err, hevs_err, hret_err⟩ :=
        err_tail_eval e m a hload hp hmk sU3 hsU3_run hsU3_pc hsU3_mem hsU3_sp
          hsU3_saved hsU3_x18 hsU3_x30
      let evs := e.mkEvent itAddBase sT :: e.mkEvent itLdrBal sU0 :: e.mkEvent itSubsBal sU1 ::
        e.mkEvent itBccErr sU2 :: evs_err
      have hwalk : DWalk e.prog e.mkEvent 0 sT f evs := by
        refine dwalk_flat_step hT_run hf0 rfl rfl ?_; rw [← hsU0]
        refine dwalk_flat_step hsU0_run hf1 rfl rfl ?_; rw [← hsU1]
        refine dwalk_flat_step hsU1_run hf2 rfl rfl ?_; rw [← hsU2]
        refine dwalk_flat_step hsU2_run hf3 rfl rfl ?_; rw [← hsU3]
        exact hw_err
      refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, hret_err⟩
      · intro hle'; omega
      · intro _
        refine ⟨hf_x0, fun p => by rw [hf_mem, hsU3_mem], ?_, by simp [evs, hlen_err]⟩
        simp only [evs, List.flatMap_cons, hacc0, hacc1, hacc2, hacc3, hacc_err,
          List.nil_append, List.cons_append]
      · intro p; rw [hf_mem, hsU3_mem]; exact ⟨rfl, id⟩
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | hev
        · rw [hmk]; exact ⟨hT_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU0_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU1_sp, rfl⟩
        · rw [hmk]; exact ⟨hsU2_sp, rfl⟩
        · exact hevs_err ev hev
  -- Now dispatch `.mainnet` (6 load insts) vs `.minimal` (2 load insts)
  cases hpr : a.preset
  · -- `.mainnet`
    have hp0 : e.prog = Arm64.Program.ofWords e.base words0.toList := by
      rw [hp, hpr]; rfl
    have hload0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
      rw [← hp0]; exact hload
    have hfm := fetch_mainnet hload0
    have hpc0 : s.pc = e.base + 0x38#64 := hpc
    -- 14: movz x16, #0x138
    have hst14 := step_movz e.prog s 16#5 (by decide) 0x138#16 0
    obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst imMovzOff s := ⟨_, rfl⟩
    have hs14_pc : s14.pc = e.base + 0x3c#64 := by rw [hs14, hst14.1, hpc0]; exact base_add_eq e.base _ _ _ rfl
    have hs14_mem : s14.mem = e.state.mem := by rw [hs14, hst14.2.1, hmem]
    have hs14_run : s14.status = .Running := by rw [hs14, hst14.2.2.1]; exact hrun
    have hs14_sp : s14.sp = e.state.sp := by rw [hs14, hst14.2.2.2.1]; exact hsp
    have hs14_x16 : s14.readReg64 (.gpr 16#5) = 0x138#64 := by
      rw [hs14, hst14.2.2.2.2.2.1]; decide
    have hs14_other : ∀ k : BitVec 5, k ≠ 16#5 → s14.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k hk; rw [hs14]; exact hst14.2.2.2.2.2.2 k hk
    -- 15: movk x16, #0x8, lsl #16
    have hst15 := step_movk e.prog s14 16#5 (by decide) 0x8#16 16
    obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst imMovkOff s14 := ⟨_, rfl⟩
    have hs15_pc : s15.pc = e.base + 0x40#64 := by rw [hs15, hst15.1, hs14_pc]; exact base_add_eq e.base _ _ _ rfl
    have hs15_mem : s15.mem = e.state.mem := by rw [hs15, hst15.2.1, hs14_mem]
    have hs15_run : s15.status = .Running := by rw [hs15, hst15.2.2.1]; exact hs14_run
    have hs15_sp : s15.sp = e.state.sp := by rw [hs15, hst15.2.2.2.1]; exact hs14_sp
    have hs15_x16 : s15.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (balancesOffset .mainnet) := by
      rw [hs15, hst15.2.2.2.2.2.1, hs14_x16]; decide
    have hs15_other : ∀ k : BitVec 5, k ≠ 16#5 → s15.readReg64 (.gpr k) = s14.readReg64 (.gpr k) := by
      intro k hk; rw [hs15]; exact hst15.2.2.2.2.2.2 k hk
    -- 16: ldr x8, [x0, x16]
    have hea16 : s15.readReg64 (.gpr 0#5) + (s15.readReg64 (.gpr 16#5) <<< 0) =
        addr (a.state + balancesOffset a.preset) := by
      rw [hs15_other 0#5 (by decide), hs14_other 0#5 (by decide), hx0, hs15_x16,
        BitVec.shiftLeft_zero, hpr]
      simpa [hpr] using hea_bo
    have hst16 := step_ldr_reg e.prog s15 8#5 (by decide) 0#5 16#5 0 _ hea16
      (by rw [hs15_mem]; exact hcan_bo)
    obtain ⟨s16, hs16⟩ : ∃ s16, s16 = e.prog.evalInst imLdrOff s15 := ⟨_, rfl⟩
    have hs16_pc : s16.pc = e.base + 0x44#64 := by rw [hs16, hst16.1, hs15_pc]; exact base_add_eq e.base _ _ _ rfl
    have hs16_mem : s16.mem = e.state.mem := by rw [hs16, hst16.2.1, hs15_mem]
    have hs16_run : s16.status = .Running := by rw [hs16, hst16.2.2.1]; exact hs15_run
    have hs16_sp : s16.sp = e.state.sp := by rw [hs16, hst16.2.2.2.1]; exact hs15_sp
    have hs16_x8 : s16.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs16, hst16.2.2.2.2.2.1, hs15_mem]; exact hval_bo
    have hs16_other : ∀ k : BitVec 5, k ≠ 8#5 → s16.readReg64 (.gpr k) = s15.readReg64 (.gpr k) := by
      intro k hk; rw [hs16]; exact hst16.2.2.2.2.2.2 k hk
    -- 17: movz x16, #0x140
    have hst17 := step_movz e.prog s16 16#5 (by decide) 0x140#16 0
    obtain ⟨s17, hs17⟩ : ∃ s17, s17 = e.prog.evalInst imMovzCnt s16 := ⟨_, rfl⟩
    have hs17_pc : s17.pc = e.base + 0x48#64 := by rw [hs17, hst17.1, hs16_pc]; exact base_add_eq e.base _ _ _ rfl
    have hs17_mem : s17.mem = e.state.mem := by rw [hs17, hst17.2.1, hs16_mem]
    have hs17_run : s17.status = .Running := by rw [hs17, hst17.2.2.1]; exact hs16_run
    have hs17_sp : s17.sp = e.state.sp := by rw [hs17, hst17.2.2.2.1]; exact hs16_sp
    have hs17_x16 : s17.readReg64 (.gpr 16#5) = 0x140#64 := by
      rw [hs17, hst17.2.2.2.2.2.1]; decide
    have hs17_other : ∀ k : BitVec 5, k ≠ 16#5 → s17.readReg64 (.gpr k) = s16.readReg64 (.gpr k) := by
      intro k hk; rw [hs17]; exact hst17.2.2.2.2.2.2 k hk
    -- 18: movk x16, #0x8, lsl #16
    have hst18 := step_movk e.prog s17 16#5 (by decide) 0x8#16 16
    obtain ⟨s18, hs18⟩ : ∃ s18, s18 = e.prog.evalInst imMovkCnt s17 := ⟨_, rfl⟩
    have hs18_pc : s18.pc = e.base + 0x4c#64 := by rw [hs18, hst18.1, hs17_pc]; exact base_add_eq e.base _ _ _ rfl
    have hs18_mem : s18.mem = e.state.mem := by rw [hs18, hst18.2.1, hs17_mem]
    have hs18_run : s18.status = .Running := by rw [hs18, hst18.2.2.1]; exact hs17_run
    have hs18_sp : s18.sp = e.state.sp := by rw [hs18, hst18.2.2.2.1]; exact hs17_sp
    have hs18_x16 : s18.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (balancesOffset .mainnet + 8) := by
      rw [hs18, hst18.2.2.2.2.2.1, hs17_x16]; decide
    have hs18_other : ∀ k : BitVec 5, k ≠ 16#5 → s18.readReg64 (.gpr k) = s17.readReg64 (.gpr k) := by
      intro k hk; rw [hs18]; exact hst18.2.2.2.2.2.2 k hk
    -- 19: ldr x9, [x0, x16]
    have hea19 : s18.readReg64 (.gpr 0#5) + (s18.readReg64 (.gpr 16#5) <<< 0) =
        addr (a.state + balancesOffset a.preset + 8) := by
      rw [hs18_other 0#5 (by decide), hs17_other 0#5 (by decide), hs16_other 0#5 (by decide),
        hs15_other 0#5 (by decide), hs14_other 0#5 (by decide), hx0, hs18_x16,
        BitVec.shiftLeft_zero, hpr]
      simpa [hpr] using hea_bc
    have hst19 := step_ldr_reg e.prog s18 9#5 (by decide) 0#5 16#5 0 _ hea19
      (by rw [hs18_mem]; exact hcan_bc)
    obtain ⟨s19, hs19⟩ : ∃ s19, s19 = e.prog.evalInst imLdrCnt s18 := ⟨_, rfl⟩
    have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 0) := by
      rw [hs19, hst19.1, hs18_pc, hpr]; exact base_tail_start e.base .mainnet
    have hs19_mem : s19.mem = e.state.mem := by rw [hs19, hst19.2.1, hs18_mem]
    have hs19_run : s19.status = .Running := by rw [hs19, hst19.2.2.1]; exact hs18_run
    have hs19_sp : s19.sp = e.state.sp := by rw [hs19, hst19.2.2.2.1]; exact hs18_sp
    have hs19_other : ∀ k : BitVec 5, k ≠ 9#5 → s19.readReg64 (.gpr k) = s18.readReg64 (.gpr k) := by
      intro k hk; rw [hs19]; exact hst19.2.2.2.2.2.2 k hk
    have hpres_reg : ∀ {k : BitVec 5}, k ≠ 8#5 → k ≠ 9#5 → k ≠ 16#5 →
        s19.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k hk8 hk9 hk16
      rw [hs19_other k hk9, hs18_other k hk16, hs17_other k hk16, hs16_other k hk8,
        hs15_other k hk16, hs14_other k hk16]
    have hs19_x0 : s19.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hpres_reg (by decide) (by decide) (by decide), hx0]
    have hs19_x3 : s19.readReg64 (.gpr 3#5) = addr a.out := by
      rw [hpres_reg (by decide) (by decide) (by decide), hx3]
    have hs19_x4 : s19.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a) := by
      rw [hpres_reg (by decide) (by decide) (by decide), hx4]
    have hs19_x7 : s19.readReg64 (.gpr 7#5) = BitVec.ofNat 64 sum := by
      rw [hpres_reg (by decide) (by decide) (by decide), hx7]
    have hs19_x8 : s19.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs19_other 8#5 (by decide), hs18_other 8#5 (by decide), hs17_other 8#5 (by decide), hs16_x8]
    have hs19_saved : ∀ k, 19 ≤ k → k ≤ 29 → s19.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
        intro t ht h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      change s19.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hpres_reg (hne 8 (by omega)) (hne 9 (by omega)) (hne 16 (by omega))]
      exact hsaved k hk1 hk2
    have hs19_x18 : s19.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s19.readReg64 (.gpr 18#5) = _
      rw [hpres_reg (by decide) (by decide) (by decide)]; exact hx18
    have hs19_x30 : s19.readReg64 (argReg 30) = ret e := by
      change s19.readReg64 (.gpr 30#5) = _
      rw [hpres_reg (by decide) (by decide) (by decide)]; exact hx30
    obtain ⟨f, evs_tail, hw_tail, hok_t, huf_t, hperm_t, hevs_t, hret_t⟩ :=
      htail_cont s19 hs19_run hs19_pc hs19_mem hs19_sp hs19_x0 hs19_x3 hs19_x4 hs19_x7
        hs19_x8 hs19_saved hs19_x18 hs19_x30
    let evs := e.mkEvent imMovzOff s :: e.mkEvent imMovkOff s14 :: e.mkEvent imLdrOff s15 ::
      e.mkEvent imMovzCnt s16 :: e.mkEvent imMovkCnt s17 :: e.mkEvent imLdrCnt s18 :: evs_tail
    have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
      refine dwalk_flat_step hrun (by rw [hp0, hmem, hpc0]; exact hfm.1) rfl rfl ?_; rw [← hs14]
      refine dwalk_flat_step hs14_run (by rw [hp0, hs14_mem, hs14_pc]; exact hfm.2.1) rfl rfl ?_; rw [← hs15]
      refine dwalk_flat_step hs15_run (by rw [hp0, hs15_mem, hs15_pc]; exact hfm.2.2.1) rfl rfl ?_; rw [← hs16]
      refine dwalk_flat_step hs16_run (by rw [hp0, hs16_mem, hs16_pc]; exact hfm.2.2.2.1) rfl rfl ?_; rw [← hs17]
      refine dwalk_flat_step hs17_run (by rw [hp0, hs17_mem, hs17_pc]; exact hfm.2.2.2.2.1) rfl rfl ?_; rw [← hs18]
      refine dwalk_flat_step hs18_run (by rw [hp0, hs18_mem, hs18_pc]; exact hfm.2.2.2.2.2) rfl rfl ?_; rw [← hs19]
      exact hw_tail
    have ha14 : (e.mkEvent imMovzOff s).accesses = [] := by rw [hmk]; rfl
    have ha15 : (e.mkEvent imMovkOff s14).accesses = [] := by rw [hmk]; rfl
    have ha16 : (e.mkEvent imLdrOff s15).accesses = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, imLdrOff, MemWidth.bytes]
      have hm : evalAddrMode s15 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
          (addr (a.state + balancesOffset a.preset), none) := by
        dsimp only [evalAddrMode, extendVal]; rw [hea16]
      rw [hm]
    have ha17 : (e.mkEvent imMovzCnt s16).accesses = [] := by rw [hmk]; rfl
    have ha18 : (e.mkEvent imMovkCnt s17).accesses = [] := by rw [hmk]; rfl
    have ha19 : (e.mkEvent imLdrCnt s18).accesses = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, imLdrCnt, MemWidth.bytes]
      have hm : evalAddrMode s18 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
          (addr (a.state + balancesOffset a.preset + 8), none) := by
        dsimp only [evalAddrMode, extendVal]; rw [hea19]
      rw [hm]
    refine ⟨f, evs, hwalk, ?_, ?_, hperm_t, ?_, hret_t⟩
    · intro hle
      obtain ⟨hx0_t, hmem_t, hacc_t, hlen_t⟩ := hok_t hle
      refine ⟨hx0_t, hmem_t, ?_, by simp [evs, hlen_t]⟩
      simp only [evs, List.flatMap_cons, ha14, ha15, ha16, ha17, ha18, ha19, hacc_t,
        List.nil_append, List.cons_append, hpr]
    · intro hgt
      obtain ⟨hx0_t, hmem_t, hacc_t, hlen_t⟩ := huf_t hgt
      refine ⟨hx0_t, hmem_t, ?_, by simp [evs, hlen_t]⟩
      simp only [evs, List.flatMap_cons, ha14, ha15, ha16, ha17, ha18, ha19, hacc_t,
        List.nil_append, List.cons_append, hpr]
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · rw [hmk]; exact ⟨hs14_sp, rfl⟩
      · rw [hmk]; exact ⟨hs15_sp, rfl⟩
      · rw [hmk]; exact ⟨hs16_sp, rfl⟩
      · rw [hmk]; exact ⟨hs17_sp, rfl⟩
      · rw [hmk]; exact ⟨hs18_sp, rfl⟩
      · exact hevs_t ev hev
  · -- `.minimal`
    have hp1 : e.prog = Arm64.Program.ofWords e.base words1.toList := by
      rw [hp, hpr]; rfl
    have hload1 : (Arm64.Program.ofWords e.base words1.toList).CodeLoaded e.state.mem := by
      rw [← hp1]; exact hload
    have hfm := fetch_minimal hload1
    have hpc0 : s.pc = e.base + 0x38#64 := hpc
    -- 14: ldr x8, [x0, #0x1138]
    have hea14 : s.readReg64 (.gpr 0#5) + 0x1138#64 = addr (a.state + balancesOffset a.preset) := by
      rw [hx0, hpr]
      simpa [balancesOffset, hpr] using hea_bo
    have hst14 := step_ldr_off e.prog s 8#5 (by decide) 0#5 0x1138#64 _ hea14
      (by rw [hmem]; exact hcan_bo)
    obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst inLdrOff s := ⟨_, rfl⟩
    have hs14_pc : s14.pc = e.base + 0x3c#64 := by rw [hs14, hst14.1, hpc0]; exact base_add_eq e.base _ _ _ rfl
    have hs14_mem : s14.mem = e.state.mem := by rw [hs14, hst14.2.1, hmem]
    have hs14_run : s14.status = .Running := by rw [hs14, hst14.2.2.1]; exact hrun
    have hs14_sp : s14.sp = e.state.sp := by rw [hs14, hst14.2.2.2.1]; exact hsp
    have hs14_x8 : s14.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs14, hst14.2.2.2.2.2.1, hmem]; exact hval_bo
    have hs14_other : ∀ k : BitVec 5, k ≠ 8#5 → s14.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k hk; rw [hs14]; exact hst14.2.2.2.2.2.2 k hk
    -- 15: ldr x9, [x0, #0x1140]
    have hea15 : s14.readReg64 (.gpr 0#5) + 0x1140#64 = addr (a.state + balancesOffset a.preset + 8) := by
      rw [hs14_other 0#5 (by decide), hx0, hpr]
      simpa [balancesOffset, hpr] using hea_bc
    have hst15 := step_ldr_off e.prog s14 9#5 (by decide) 0#5 0x1140#64 _ hea15
      (by rw [hs14_mem]; exact hcan_bc)
    obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst inLdrCnt s14 := ⟨_, rfl⟩
    have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 0) := by
      rw [hs15, hst15.1, hs14_pc, hpr]; exact base_tail_start e.base .minimal
    have hs15_mem : s15.mem = e.state.mem := by rw [hs15, hst15.2.1, hs14_mem]
    have hs15_run : s15.status = .Running := by rw [hs15, hst15.2.2.1]; exact hs14_run
    have hs15_sp : s15.sp = e.state.sp := by rw [hs15, hst15.2.2.2.1]; exact hs14_sp
    have hs15_other : ∀ k : BitVec 5, k ≠ 9#5 → s15.readReg64 (.gpr k) = s14.readReg64 (.gpr k) := by
      intro k hk; rw [hs15]; exact hst15.2.2.2.2.2.2 k hk
    have hpres_reg : ∀ {k : BitVec 5}, k ≠ 8#5 → k ≠ 9#5 →
        s15.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k hk8 hk9; rw [hs15_other k hk9, hs14_other k hk8]
    have hs15_x0 : s15.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hpres_reg (by decide) (by decide), hx0]
    have hs15_x3 : s15.readReg64 (.gpr 3#5) = addr a.out := by
      rw [hpres_reg (by decide) (by decide), hx3]
    have hs15_x4 : s15.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a) := by
      rw [hpres_reg (by decide) (by decide), hx4]
    have hs15_x7 : s15.readReg64 (.gpr 7#5) = BitVec.ofNat 64 sum := by
      rw [hpres_reg (by decide) (by decide), hx7]
    have hs15_x8 : s15.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs15_other 8#5 (by decide), hs14_x8]
    have hs15_saved : ∀ k, 19 ≤ k → k ≤ 29 → s15.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
        intro t ht h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      change s15.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hpres_reg (hne 8 (by omega)) (hne 9 (by omega))]; exact hsaved k hk1 hk2
    have hs15_x18 : s15.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s15.readReg64 (.gpr 18#5) = _
      rw [hpres_reg (by decide) (by decide)]; exact hx18
    have hs15_x30 : s15.readReg64 (argReg 30) = ret e := by
      change s15.readReg64 (.gpr 30#5) = _
      rw [hpres_reg (by decide) (by decide)]; exact hx30
    obtain ⟨f, evs_tail, hw_tail, hok_t, huf_t, hperm_t, hevs_t, hret_t⟩ :=
      htail_cont s15 hs15_run hs15_pc hs15_mem hs15_sp hs15_x0 hs15_x3 hs15_x4 hs15_x7
        hs15_x8 hs15_saved hs15_x18 hs15_x30
    let evs := e.mkEvent inLdrOff s :: e.mkEvent inLdrCnt s14 :: evs_tail
    have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
      refine dwalk_flat_step hrun (by rw [hp1, hmem, hpc0]; exact hfm.1) rfl rfl ?_; rw [← hs14]
      refine dwalk_flat_step hs14_run (by rw [hp1, hs14_mem, hs14_pc]; exact hfm.2) rfl rfl ?_; rw [← hs15]
      exact hw_tail
    have ha14 : (e.mkEvent inLdrOff s).accesses = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, inLdrOff, MemWidth.bytes]
      have hm : evalAddrMode s (.Offset (.gpr 0#5) 0x1138#64) =
          (addr (a.state + balancesOffset a.preset), none) := by
        dsimp only [evalAddrMode]; rw [hea14]
      rw [hm]
    have ha15 : (e.mkEvent inLdrCnt s14).accesses = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, inLdrCnt, MemWidth.bytes]
      have hm : evalAddrMode s14 (.Offset (.gpr 0#5) 0x1140#64) =
          (addr (a.state + balancesOffset a.preset + 8), none) := by
        dsimp only [evalAddrMode]; rw [hea15]
      rw [hm]
    refine ⟨f, evs, hwalk, ?_, ?_, hperm_t, ?_, hret_t⟩
    · intro hle
      obtain ⟨hx0_t, hmem_t, hacc_t, hlen_t⟩ := hok_t hle
      refine ⟨hx0_t, hmem_t, ?_, by simp [evs, hlen_t]⟩
      simp only [evs, List.flatMap_cons, ha14, ha15, hacc_t, List.nil_append, List.cons_append, hpr]
    · intro hgt
      obtain ⟨hx0_t, hmem_t, hacc_t, hlen_t⟩ := huf_t hgt
      refine ⟨hx0_t, hmem_t, ?_, by simp [evs, hlen_t]⟩
      simp only [evs, List.flatMap_cons, ha14, ha15, hacc_t, List.nil_append, List.cons_append, hpr]
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · rw [hmk]; exact ⟨hs14_sp, rfl⟩
      · exact hevs_t ev hev

/-! ### Withdrawal Accumulation Loop & Top-Level Execution -/

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : machine.admissible e m a)
    (hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv) :
    ∀ (rem acc idx : Nat) (s : Arm64.State),
      idx + rem = withdrawalsCount m a →
      acc < 2 ^ 64 →
      s.status = .Running →
      s.pc = e.base + 0x10#64 →
      s.mem = e.state.mem →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 0#5) = addr a.state →
      s.readReg64 (.gpr 3#5) = addr a.out →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a) →
      s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 6#5) = addr (withdrawalAddr a idx) →
      s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (argReg 30) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        (∀ w, withdrawnSumLoop m a acc rem idx = .ok w →
          (w ≤ targetBalance m a →
            (f.readReg64 (argReg 0)).toNat = Status.OK ∧
            (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))).read8 p) ∧
            evs.flatMap Event.accesses =
              expectedLoopAccesses m a acc rem idx ++
              [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem idx +
              (match a.preset with | .mainnet => 14 | .minimal => 10)) ∧
          (targetBalance m a < w →
            (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
            (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
            evs.flatMap Event.accesses =
              expectedLoopAccesses m a acc rem idx ++
              [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem idx +
              (match a.preset with | .mainnet => 13 | .minimal => 9))) ∧
        (withdrawnSumLoop m a acc rem idx = .error .overflow →
          (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
          (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem idx ∧
          evs.length = expectedLoopSteps m a acc rem idx) ∧
        (∀ p, f.mem.perm p = e.state.mem.perm p ∧
              (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
        Returned e f := by
  intro rem
  induction rem with
  | zero =>
    intro acc idx s hsum hacc_lt hrun hpc hmem hsp hx0 hx3 hx4 hx5 hx6 hx7 hsaved hx18 hx30
    have hload := hadm.1.2.loaded
    have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
      rw [← hp]; exact hload
    have hf4 : e.prog.fetchMem s.mem s.pc = some iCbzLoop := by
      rw [hp, hmem, hpc]
      simpa using fetch_shared hloadp (k := 4) (by omega)
    have hst4 := step_cbz e.prog s 5#5 0x28#64
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iCbzLoop s := ⟨_, rfl⟩
    have hzero : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; rfl
    have hs5_pc : s5.pc = e.base + 0x38#64 := by
      rw [hs5, hst4.1, hzero]; simp only [reduceIte, hpc]; exact base_add_eq e.base _ _ _ rfl
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hmem]
    have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hrun
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hsp
    have hs5_reg : ∀ k : BitVec 5, s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k; rw [hs5]; exact hst4.2.2.2.2.2 k
    have hs5_saved : ∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; change s5.readReg64 (.gpr _) = _; rw [hs5_reg]; exact hsaved k hk1 hk2
    have hs5_x18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s5.readReg64 (.gpr 18#5) = _; rw [hs5_reg]; exact hx18
    have hs5_x30 : s5.readReg64 (argReg 30) = ret e := by
      change s5.readReg64 (.gpr 30#5) = _; rw [hs5_reg]; exact hx30
    obtain ⟨f, evs_t, hw_t, hok_t, huf_t, hperm_t, hevs_t, hret_t⟩ :=
      tail_eval e m a hent hadm hp htext hmk s5 hs5_run hs5_pc hs5_mem hs5_sp
        (by rw [hs5_reg, hx0]) (by rw [hs5_reg, hx3]) (by rw [hs5_reg, hx4])
        hacc_lt (by rw [hs5_reg, hx7]) hs5_saved hs5_x18 hs5_x30
    have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent iCbzLoop s :: evs_t) := by
      refine dwalk_flat_step hrun hf4 rfl rfl ?_; rw [← hs5]; exact hw_t
    have ha4 : (e.mkEvent iCbzLoop s).accesses = [] := by rw [hmk]; rfl
    refine ⟨f, e.mkEvent iCbzLoop s :: evs_t, hwalk, ?_, ?_, hperm_t, ?_, hret_t⟩
    · intro w hw
      simp only [withdrawnSumLoop, Except.ok.injEq] at hw
      subst hw
      refine ⟨fun hle => ?_, fun hgt => ?_⟩
      · obtain ⟨hx0_t, hmem_t, hacc_t, hlen_t⟩ := hok_t hle
        refine ⟨hx0_t, hmem_t, ?_, ?_⟩
        · simp only [expectedLoopAccesses, List.nil_append, List.flatMap_cons, ha4, hacc_t]
        · simp only [expectedLoopSteps, Nat.zero_add, List.length_cons, hlen_t]
          cases a.preset <;> decide
      · obtain ⟨hx0_t, hmem_t, hacc_t, hlen_t⟩ := huf_t hgt
        refine ⟨hx0_t, hmem_t, ?_, ?_⟩
        · simp only [expectedLoopAccesses, List.nil_append, List.flatMap_cons, ha4, hacc_t]
        · simp only [expectedLoopSteps, Nat.zero_add, List.length_cons, hlen_t]
          cases a.preset <;> decide
    · intro hov; simp only [withdrawnSumLoop] at hov; cases hov
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · exact hevs_t ev hev
  | succ rem' ih =>
    intro acc idx s hsum hacc_lt hrun hpc hmem hsp hx0 hx3 hx4 hx5 hx6 hx7 hsaved hx18 hx30
    obtain ⟨_, _, _, _, _, _, _, _, _, hfit_w, _⟩ := hent
    have hload := hadm.1.2.loaded
    have hmem_m := hadm.1.2.memory
    have hrp := hadm.1.2.readPerm
    have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
      rw [← hp]; exact hload
    have hidx_lt : idx < withdrawalsCount m a := by omega
    have hwc_lt : withdrawalsCount m a < 2 ^ 64 := u64At_lt m _
    have hrem_lt : rem' + 1 < 2 ^ 64 := by omega
    have hfit_w' : a.withdrawals + (24 + listCount m a.withdrawals * 48) ≤ 2 ^ 64 := by
      simpa [Fits, withdrawalsBytes, withdrawalStride] using hfit_w
    have hmul_w : (idx + 1) * 48 ≤ listCount m a.withdrawals * 48 :=
      Nat.mul_le_mul_right 48 (by simpa [withdrawalsCount] using Nat.succ_le_of_lt hidx_lt)
    have hea_wval : addr (withdrawalAddr a idx) + 0x8#64 = addr (withdrawalAddr a idx + 8) := by
      apply addr_add_nat
      change a.withdrawals + 24 + idx * 48 + 8 < 2 ^ 64
      omega
    have hea_wamt : addr (withdrawalAddr a idx) + 0x28#64 = addr (withdrawalAddr a idx + 40) := by
      apply addr_add_nat
      change a.withdrawals + 24 + idx * 48 + 40 < 2 ^ 64
      omega
    have hea_wnext : addr (withdrawalAddr a idx) + (0x30#12 : BitVec 12).zeroExtend 64 =
        addr (withdrawalAddr a (idx + 1)) := by
      have h30 : (0x30#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 48 := by decide
      rw [h30, addr_add_wrap]
      simp only [withdrawalAddr, withdrawalStride, Nat.succ_mul, Nat.add_assoc]
    have hcan_wval : e.state.mem.canRead (addr (withdrawalAddr a idx + 8)) 8 = true :=
      canRead8_within hrp (within_wdr_field hfit_w hidx_lt (foff := 8) (by decide))
    have hcan_wamt : e.state.mem.canRead (addr (withdrawalAddr a idx + 40)) 8 = true :=
      canRead8_within hrp (within_wdr_field hfit_w hidx_lt (foff := 40) (by decide))
    have hval_wval : e.state.mem.read64 (addr (withdrawalAddr a idx + 8)) =
        BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
    have hval_wamt : e.state.mem.read64 (addr (withdrawalAddr a idx + 40)) =
        BitVec.ofNat 64 (withdrawalAmount m a idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
    -- Step 4: cbz x5, +0x28 (not taken since rem'+1 ≠ 0)
    have hf4 : e.prog.fetchMem s.mem s.pc = some iCbzLoop := by
      rw [hp, hmem, hpc]; simpa using fetch_shared hloadp (k := 4) (by omega)
    have hst4 := step_cbz e.prog s 5#5 0x28#64
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iCbzLoop s := ⟨_, rfl⟩
    have hnz : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5]
      apply Bool.eq_false_iff.mpr
      intro heq
      have h0 : BitVec.ofNat 64 (rem' + 1) = 0#64 := beq_iff_eq.mp heq
      have ht := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
      omega
    have hs5_pc : s5.pc = e.base + 0x14#64 := by
      rw [hs5, hst4.1, hnz]; simp only [Bool.false_eq_true, reduceIte, hpc]; exact base_add_eq e.base _ _ _ rfl
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hmem]
    have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hrun
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hsp
    have hs5_reg : ∀ k : BitVec 5, s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k; rw [hs5]; exact hst4.2.2.2.2.2 k
    -- Step 5: ldr x8, [x6, #8]
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some iLdrWdrVal := by
      rw [hp, hs5_mem, hs5_pc]; simpa using fetch_shared hloadp (k := 5) (by omega)
    have hea5 : s5.readReg64 (.gpr 6#5) + 0x8#64 = addr (withdrawalAddr a idx + 8) := by
      rw [hs5_reg, hx6]; exact hea_wval
    have hst5 := step_ldr_off e.prog s5 8#5 (by decide) 6#5 0x8#64 _ hea5
      (by rw [hs5_mem]; exact hcan_wval)
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iLdrWdrVal s5 := ⟨_, rfl⟩
    have hs6_pc : s6.pc = e.base + 0x18#64 := by rw [hs6, hst5.1, hs5_pc]; exact base_add_eq e.base _ _ _ rfl
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
    have hs6_x8 : s6.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
      rw [hs6, hst5.2.2.2.2.2.1, hs5_mem]; exact hval_wval
    have hs6_other : ∀ k : BitVec 5, k ≠ 8#5 → s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := by
      intro k hk; rw [hs6]; exact hst5.2.2.2.2.2.2 k hk
    -- Step 6: subs xzr, x8, x4
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some iCmpVal := by
      rw [hp, hs6_mem, hs6_pc]; simpa using fetch_shared hloadp (k := 6) (by omega)
    have hst6 := step_subs_xzr e.prog s6 8#5 4#5
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iCmpVal s6 := ⟨_, rfl⟩
    have hs7_pc : s7.pc = e.base + 0x1c#64 := by rw [hs7, hst6.1, hs6_pc]; exact base_add_eq e.base _ _ _ rfl
    have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst6.2.1, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
    have hs7_reg : ∀ k : BitVec 5, s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := by
      intro k; rw [hs7]; exact hst6.2.2.2.2.2 k
    have hs7_z : s7.pstate.z =
        decide (withdrawalValidatorIndex m a idx = targetValidatorIndex m a) := by
      rw [hs7, hst6.2.2.2.2.1, hs6_x8, hs6_other 4#5 (by decide), hs5_reg, hx4]
      by_cases heq : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
      · simp [heq]
      · have hne : BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) ≠
            BitVec.ofNat 64 (targetValidatorIndex m a) := by
          intro hb
          have ht := congrArg BitVec.toNat hb
          have hwvi_lt : withdrawalValidatorIndex m a idx < 2 ^ 64 := u64At_lt m _
          have htvi_lt : targetValidatorIndex m a < 2 ^ 64 := u64At_lt m _
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwvi_lt, Nat.mod_eq_of_lt htvi_lt] at ht
          exact heq ht
        simp [heq, hne]
    -- Step 7: b.ne +0x10
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iBneNext := by
      rw [hp, hs7_mem, hs7_pc]; simpa using fetch_shared hloadp (k := 7) (by omega)
    have hst7 := step_bcond e.prog s7 .NE 0x10#64
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iBneNext s7 := ⟨_, rfl⟩
    have hs8_mem : s8.mem = e.state.mem := by rw [hs8, hst7.2.1, hs7_mem]
    have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
    have hs8_sp : s8.sp = e.state.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
    have hs8_reg : ∀ k : BitVec 5, s8.readReg64 (.gpr k) = s7.readReg64 (.gpr k) := by
      intro k; rw [hs8]; exact hst7.2.2.2.2.2 k
    have ha4 : (e.mkEvent iCbzLoop s).accesses = [] := by rw [hmk]; rfl
    have ha5 : (e.mkEvent iLdrWdrVal s5).accesses = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrVal, MemWidth.bytes]
      have hm : evalAddrMode s5 (.Offset (.gpr 6#5) 0x8#64) = (addr (withdrawalAddr a idx + 8), none) := by
        dsimp only [evalAddrMode]; rw [hea5]
      rw [hm]
    have ha6 : (e.mkEvent iCmpVal s6).accesses = [] := by rw [hmk]; rfl
    have ha7 : (e.mkEvent iBneNext s7).accesses = [] := by rw [hmk]; rfl
    -- Helper tail for loop step 11..13 (`add x6, x6, #0x30`, `sub x5, x5, #1`, `b -> 4`)
    have hloop_step_next : ∀ {acc' : Nat} (hacc' : acc' < 2 ^ 64) (sN : Arm64.State),
        sN.status = .Running →
        sN.pc = e.base + 0x2c#64 →
        sN.mem = e.state.mem →
        sN.sp = e.state.sp →
        sN.readReg64 (.gpr 0#5) = addr a.state →
        sN.readReg64 (.gpr 3#5) = addr a.out →
        sN.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a) →
        sN.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) →
        sN.readReg64 (.gpr 6#5) = addr (withdrawalAddr a idx) →
        sN.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc' →
        (∀ k, 19 ≤ k → k ≤ 29 → sN.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
        sN.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
        sN.readReg64 (argReg 30) = ret e →
        ∃ f evs_n,
          DWalk e.prog e.mkEvent 0 sN f evs_n ∧
          (∀ w, withdrawnSumLoop m a acc' rem' (idx + 1) = .ok w →
            (w ≤ targetBalance m a →
              (f.readReg64 (argReg 0)).toNat = Status.OK ∧
              (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))).read8 p) ∧
              evs_n.flatMap Event.accesses =
                expectedLoopAccesses m a acc' rem' (idx + 1) ++
                [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
                 ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
                 ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
                 ⟨true, addr a.out, 8⟩] ∧
              evs_n.length = 3 + expectedLoopSteps m a acc' rem' (idx + 1) +
                (match a.preset with | .mainnet => 14 | .minimal => 10)) ∧
            (targetBalance m a < w →
              (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
              (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
              evs_n.flatMap Event.accesses =
                expectedLoopAccesses m a acc' rem' (idx + 1) ++
                [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
                 ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
                 ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
              evs_n.length = 3 + expectedLoopSteps m a acc' rem' (idx + 1) +
                (match a.preset with | .mainnet => 13 | .minimal => 9))) ∧
          (withdrawnSumLoop m a acc' rem' (idx + 1) = .error .overflow →
            (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
            (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
            evs_n.flatMap Event.accesses = expectedLoopAccesses m a acc' rem' (idx + 1) ∧
            evs_n.length = 3 + expectedLoopSteps m a acc' rem' (idx + 1)) ∧
          (∀ p, f.mem.perm p = e.state.mem.perm p ∧
                (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
          (∀ ev ∈ evs_n, ev.low = e.state.sp ∧ ev.target = none) ∧
          Returned e f := by
      intro acc' hacc' sN hN_run hN_pc hN_mem hN_sp hN_x0 hN_x3 hN_x4 hN_x5 hN_x6 hN_x7 hN_saved hN_x18 hN_x30
      -- 11: add x6, x6, #0x30
      have hf11 : e.prog.fetchMem sN.mem sN.pc = some iAddWdrStep := by
        rw [hp, hN_mem, hN_pc]; simpa using fetch_shared hloadp (k := 11) (by omega)
      have hst11 := step_add_imm e.prog sN 6#5 (by decide) 6#5 0x30#12
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst iAddWdrStep sN := ⟨_, rfl⟩
      have hs11_pc : s11.pc = e.base + 0x30#64 := by rw [hs11, hst11.1, hN_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs11_mem : s11.mem = e.state.mem := by rw [hs11, hst11.2.1, hN_mem]
      have hs11_run : s11.status = .Running := by rw [hs11, hst11.2.2.1]; exact hN_run
      have hs11_sp : s11.sp = e.state.sp := by rw [hs11, hst11.2.2.2.1]; exact hN_sp
      have hs11_x6 : s11.readReg64 (.gpr 6#5) = addr (withdrawalAddr a (idx + 1)) := by
        rw [hs11, hst11.2.2.2.2.2.1, hN_x6]; exact hea_wnext
      have hs11_other : ∀ k : BitVec 5, k ≠ 6#5 → s11.readReg64 (.gpr k) = sN.readReg64 (.gpr k) := by
        intro k hk; rw [hs11]; exact hst11.2.2.2.2.2.2 k hk
      -- 12: sub x5, x5, #1
      have hf12 : e.prog.fetchMem s11.mem s11.pc = some iSubRem := by
        rw [hp, hs11_mem, hs11_pc]; simpa using fetch_shared hloadp (k := 12) (by omega)
      have hst12 := step_sub_imm e.prog s11 5#5 (by decide) 5#5 1#12
      obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iSubRem s11 := ⟨_, rfl⟩
      have hs12_pc : s12.pc = e.base + 0x34#64 := by rw [hs12, hst12.1, hs11_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs12_mem : s12.mem = e.state.mem := by rw [hs12, hst12.2.1, hs11_mem]
      have hs12_run : s12.status = .Running := by rw [hs12, hst12.2.2.1]; exact hs11_run
      have hs12_sp : s12.sp = e.state.sp := by rw [hs12, hst12.2.2.2.1]; exact hs11_sp
      have hs12_x5 : s12.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem' := by
        rw [hs12, hst12.2.2.2.2.2.1, hs11_other 5#5 (by decide), hN_x5]
        have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [h1, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
        omega
      have hs12_other : ∀ k : BitVec 5, k ≠ 5#5 → s12.readReg64 (.gpr k) = s11.readReg64 (.gpr k) := by
        intro k hk; rw [hs12]; exact hst12.2.2.2.2.2.2 k hk
      -- 13: b -> 4
      have hf13 : e.prog.fetchMem s12.mem s12.pc = some iBLoop := by
        rw [hp, hs12_mem, hs12_pc]; simpa using fetch_shared hloadp (k := 13) (by omega)
      have hst13 := step_b e.prog s12 0xffffffffffffffdc#64
      obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst iBLoop s12 := ⟨_, rfl⟩
      have hs13_pc : s13.pc = e.base + 0x10#64 := by rw [hs13, hst13.1, hs12_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs13_mem : s13.mem = e.state.mem := by rw [hs13, hst13.2.1, hs12_mem]
      have hs13_run : s13.status = .Running := by rw [hs13, hst13.2.2.1]; exact hs12_run
      have hs13_sp : s13.sp = e.state.sp := by rw [hs13, hst13.2.2.2.1]; exact hs12_sp
      have hs13_reg : ∀ k : BitVec 5, s13.readReg64 (.gpr k) = s12.readReg64 (.gpr k) := by
        intro k; rw [hs13]; exact hst13.2.2.2.2.2 k
      have hpres13 : ∀ {k : BitVec 5}, k ≠ 5#5 → k ≠ 6#5 →
          s13.readReg64 (.gpr k) = sN.readReg64 (.gpr k) := by
        intro k hk5 hk6; rw [hs13_reg, hs12_other k hk5, hs11_other k hk6]
      have hs13_saved : ∀ k, 19 ≤ k → k ≤ 29 → s13.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
          intro t ht h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        change s13.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        rw [hpres13 (hne 5 (by omega)) (hne 6 (by omega))]; exact hN_saved k hk1 hk2
      have hs13_x18 : s13.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        change s13.readReg64 (.gpr 18#5) = _
        rw [hpres13 (by decide) (by decide)]; exact hN_x18
      have hs13_x30 : s13.readReg64 (argReg 30) = ret e := by
        change s13.readReg64 (.gpr 30#5) = _
        rw [hpres13 (by decide) (by decide)]; exact hN_x30
      obtain ⟨f, evs_ih, hw_ih, hok_ih, hov_ih, hperm_ih, hevs_ih, hret_ih⟩ :=
        ih acc' (idx + 1) s13 (by omega) hacc' hs13_run hs13_pc hs13_mem hs13_sp
          (by rw [hpres13 (by decide) (by decide), hN_x0])
          (by rw [hpres13 (by decide) (by decide), hN_x3])
          (by rw [hpres13 (by decide) (by decide), hN_x4])
          (by rw [hs13_reg, hs12_x5])
          (by rw [hs13_reg, hs12_other 6#5 (by decide), hs11_x6])
          (by rw [hpres13 (by decide) (by decide), hN_x7])
          hs13_saved hs13_x18 hs13_x30
      let evs_n := e.mkEvent iAddWdrStep sN :: e.mkEvent iSubRem s11 :: e.mkEvent iBLoop s12 :: evs_ih
      have hwalk : DWalk e.prog e.mkEvent 0 sN f evs_n := by
        refine dwalk_flat_step hN_run hf11 rfl rfl ?_; rw [← hs11]
        refine dwalk_flat_step hs11_run hf12 rfl rfl ?_; rw [← hs12]
        refine dwalk_flat_step hs12_run hf13 rfl rfl ?_; rw [← hs13]
        exact hw_ih
      have ha11 : (e.mkEvent iAddWdrStep sN).accesses = [] := by rw [hmk]; rfl
      have ha12 : (e.mkEvent iSubRem s11).accesses = [] := by rw [hmk]; rfl
      have ha13 : (e.mkEvent iBLoop s12).accesses = [] := by rw [hmk]; rfl
      refine ⟨f, evs_n, hwalk, ?_, ?_, hperm_ih, ?_, hret_ih⟩
      · intro w hw
        have hok_w := hok_ih w hw
        refine ⟨fun hle => ?_, fun hgt => ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hok_w.1 hle
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs_n, List.flatMap_cons, ha11, ha12, ha13, List.nil_append, h3]
          · simp only [evs_n, List.length_cons, h4]; omega
        · obtain ⟨h1, h2, h3, h4⟩ := hok_w.2 hgt
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs_n, List.flatMap_cons, ha11, ha12, ha13, List.nil_append, h3]
          · simp only [evs_n, List.length_cons, h4]; omega
      · intro hov
        obtain ⟨h1, h2, h3, h4⟩ := hov_ih hov
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs_n, List.flatMap_cons, ha11, ha12, ha13, List.nil_append, h3]
        · simp only [evs_n, List.length_cons, h4]; omega
      · intro ev hev
        simp only [evs_n, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev
        · rw [hmk]; exact ⟨hN_sp, rfl⟩
        · rw [hmk]; exact ⟨hs11_sp, rfl⟩
        · rw [hmk]; exact ⟨hs12_sp, rfl⟩
        · exact hevs_ih ev hev
    -- Now branch on validator_index equality
    by_cases heq : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · -- Match: falls through to word 8 (`0x20`)
      have hcond : ConditionHolds .NE s7.pstate = false := by
        simp [ConditionHolds, hs7_z, heq]
      have hs8_pc : s8.pc = e.base + 0x20#64 := by
        rw [hs8, hst7.1, hcond]; simp only [Bool.false_eq_true, reduceIte, hs7_pc]; exact base_add_eq e.base _ _ _ rfl
      -- Step 8: ldr x8, [x6, #0x28]
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iLdrWdrAmt := by
        rw [hp, hs8_mem, hs8_pc]; simpa using fetch_shared hloadp (k := 8) (by omega)
      have hea8 : s8.readReg64 (.gpr 6#5) + 0x28#64 = addr (withdrawalAddr a idx + 40) := by
        rw [hs8_reg, hs7_reg, hs6_other 6#5 (by decide), hs5_reg, hx6]; exact hea_wamt
      have hst8 := step_ldr_off e.prog s8 8#5 (by decide) 6#5 0x28#64 _ hea8
        (by rw [hs8_mem]; exact hcan_wamt)
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iLdrWdrAmt s8 := ⟨_, rfl⟩
      have hs9_pc : s9.pc = e.base + 0x24#64 := by rw [hs9, hst8.1, hs8_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs9_mem : s9.mem = e.state.mem := by rw [hs9, hst8.2.1, hs8_mem]
      have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
      have hs9_x8 : s9.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs9, hst8.2.2.2.2.2.1, hs8_mem]; exact hval_wamt
      have hs9_other : ∀ k : BitVec 5, k ≠ 8#5 → s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := by
        intro k hk; rw [hs9]; exact hst8.2.2.2.2.2.2 k hk
      -- Step 9: adds x7, x7, x8
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some iAddsSum := by
        rw [hp, hs9_mem, hs9_pc]; simpa using fetch_shared hloadp (k := 9) (by omega)
      have hst9 := step_adds_reg e.prog s9 7#5 (by decide) 7#5 8#5
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iAddsSum s9 := ⟨_, rfl⟩
      have hs10_pc : s10.pc = e.base + 0x28#64 := by rw [hs10, hst9.1, hs9_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs10_mem : s10.mem = e.state.mem := by rw [hs10, hst9.2.1, hs9_mem]
      have hs10_run : s10.status = .Running := by rw [hs10, hst9.2.2.1]; exact hs9_run
      have hs10_sp : s10.sp = e.state.sp := by rw [hs10, hst9.2.2.2.1]; exact hs9_sp
      have hs10_other : ∀ k : BitVec 5, k ≠ 7#5 → s10.readReg64 (.gpr k) = s9.readReg64 (.gpr k) := by
        intro k hk; rw [hs10]; exact hst9.2.2.2.2.2.2 k hk
      have hs10_x7 : s10.readReg64 (.gpr 7#5) =
          BitVec.ofNat 64 acc + BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs10, hst9.2.2.2.2.1, hs9_other 7#5 (by decide), hs8_reg, hs7_reg,
          hs6_other 7#5 (by decide), hs5_reg, hx7, hs9_x8]
      have hs10_c : s10.pstate.c = decide (2 ^ 64 ≤ acc + withdrawalAmount m a idx) := by
        rw [hs10, hst9.2.2.2.2.2.1, hs9_other 7#5 (by decide), hs8_reg, hs7_reg,
          hs6_other 7#5 (by decide), hs5_reg, hx7, hs9_x8]
        have hwamt_lt : withdrawalAmount m a idx < 2 ^ 64 := u64At_lt m _
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hwamt_lt]
      -- Step 10: b.cs err
      have hf10 : e.prog.fetchMem s10.mem s10.pc = some (iBcsErr a.preset) := by
        rw [hp, hs10_mem, hs10_pc]; simpa using fetch_shared hloadp (k := 10) (by omega)
      have hst10 := step_bcond e.prog s10 .CS (match a.preset with | .mainnet => 0x44#64 | .minimal => 0x34#64)
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst (iBcsErr a.preset) s10 := ⟨_, rfl⟩
      have hs11_mem : s11.mem = e.state.mem := by rw [hs11, hst10.2.1, hs10_mem]
      have hs11_run : s11.status = .Running := by rw [hs11, hst10.2.2.1]; exact hs10_run
      have hs11_sp : s11.sp = e.state.sp := by rw [hs11, hst10.2.2.2.1]; exact hs10_sp
      have hs11_reg : ∀ k : BitVec 5, s11.readReg64 (.gpr k) = s10.readReg64 (.gpr k) := by
        intro k; rw [hs11]; exact hst10.2.2.2.2.2 k
      have hpres11 : ∀ {k : BitVec 5}, k ≠ 7#5 → k ≠ 8#5 →
          s11.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk7 hk8
        rw [hs11_reg, hs10_other k hk7, hs9_other k hk8, hs8_reg, hs7_reg, hs6_other k hk8, hs5_reg]
      have hs11_saved : ∀ k, 19 ≤ k → k ≤ 29 → s11.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
          intro t ht h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        change s11.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        rw [hpres11 (hne 7 (by omega)) (hne 8 (by omega))]; exact hsaved k hk1 hk2
      have hs11_x18 : s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        change s11.readReg64 (.gpr 18#5) = _
        rw [hpres11 (by decide) (by decide)]; exact hx18
      have hs11_x30 : s11.readReg64 (argReg 30) = ret e := by
        change s11.readReg64 (.gpr 30#5) = _
        rw [hpres11 (by decide) (by decide)]; exact hx30
      have ha8 : (e.mkEvent iLdrWdrAmt s8).accesses = [⟨false, addr (withdrawalAddr a idx + 40), 8⟩] := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrAmt, MemWidth.bytes]
        have hm : evalAddrMode s8 (.Offset (.gpr 6#5) 0x28#64) = (addr (withdrawalAddr a idx + 40), none) := by
          dsimp only [evalAddrMode]; rw [hea8]
        rw [hm]
      have ha9 : (e.mkEvent iAddsSum s9).accesses = [] := by rw [hmk]; rfl
      have ha10 : (e.mkEvent (iBcsErr a.preset) s10).accesses = [] := by rw [hmk]; rfl
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · -- No overflow: falls through to `hloop_step_next`
        have hcond10 : ConditionHolds .CS s10.pstate = false := by
          simp [ConditionHolds, hs10_c]; omega
        have hs11_pc : s11.pc = e.base + 0x2c#64 := by
          rw [hs11, hst10.1, hcond10]; simp only [Bool.false_eq_true, reduceIte, hs10_pc]
          exact base_add_eq e.base _ _ _ rfl
        have hs11_x7 : s11.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs11_reg, hs10_x7]
          apply BitVec.eq_of_toNat_eq
          have hwamt_lt : withdrawalAmount m a idx < 2 ^ 64 :=
            u64At_lt m (withdrawalAddr a idx + 40)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hwamt_lt, Nat.mod_eq_of_lt hov]
        obtain ⟨f, evs_n, hw_n, hok_n, hov_n, hperm_n, hevs_n, hret_n⟩ :=
          hloop_step_next hov s11 hs11_run hs11_pc hs11_mem hs11_sp
            (by rw [hpres11 (by decide) (by decide), hx0])
            (by rw [hpres11 (by decide) (by decide), hx3])
            (by rw [hpres11 (by decide) (by decide), hx4])
            (by rw [hpres11 (by decide) (by decide), hx5])
            (by rw [hpres11 (by decide) (by decide), hx6])
            hs11_x7 hs11_saved hs11_x18 hs11_x30
        let evs := e.mkEvent iCbzLoop s :: e.mkEvent iLdrWdrVal s5 :: e.mkEvent iCmpVal s6 ::
          e.mkEvent iBneNext s7 :: e.mkEvent iLdrWdrAmt s8 :: e.mkEvent iAddsSum s9 ::
          e.mkEvent (iBcsErr a.preset) s10 :: evs_n
        have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
          refine dwalk_flat_step hrun hf4 rfl rfl ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf5 rfl rfl ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf6 rfl rfl ?_; rw [← hs7]
          refine dwalk_flat_step hs7_run hf7 rfl rfl ?_; rw [← hs8]
          refine dwalk_flat_step hs8_run hf8 rfl rfl ?_; rw [← hs9]
          refine dwalk_flat_step hs9_run hf9 rfl rfl ?_; rw [← hs10]
          refine dwalk_flat_step hs10_run hf10 rfl rfl ?_; rw [← hs11]
          exact hw_n
        refine ⟨f, evs, hwalk, ?_, ?_, hperm_n, ?_, hret_n⟩
        · intro w hw
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw
          have hok_w := hok_n w hw
          refine ⟨fun hle => ?_, fun hgt => ?_⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hok_w.1 hle
            refine ⟨h1, h2, ?_, ?_⟩
            · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
                List.flatMap_cons, ha4, ha5, ha6, ha7, ha8, ha9, ha10, h3,
                List.nil_append, List.cons_append]
            · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
          · obtain ⟨h1, h2, h3, h4⟩ := hok_w.2 hgt
            refine ⟨h1, h2, ?_, ?_⟩
            · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
                List.flatMap_cons, ha4, ha5, ha6, ha7, ha8, ha9, ha10, h3,
                List.nil_append, List.cons_append]
            · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
        · intro herr
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at herr
          obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
              List.flatMap_cons, ha4, ha5, ha6, ha7, ha8, ha9, ha10, h3,
              List.nil_append, List.cons_append]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
        · intro ev hev
          simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
          · rw [hmk]; exact ⟨hsp, rfl⟩
          · rw [hmk]; exact ⟨hs5_sp, rfl⟩
          · rw [hmk]; exact ⟨hs6_sp, rfl⟩
          · rw [hmk]; exact ⟨hs7_sp, rfl⟩
          · rw [hmk]; exact ⟨hs8_sp, rfl⟩
          · rw [hmk]; exact ⟨hs9_sp, rfl⟩
          · rw [hmk]; exact ⟨hs10_sp, rfl⟩
          · exact hevs_n ev hev
      · -- Overflow: branches to `err_tail_eval`
        have hcond10 : ConditionHolds .CS s10.pstate = true := by
          simp [ConditionHolds, hs10_c]; omega
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * tailIdx a.preset 7) := by
          rw [hs11, hst10.1, hcond10]; simp only [reduceIte, hs10_pc]
          exact base_loop_bcs_err e.base a.preset
        obtain ⟨f, evs_err, hw_err, hf_x0, hf_mem, hacc_err, hlen_err, hevs_err, hret_err⟩ :=
          err_tail_eval e m a hload hp hmk s11 hs11_run hs11_pc hs11_mem hs11_sp
            hs11_saved hs11_x18 hs11_x30
        let evs := e.mkEvent iCbzLoop s :: e.mkEvent iLdrWdrVal s5 :: e.mkEvent iCmpVal s6 ::
          e.mkEvent iBneNext s7 :: e.mkEvent iLdrWdrAmt s8 :: e.mkEvent iAddsSum s9 ::
          e.mkEvent (iBcsErr a.preset) s10 :: evs_err
        have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
          refine dwalk_flat_step hrun hf4 rfl rfl ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf5 rfl rfl ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf6 rfl rfl ?_; rw [← hs7]
          refine dwalk_flat_step hs7_run hf7 rfl rfl ?_; rw [← hs8]
          refine dwalk_flat_step hs8_run hf8 rfl rfl ?_; rw [← hs9]
          refine dwalk_flat_step hs9_run hf9 rfl rfl ?_; rw [← hs10]
          refine dwalk_flat_step hs10_run hf10 rfl rfl ?_; rw [← hs11]
          exact hw_err
        refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, hret_err⟩
        · intro w hw
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw
          cases hw
        · intro _
          refine ⟨hf_x0, fun p => by rw [hf_mem, hs11_mem], ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
              List.flatMap_cons, ha4, ha5, ha6, ha7, ha8, ha9, ha10, hacc_err,
              List.nil_append, List.cons_append]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, hlen_err]
        · intro p; rw [hf_mem, hs11_mem]; exact ⟨rfl, id⟩
        · intro ev hev
          simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
          · rw [hmk]; exact ⟨hsp, rfl⟩
          · rw [hmk]; exact ⟨hs5_sp, rfl⟩
          · rw [hmk]; exact ⟨hs6_sp, rfl⟩
          · rw [hmk]; exact ⟨hs7_sp, rfl⟩
          · rw [hmk]; exact ⟨hs8_sp, rfl⟩
          · rw [hmk]; exact ⟨hs9_sp, rfl⟩
          · rw [hmk]; exact ⟨hs10_sp, rfl⟩
          · exact hevs_err ev hev
    · -- Mismatch: branches directly to word 11 (`0x2c`) -> `hloop_step_next`
      have hcond : ConditionHolds .NE s7.pstate = true := by
        simp [ConditionHolds, hs7_z, heq]
      have hs8_pc : s8.pc = e.base + 0x2c#64 := by
        rw [hs8, hst7.1, hcond]; simp only [reduceIte, hs7_pc]; exact base_add_eq e.base _ _ _ rfl
      have hpres8 : ∀ {k : BitVec 5}, k ≠ 8#5 → s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk8; rw [hs8_reg, hs7_reg, hs6_other k hk8, hs5_reg]
      have hs8_saved : ∀ k, 19 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : (BitVec.ofNat 5 k) ≠ 8#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        change s8.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        rw [hpres8 hne]; exact hsaved k hk1 hk2
      have hs8_x18 : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        change s8.readReg64 (.gpr 18#5) = _; rw [hpres8 (by decide)]; exact hx18
      have hs8_x30 : s8.readReg64 (argReg 30) = ret e := by
        change s8.readReg64 (.gpr 30#5) = _; rw [hpres8 (by decide)]; exact hx30
      obtain ⟨f, evs_n, hw_n, hok_n, hov_n, hperm_n, hevs_n, hret_n⟩ :=
        hloop_step_next hacc_lt s8 hs8_run hs8_pc hs8_mem hs8_sp
          (by rw [hpres8 (by decide), hx0])
          (by rw [hpres8 (by decide), hx3])
          (by rw [hpres8 (by decide), hx4])
          (by rw [hpres8 (by decide), hx5])
          (by rw [hpres8 (by decide), hx6])
          (by rw [hpres8 (by decide), hx7])
          hs8_saved hs8_x18 hs8_x30
      let evs := e.mkEvent iCbzLoop s :: e.mkEvent iLdrWdrVal s5 :: e.mkEvent iCmpVal s6 ::
        e.mkEvent iBneNext s7 :: evs_n
      have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
        refine dwalk_flat_step hrun hf4 rfl rfl ?_; rw [← hs5]
        refine dwalk_flat_step hs5_run hf5 rfl rfl ?_; rw [← hs6]
        refine dwalk_flat_step hs6_run hf6 rfl rfl ?_; rw [← hs7]
        refine dwalk_flat_step hs7_run hf7 rfl rfl ?_; rw [← hs8]
        exact hw_n
      refine ⟨f, evs, hwalk, ?_, ?_, hperm_n, ?_, hret_n⟩
      · intro w hw
        simp only [withdrawnSumLoop, heq, ↓reduceIte] at hw
        have hok_w := hok_n w hw
        refine ⟨fun hle => ?_, fun hgt => ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hok_w.1 hle
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte,
              List.flatMap_cons, ha4, ha5, ha6, ha7, h3, List.nil_append, List.cons_append]
          · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
        · obtain ⟨h1, h2, h3, h4⟩ := hok_w.2 hgt
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte,
              List.flatMap_cons, ha4, ha5, ha6, ha7, h3, List.nil_append, List.cons_append]
          · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · intro herr
        simp only [withdrawnSumLoop, heq, ↓reduceIte] at herr
        obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte,
            List.flatMap_cons, ha4, ha5, ha6, ha7, h3, List.nil_append, List.cons_append]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | hev
        · rw [hmk]; exact ⟨hsp, rfl⟩
        · rw [hmk]; exact ⟨hs5_sp, rfl⟩
        · rw [hmk]; exact ⟨hs6_sp, rfl⟩
        · rw [hmk]; exact ⟨hs7_sp, rfl⟩
        · exact hevs_n ev hev

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
      Returned e f := by
  have hent_orig := hent
  have hadm_orig := hadm
  obtain ⟨⟨_, hbase⟩, hvarm⟩ := hadm
  obtain ⟨v, hv, hvp, hp_img, htb_img, hmk, heo⟩ := hvarm
  have hvw := variantWords_eq_presetWords hv hvp
  have hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    rw [hp_img, hvw]
  have htext : e.textBytes = 4 * (presetWords a.preset).size := by
    rw [htb_img, hvw]
  have hload := hbase.loaded
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  have hrun := hbase.running
  have hpc0 : e.state.pc = e.base + 0#64 := by
    rw [hbase.pc, heo]
  have hmem_m := hbase.memory
  have hrp := hbase.readPerm
  obtain ⟨_, hfit_st, _, _, hfit_bal, _, hfit_vi, hlt_bal, _, hfit_w, _, hfit_out,
    hapart_st, hapart_bal, hapart_vi, hapart_w⟩ := hent
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, argReg] using hbase.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.validator_index := by
    simpa [argsList, argReg] using hbase.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.withdrawals := by
    simpa [argsList, argReg] using hbase.argRegs 2 (by simp [argsList])
  have hx3 : e.state.readReg64 (.gpr 3#5) = addr a.out := by
    simpa [argsList, argReg] using hbase.argRegs 3 (by simp [argsList])
  have hcan_vi : e.state.mem.canRead (addr a.validator_index) 8 = true :=
    canRead8_within hrp (within_val_idx hfit_vi)
  have hcan_wc : e.state.mem.canRead (addr (a.withdrawals + 16)) 8 = true :=
    canRead8_within hrp (within_wdr_cnt hfit_w)
  have hval_vi : e.state.mem.read64 (addr a.validator_index) =
      BitVec.ofNat 64 (targetValidatorIndex m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hval_wc : e.state.mem.read64 (addr (a.withdrawals + 16)) =
      BitVec.ofNat 64 (withdrawalsCount m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hea_wc : e.state.readReg64 (.gpr 2#5) + 0x10#64 = addr (a.withdrawals + 16) := by
    rw [hx2]; apply addr_add_nat; unfold Fits withdrawalsBytes at hfit_w; omega
  have hea_wp : e.state.readReg64 (.gpr 2#5) + (0x18#12 : BitVec 12).zeroExtend 64 =
      addr (withdrawalAddr a 0) := by
    rw [hx2]
    have h18 : (0x18#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 24 := by decide
    rw [h18, addr_add_wrap]
    rfl
  -- 0: ldr x4, [x1]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrValIdx := by
    rw [hp, hpc0]; simpa using fetch_shared hloadp (k := 0) (by omega)
  have hea0 : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.validator_index := by
    rw [hx1, BitVec.add_zero]
  have hst0 := step_ldr_off e.prog e.state 4#5 (by decide) 1#5 0#64 _ hea0 hcan_vi
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrValIdx e.state := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + 0x4#64 := by rw [hs1, hst0.1, hpc0]; exact base_add_eq e.base _ _ _ rfl
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1]; exact hst0.2.1
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1]; exact hst0.2.2.2.1
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (targetValidatorIndex m a) := by
    rw [hs1, hst0.2.2.2.2.2.1]; exact hval_vi
  have hs1_other : ∀ k : BitVec 5, k ≠ 4#5 → s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
    intro k hk; rw [hs1]; exact hst0.2.2.2.2.2.2 k hk
  -- 1: ldr x5, [x2, #0x10]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrWdrCnt := by
    rw [hp, hs1_mem, hs1_pc]; simpa using fetch_shared hloadp (k := 1) (by omega)
  have hea1 : s1.readReg64 (.gpr 2#5) + 0x10#64 = addr (a.withdrawals + 16) := by
    rw [hs1_other 2#5 (by decide)]; exact hea_wc
  have hst1 := step_ldr_off e.prog s1 5#5 (by decide) 2#5 0x10#64 _ hea1
    (by rw [hs1_mem]; exact hcan_wc)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrWdrCnt s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = e.base + 0x8#64 := by rw [hs2, hst1.1, hs1_pc]; exact base_add_eq e.base _ _ _ rfl
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (withdrawalsCount m a) := by
    rw [hs2, hst1.2.2.2.2.2.1, hs1_mem]; exact hval_wc
  have hs2_other : ∀ k : BitVec 5, k ≠ 5#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := by
    intro k hk; rw [hs2]; exact hst1.2.2.2.2.2.2 k hk
  -- 2: add x6, x2, #0x18
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iAddWdrPtr := by
    rw [hp, hs2_mem, hs2_pc]; simpa using fetch_shared hloadp (k := 2) (by omega)
  have hst2 := step_add_imm e.prog s2 6#5 (by decide) 2#5 0x18#12
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iAddWdrPtr s2 := ⟨_, rfl⟩
  have hs3_pc : s3.pc = e.base + 0xc#64 := by rw [hs3, hst2.1, hs2_pc]; exact base_add_eq e.base _ _ _ rfl
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
  have hs3_x6 : s3.readReg64 (.gpr 6#5) = addr (withdrawalAddr a 0) := by
    rw [hs3, hst2.2.2.2.2.2.1, hs2_other 2#5 (by decide), hs1_other 2#5 (by decide)]
    exact hea_wp
  have hs3_other : ∀ k : BitVec 5, k ≠ 6#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
    intro k hk; rw [hs3]; exact hst2.2.2.2.2.2.2 k hk
  -- 3: movz x7, #0
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some iMovZeroSum := by
    rw [hp, hs3_mem, hs3_pc]; simpa using fetch_shared hloadp (k := 3) (by omega)
  have hst3 := step_movz e.prog s3 7#5 (by decide) 0#16 0
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iMovZeroSum s3 := ⟨_, rfl⟩
  have hs4_pc : s4.pc = e.base + 0x10#64 := by rw [hs4, hst3.1, hs3_pc]; exact base_add_eq e.base _ _ _ rfl
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
  have hs4_x7 : s4.readReg64 (.gpr 7#5) = BitVec.ofNat 64 0 := by
    rw [hs4, hst3.2.2.2.2.2.1]; decide
  have hs4_other : ∀ k : BitVec 5, k ≠ 7#5 → s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := by
    intro k hk; rw [hs4]; exact hst3.2.2.2.2.2.2 k hk
  have hpres4 : ∀ {k : BitVec 5}, k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 →
      s4.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
    intro k hk4 hk5 hk6 hk7
    rw [hs4_other k hk7, hs3_other k hk6, hs2_other k hk5, hs1_other k hk4]
  have hs4_saved : ∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
      intro t ht h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    change s4.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    exact hpres4 (hne 4 (by omega)) (hne 5 (by omega)) (hne 6 (by omega)) (hne 7 (by omega))
  have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s4.readReg64 (.gpr 18#5) = _; exact hpres4 (by decide) (by decide) (by decide) (by decide)
  have hs4_x30 : s4.readReg64 (argReg 30) = ret e := by
    change s4.readReg64 (.gpr 30#5) = _; exact hpres4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨f, evs_l, hw_l, hok_l, hov_l, _, hevs_l, hret_l⟩ :=
    loop_eval e m a hent_orig hadm_orig hp htext hmk (withdrawalsCount m a) 0 0 s4
      (Nat.zero_add _) (by decide) hs4_run hs4_pc hs4_mem hs4_sp
      (by rw [hpres4 (by decide) (by decide) (by decide) (by decide), hx0])
      (by rw [hpres4 (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs4_other 4#5 (by decide), hs3_other 4#5 (by decide), hs2_other 4#5 (by decide), hs1_x4])
      (by rw [hs4_other 5#5 (by decide), hs3_other 5#5 (by decide), hs2_x5])
      (by rw [hs4_other 6#5 (by decide), hs3_x6])
      hs4_x7 hs4_saved hs4_x18 hs4_x30
  let evs := e.mkEvent iLdrValIdx e.state :: e.mkEvent iLdrWdrCnt s1 ::
    e.mkEvent iAddWdrPtr s2 :: e.mkEvent iMovZeroSum s3 :: evs_l
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
    refine dwalk_flat_step hrun hf0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run hf3 rfl rfl ?_; rw [← hs4]
    exact hw_l
  have ha0 : (e.mkEvent iLdrValIdx e.state).accesses = [⟨false, addr a.validator_index, 8⟩] := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrValIdx, MemWidth.bytes]
    have hm : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.validator_index, none) := by
      dsimp only [evalAddrMode]; rw [hea0]
    rw [hm]
  have ha1 : (e.mkEvent iLdrWdrCnt s1).accesses = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrCnt, MemWidth.bytes]
    have hm : evalAddrMode s1 (.Offset (.gpr 2#5) 0x10#64) = (addr (a.withdrawals + 16), none) := by
      dsimp only [evalAddrMode]; rw [hea1]
    rw [hm]
  have ha2 : (e.mkEvent iAddWdrPtr s2).accesses = [] := by rw [hmk]; rfl
  have ha3 : (e.mkEvent iMovZeroSum s3).accesses = [] := by rw [hmk]; rfl
  have hevs_tgt : ∀ ev ∈ evs, ev.target = none := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev
    · rw [hmk]; rfl
    · rw [hmk]; rfl
    · rw [hmk]; rfl
    · rw [hmk]; rfl
    · exact (hevs_l ev hev).2
  have hevs_sp : ∀ ev ∈ evs, ev.low = e.state.sp := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev
    · rw [hmk]; rfl
    · rw [hmk]; exact hs1_sp
    · rw [hmk]; exact hs2_sp
    · rw [hmk]; exact hs3_sp
    · exact (hevs_l ev hev).1
  have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs hevs_tgt
  have hstack : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs hevs_sp
  have hreads_loop : ∀ (rem acc idx : Nat), idx + rem ≤ withdrawalsCount m a →
      ∀ da ∈ expectedLoopAccesses m a acc rem idx,
        da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
    intro rem
    induction rem with
    | zero => intro acc idx _ da hda; simp [expectedLoopAccesses] at hda
    | succ rem' ih =>
      intro acc idx hle da hda
      have hidx : idx < withdrawalsCount m a := by omega
      unfold expectedLoopAccesses at hda
      split at hda
      · dsimp only at hda; split at hda
        · simp only [List.mem_cons] at hda
          rcases hda with rfl | rfl | hda
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_wdr_field hfit_w hidx (foff := 8) (by decide) j hj
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_wdr_field hfit_w hidx (foff := 40) (by decide) j hj
          · exact ih _ (idx + 1) (by omega) da hda
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with rfl | rfl
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_wdr_field hfit_w hidx (foff := 8) (by decide) j hj
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_wdr_field hfit_w hidx (foff := 40) (by decide) j hj
      · simp only [List.mem_cons] at hda
        rcases hda with rfl | hda
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_wdr_field hfit_w hidx (foff := 8) (by decide) j hj
        · exact ih acc (idx + 1) (by omega) da hda
  have hreads_all : ∀ da ∈ expectedAccesses m a,
      (da.write = false → ∀ p ∈ DataAccess.addresses da, spec.readable m a p) ∧
      (da.write = true → ∀ p ∈ DataAccess.addresses da, spec.writable m a p) := by
    have hpre_r : ∀ da ∈ [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩],
        da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
      intro da hda
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_val_idx hfit_vi j hj
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_wdr_cnt hfit_w j hj
    have htail_r : ∀ da ∈ [
        ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
        ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
        ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩],
        da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
      intro da hda
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_state_field hfit_st (balancesOffset a.preset) (by cases a.preset <;> decide) j hj
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_state_field hfit_st (balancesOffset a.preset + 8) (by cases a.preset <;> decide) j hj
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_bal_elem hfit_bal hlt_bal j hj
    intro da hda
    unfold expectedAccesses at hda
    cases hexp : expectedWithdrawn m a <;> simp only [hexp] at hda
    · simp only [List.mem_append] at hda
      rcases hda with h | h
      · have hr := hpre_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
      · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
        exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
    · split at hda
      · simp only [List.mem_append, List.mem_singleton] at hda
        rcases hda with ((h | h) | h) | rfl
        · have hr := hpre_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
          exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := htail_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · refine ⟨(fun hw => by cases hw), fun _ p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_out hfit_out j hj
      · simp only [List.mem_append] at hda
        rcases hda with (h | h) | h
        · have hr := hpre_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
          exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := htail_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
  have hcore :
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.result m a (f.readReg64 (argReg 0)).toNat (fun p => f.mem.read8 p) ∧
      (∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p → f.mem.read8 p = m p) := by
    have hacc_pre : (e.mkEvent iLdrValIdx e.state :: e.mkEvent iLdrWdrCnt s1 ::
        e.mkEvent iAddWdrPtr s2 :: e.mkEvent iMovZeroSum s3 :: evs_l).flatMap Event.accesses =
        [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩] ++
        evs_l.flatMap Event.accesses := by
      simp only [List.flatMap_cons, ha0, ha1, ha2, ha3, List.nil_append, List.cons_append]
    cases hexp : expectedWithdrawn m a with
    | error err =>
      have hov_eq : expectedWithdrawn m a = .error .overflow :=
        (withdrawnSumLoop_error_eq hexp).symm ▸ hexp
      have hov_loop : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 = .error .overflow := hov_eq
      obtain ⟨hx0_f, hmem_f, hacc_f, hlen_f⟩ := hov_l hov_loop
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hov_eq]
      · simp only [evs, List.length_cons, hlen_f]; unfold expectedSteps; simp [hov_eq]; omega
      · exact spec_result_of_cases hlt_bal (fun _ => hx0_f)
          (fun w hw _ => by rw [hov_eq] at hw; cases hw)
          (fun w hw _ => by rw [hov_eq] at hw; cases hw)
      · intro p _ _ _; rw [hmem_f p, hmem_m p]
    | ok w =>
      have hw_loop : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 = .ok w := hexp
      have hw_ok := hok_l w hw_loop
      by_cases hle : w ≤ targetBalance m a
      · obtain ⟨hx0_f, hmem_f, hacc_f, hlen_f⟩ := hw_ok.1 hle
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hexp, hle, List.append_assoc]
        · simp only [evs, List.length_cons, hlen_f]; unfold expectedSteps; simp [hexp, hle]
          cases a.preset <;> dsimp only <;> omega
        · have hmem_ok : HoldsU64 (fun p => f.mem.read8 p) a.out (targetBalance m a - w) := by
            have hdiff_lt : targetBalance m a - w < 2 ^ 64 := by
              have := u64At_lt m (balanceAddr m a (targetValidatorIndex m a))
              change targetBalance m a < 2 ^ 64 at this; omega
            refine ⟨hdiff_lt, ?_⟩
            have hu_eq : u64At (fun p => f.mem.read8 p) a.out =
                u64At (fun p => (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))).read8 p) a.out := by
              apply u64At_eq_of_agree; intro j _; exact hmem_f _
            rw [hu_eq, readLE_write64 e.state.mem a.out _ hfit_out,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt]
          exact spec_result_of_cases hlt_bal (fun h => by rw [hexp] at h; cases h)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; exact ⟨hx0_f, hmem_ok⟩)
            (fun w' hw' hgt => by rw [hexp] at hw'; cases hw'; omega)
        · intro p hnw _ _
          rw [hmem_f p, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem_m p]
      · have hgt : targetBalance m a < w := by omega
        obtain ⟨hx0_f, hmem_f, hacc_f, hlen_f⟩ := hw_ok.2 hgt
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hexp, hle]
        · simp only [evs, List.length_cons, hlen_f]; unfold expectedSteps; simp [hexp, hle]
          cases a.preset <;> dsimp only <;> omega
        · exact spec_result_of_cases hlt_bal (fun h => by rw [hexp] at h; cases h)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; omega)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; exact hx0_f)
        · intro p _ _ _; rw [hmem_f p, hmem_m p]
  rcases hcore with ⟨hacc_eq, hlen_eq, hres, hunch⟩
  have hguar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) :=
    { result := hres
      writes := fun p hp => by
        simp only [project, dataBytes, hacc_eq, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨hp1, _, _⟩
        simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
        rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
        exact Or.inl ((hreads_all da hda_mem).2 hda_w p hp_da)
      reads := fun p hp => by
        simp only [project, dataBytes, hacc_eq, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨hp1, _, _⟩
        simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
        rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
        exact Or.inl ((hreads_all da hda_mem).1 hda_w p hp_da)
      unchanged := hunch
      rollback := fun hnz p _ => by
        cases hexp : expectedWithdrawn m a with
        | error err =>
          have hov_eq : expectedWithdrawn m a = .error .overflow :=
            (withdrawnSumLoop_error_eq hexp).symm ▸ hexp
          exact (hov_l hov_eq).2.1 p |>.trans (hmem_m p)
        | ok w =>
          by_cases hle : w ≤ targetBalance m a
          · have hst0 := ((hok_l w hexp).1 hle).1
            change (f.readReg64 (argReg 0)).toNat = Status.OK at hst0
            simp only [project] at hnz
            exact absurd hst0 hnz
          · exact ((hok_l w hexp).2 (by omega)).2.1 p |>.trans (hmem_m p)
      noFailedEffects := fun _ => by simp [project]
      calls := by simp [project, hcalls]
      effects := by simp [project, spec, GetBalanceAfterWithdrawals.spec]
      stack := by simp [project, hstack, spec, GetBalanceAfterWithdrawals.spec]
      steps := by
        simp only [project, hlen_eq]
        exact expectedSteps_bound m a }
  exact ⟨f, evs, hwalk, hacc_eq, hlen_eq, hevs_tgt, hevs_sp, hguar, hret_l⟩

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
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
  have hpred : (fun p => !decide (Contract.stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    simp only [Contract.stack, image, hb, ht, hsp, hsb]
  simp only [dataBytes, hacc, hpred]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp =>
    hmem_agree p hp (by simp [spec, GetBalanceAfterWithdrawals.spec])
  obtain ⟨hacc_eq, hlen_eq⟩ := expected_agree hent1 hagree
  have hacc12 : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hacc_eq]
  have hlen12 : evs1.length = evs2.length := by
    rw [hlen1, hlen2, hlen_eq]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc12
  · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc12
  · dsimp only [project]; rw [calls_eq_nil_of_all e₁ evs1 hcalls1, calls_eq_nil_of_all e₂ evs2 hcalls2]
  · dsimp only [project]; exact hlen12

/-! ### Non-Vacuity Witness -/

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101bf0) ∨
         (0x110000 ≤ p.toNat ∧ p.toNat < 0x110008) ∨
         (0x120000 ≤ p.toNat ∧ p.toNat < 0x120018) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  (nvBaseMem.write64 (addr (0x100000 + balancesOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).write64
    (addr (0x100000 + balancesOffset .minimal + 8)) 1#64

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x110000, 0x120000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.validator_index)).write
      2#5 (addr a.withdrawals)).write 3#5 (addr a.out)
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := nvMem
      status := .Running }
  let e : Env :=
    { state := s
      prog := nvProg
      base := base
      textBytes := 100
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded base (presetWords .minimal) (by decide) (by decide)
  have hBaseLoad : nvProg.CodeLoaded nvBaseMem := by
    rw [Arm64.Program.CodeLoaded] at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : nvProg.code.length = 100 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi100 : i < 100 := by rwa [hlen] at hi
    have hbase_nat : base.toNat = 0x400000 := rfl
    have hlo : 0x400000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x400000 ≤ (base + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hhi : (nvProg.base + BitVec.ofNat 64 i).toNat < 0x400064 := by
      change (base + BitVec.ofNat 64 i).toNat < 0x400064
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x101bf0) ∨
        (0x110000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x110008) ∨
        (0x120000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x120018) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; simp only [hnot, ite_false]
    obtain ⟨hr, hp, hl⟩ := hbytes i hi
    refine ⟨?_, ?_, ?_⟩
    · simpa [Arm64.Memory.read8, hcell] using hr
    · simpa [Arm64.Memory.perm, hcell] using hp
    · simpa [Arm64.Memory.isLazyFree, hcell] using hl
  have hLoaded : nvProg.CodeLoaded nvMem := by
    have hws : (presetWords .minimal).size = 25 := by decide
    have hdisj1 : ∀ p, Within (0x100000 + balancesOffset .minimal) 8 p →
        ¬Within base.toNat (4 * (presetWords .minimal).size) p := by
      intro p hp hw
      simp only [Within, balancesOffset, hws] at hp hw
      have hb : base.toNat = 0x400000 := rfl
      omega
    have hdisj2 : ∀ p, Within (0x100000 + balancesOffset .minimal + 8) 8 p →
        ¬Within base.toNat (4 * (presetWords .minimal).size) p := by
      intro p hp hw
      simp only [Within, balancesOffset, hws] at hp hw
      have hb : base.toNat = 0x400000 := rfl
      omega
    have hm1 := codeLoaded_write64 (out := 0x100000 + balancesOffset .minimal)
      hBaseLoad (by unfold Fits balancesOffset; decide) hdisj1
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
    exact codeLoaded_write64 (out := 0x100000 + balancesOffset .minimal + 8)
      hm1 (by unfold Fits balancesOffset; decide) hdisj2 1#64
  have hbo_val : balancesPartOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    have heq : ∀ p, Within (0x100000 + balancesOffset .minimal) 8 p →
        nvMem.read8 p = (nvBaseMem.write64 (addr (0x100000 + balancesOffset .minimal))
          (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).read8 p := by
      intro p hp
      apply read8_write64_outside _ (0x100000 + balancesOffset .minimal + 8)
        (by unfold Fits balancesOffset; decide)
      simp only [Within, balancesOffset] at hp ⊢; omega
    have hu : u64At (fun p => nvMem.read8 p) (0x100000 + balancesOffset .minimal) =
        u64At (fun p => (nvBaseMem.write64 (addr (0x100000 + balancesOffset .minimal))
          (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).read8 p)
          (0x100000 + balancesOffset .minimal) := by
      apply u64At_eq_of_agree; intro j hj
      exact heq _ (addr_within_sub (by change (0x100000 + balancesOffset .minimal) + 8 ≤ 2 ^ 64; decide) (off := 0) (by omega) hj)
    unfold balancesPartOffset
    change u64At (fun p => nvMem.read8 p) (0x100000 + balancesOffset .minimal) = beaconStateMinBytes .minimal
    rw [hu, readLE_write64 _ _ _ (by change (0x100000 + balancesOffset .minimal) + 8 ≤ 2 ^ 64; decide), BitVec.toNat_ofNat]
    decide
  have hbc_val : balancesCount (fun p => nvMem.read8 p) a = 1 := by
    unfold balancesCount
    change u64At (fun p => nvMem.read8 p) (0x100000 + balancesOffset .minimal + 8) = 1
    rw [show nvMem = (nvBaseMem.write64 (addr (0x100000 + balancesOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).write64
      (addr (0x100000 + balancesOffset .minimal + 8)) 1#64 from rfl,
      readLE_write64 _ _ _ (by change (0x100000 + balancesOffset .minimal + 8) + 8 ≤ 2 ^ 64; decide), BitVec.toNat_ofNat]
  have hzero_at : ∀ off : Nat,
      ((0x100000 ≤ off ∧ off + 8 ≤ 0x101bf0) ∨
       (0x110000 ≤ off ∧ off + 8 ≤ 0x110008) ∨
       (0x120000 ≤ off ∧ off + 8 ≤ 0x120018) ∨
       (0x200000 ≤ off ∧ off + 8 ≤ 0x200008)) →
      Apart off 8 (0x100000 + balancesOffset .minimal) 8 →
      Apart off 8 (0x100000 + balancesOffset .minimal + 8) 8 →
      u64At (fun p => nvMem.read8 p) off = 0 := by
    intro off hoff hap1 hap2
    have hbase0 : ∀ j < 8, nvBaseMem.read8 (addr (off + j)) = 0#8 := by
      intro j hj
      have hlt : off + j < 2 ^ 64 := by rcases hoff with h | h | h | h <;> omega
      have hto : (addr (off + j)).toNat = off + j := by
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hcond : (0x100000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x101bf0) ∨
          (0x110000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x110008) ∨
          (0x120000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x120018) ∨
          (0x200000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x200008) := by
        rw [hto]; rcases hoff with h | h | h | h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      have hcell : nvBaseMem.cells (addr (off + j)) = some (some Perm.rw, 0#8) := by
        dsimp only [nvBaseMem]; simp only [hcond, ite_true]
      simp [Arm64.Memory.read8, hcell]
    have hread : ∀ j < 8, nvMem.read8 (addr (off + j)) = 0#8 := by
      intro j hj
      have hlt : off + j < 2 ^ 64 := by rcases hoff with h | h | h | h <;> omega
      have hto : (addr (off + j)).toNat = off + j := by
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hn1 : ¬Within (0x100000 + balancesOffset .minimal) 8 (addr (off + j)) := by
        intro h; simp only [Within, hto, balancesOffset] at h
        rcases hap1 with h1 | h1 <;> simp [balancesOffset] at h1 <;> omega
      have hn2 : ¬Within (0x100000 + balancesOffset .minimal + 8) 8 (addr (off + j)) := by
        intro h; simp only [Within, hto, balancesOffset] at h
        rcases hap2 with h1 | h1 <;> simp [balancesOffset] at h1 <;> omega
      dsimp only [nvMem]
      rw [read8_write64_outside _ _ (by unfold Fits balancesOffset; decide) _ _ hn2,
        read8_write64_outside _ _ (by unfold Fits balancesOffset; decide) _ _ hn1]
      exact hbase0 j hj
    simp only [u64At, readLE, byteAt]
    have b0 : nvMem.read8 (addr off) = 0#8 := by simpa only [Nat.add_zero] using hread 0 (by omega)
    have b1 := hread 1 (by omega); have b2 := hread 2 (by omega)
    have b3 := hread 3 (by omega); have b4 := hread 4 (by omega)
    have b5 := hread 5 (by omega); have b6 := hread 6 (by omega)
    have b7 := hread 7 (by omega)
    rw [show off + 1 + 1 = off + 2 from rfl,
      show off + 2 + 1 = off + 3 from rfl,
      show off + 3 + 1 = off + 4 from rfl,
      show off + 4 + 1 = off + 5 from rfl,
      show off + 5 + 1 = off + 6 from rfl,
      show off + 6 + 1 = off + 7 from rfl,
      b0, b1, b2, b3, b4, b5, b6, b7]
    decide
  have hvi_val : targetValidatorIndex (fun p => nvMem.read8 p) a = 0 :=
    hzero_at 0x110000 (Or.inr (Or.inl (by omega)))
      (by right; simp [balancesOffset]) (by right; simp [balancesOffset])
  have hwc_val : withdrawalsCount (fun p => nvMem.read8 p) a = 0 :=
    hzero_at (0x120000 + 16) (Or.inr (Or.inr (Or.inl (by omega))))
      (by right; simp [balancesOffset]) (by right; simp [balancesOffset])
  have hv : ⟨none, .minimal, some .capella, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .capella, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ⟨?_, ?_⟩, ⟨_, hv, rfl, himg⟩⟩
  · -- spec.entry
    refine ⟨by decide, by unfold Fits beaconStateMinBytes; decide,
      by rw [hbo_val]; decide, by rw [hbo_val]; decide,
      by unfold Fits; rw [hbo_val, hbc_val]; decide,
      by decide, by unfold Fits; decide,
      by rw [hvi_val, hbc_val]; decide,
      by decide, by unfold Fits withdrawalsBytes; unfold withdrawalsCount at hwc_val; rw [hwc_val]; decide,
      by decide, by unfold Fits; decide,
      by right; decide,
      by right; rw [hbo_val, hbc_val]; decide,
      by right; decide,
      by right; unfold withdrawalsBytes; unfold withdrawalsCount at hwc_val; rw [hwc_val]; decide⟩
  · exact ⟨_, hv, himg⟩
  · -- Admissible
    refine {
      loaded := hLoaded
      placed := by change (0x400000#64 : BitVec 64).toNat + 100 ≤ 2 ^ 64; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [argsList] at hi; omega
        rcases h4 with rfl | rfl | rfl | rfl <;>
          simp [e, s, regs, argReg, argsList, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read, a, addr]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        simp [Contract.stack, e, s, sp] at hp; omega
      dataApart := fun p hw hc => by
        change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hw
        change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400064 at hc
        omega
      stackPerm := fun p hp => by
        simp [Contract.stack, e, s, sp] at hp; omega
      readPerm := fun p hp => by
        have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101bf0) ∨
            (0x110000 ≤ p.toNat ∧ p.toNat < 0x110008) ∨
            (0x120000 ≤ p.toNat ∧ p.toNat < 0x120018) ∨
            (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
          rcases hp with h1 | h2 | h3 | h4
          · left; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x1be8 at h1; omega
          · left; unfold Within at h2; rw [hbo_val, hbc_val] at h2
            change 0x100000 + 0x1be8 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x1be8 + 8 at h2; omega
          · right; left; exact h3
          · right; right; left; unfold Within withdrawalsBytes at h4; unfold withdrawalsCount at hwc_val; rw [hwc_val] at h4
            change 0x120000 ≤ p.toNat ∧ p.toNat < 0x120000 + 24 at h4; omega
        have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
          simp only [nvBaseMem, hmem, ite_true]
        have hlf : nvMem.isLazyFree p = false :=
          isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (by simp [Arm64.Memory.isLazyFree, hcell]; rfl))
        have hpm : nvMem.perm p = some Perm.rw := by
          dsimp only [nvMem]; rw [perm_write64, perm_write64]; simp [Arm64.Memory.perm, hcell]; rfl
        simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s, hpm, hlf, Perm.rw]
      writePerm := fun p hp => by
        change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hp
        have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; simp [hp]
        have hlf : nvMem.isLazyFree p = false :=
          isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (by simp [Arm64.Memory.isLazyFree, hcell]; rfl))
        have hpm : nvMem.perm p = some Perm.rw := by
          dsimp only [nvMem]; rw [perm_write64, perm_write64]; simp [Arm64.Memory.perm, hcell]; rfl
        simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, e, s, hpm, hlf, Perm.rw]
    }

end Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals

namespace Lantern.ARM64.lantern_get_balance_after_withdrawals

abbrev machine := Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals.stepBound

theorem equal :
    Lantern.Reference.GetBalanceAfterWithdrawals.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals.equal

theorem publicTrace :
    Lantern.Reference.GetBalanceAfterWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetBalanceAfterWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_balance_after_withdrawals.nonVacuity

end Lantern.ARM64.lantern_get_balance_after_withdrawals
