import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternModels.ARM64.lantern_get_pending_balance_to_withdraw_for_builderImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_pending_balance_to_withdraw_for_builder` (`fork` object, `gloas` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder
open Lantern.Reference
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (match a.preset with | .mainnet => 17 | .minimal => 12) +
    10 * partCount m a + 9 * paymentsCount a.preset

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .gloas, _⟩ => words0
  | ⟨none, .minimal, some .gloas, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

private theorem words0_size : words0.size = 37 := rfl
private theorem words1_size : words1.size = 32 := rfl

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 37 | .minimal => 32 := by
  cases p <;> rfl

private theorem relocs_empty : relocations0 = [] ∧ relocations1 = [] := ⟨rfl, rfl⟩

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
  rcases hv with rfl | rfl <;> · subst hp; rfl

/-! ### Decoded Machine Instructions -/

@[reducible] private def iLdrBIdx    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iMovZeroAcc : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
@[reducible] private def iAddWdrBase : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0

-- Mainnet prologue instructions (`words0` 2..7)
@[reducible] private def imMovzOff   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xd710#16 0
@[reducible] private def imMovk29    : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrOff    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xd718#16 0
@[reducible] private def imLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal prologue instructions (`words1` 2..3)
@[reducible] private def inLdrOff    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x2d18#64)
@[reducible] private def inLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x2d20#64)

-- Loop 1 (`loop1Base p + 0..9`)
@[reducible] private def iL1Cbz      : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x28#64
@[reducible] private def iL1LdrIdx   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x20#64)
@[reducible] private def iCmpIdx     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 1#5) .LSL 0
@[reducible] private def iBneNext    : Arm64.Instr := .bCond .NE 0x10#64
@[reducible] private def iL1LdrAmt   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x18#64)
@[reducible] private def iAddsAcc    : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 6#5) .LSL 0
@[reducible] private def iL1BhsOv (p : Preset) : Arm64.Instr :=
  .bCond .CS (match p with | .mainnet => 0x50#64 | .minimal => 0x4c#64)
@[reducible] private def iL1AddPtr   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x028#12 false
@[reducible] private def iL1SubCnt   : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 0x001#12 false
@[reducible] private def iL1LoopB    : Arm64.Instr := .b 0xffffffffffffffdc#64

-- Mid transition (`midBase p`)
@[reducible] private def imMovzPay   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc910#16 0
@[reducible] private def inMovzPay   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x2998#16 0
@[reducible] private def iAddPayBase : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
@[reducible] private def iMovPayCnt (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 5#5) (match p with | .mainnet => 0x0040#16 | .minimal => 0x0010#16) 0

-- Loop 2 (`loop2Base p + 0..8`)
@[reducible] private def iL2LdrIdx   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x28#64)
@[reducible] private def iL2LdrAmt   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x20#64)
@[reducible] private def iL2BhsOv    : Arm64.Instr := .bCond .CS 0x1c#64
@[reducible] private def iL2AddPtr   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x038#12 false
@[reducible] private def iL2SubsCnt  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 5#5) (.gpr 5#5) 0x001#12 false
@[reducible] private def iL2BneLoop  : Arm64.Instr := .bCond .NE 0xffffffffffffffe0#64

-- Tail OK (`tailOkBase p + 0..2`) & Tail Ov (`tailOvBase p + 0..1`)
@[reducible] private def iStrOut     : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iRetMov0    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet        : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def iRetMov4    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0

private def loop1Base : Preset → Nat
  | .mainnet => 9
  | .minimal => 5

private def midBase : Preset → Nat
  | .mainnet => 19
  | .minimal => 15

private def loop2Base : Preset → Nat
  | .mainnet => 23
  | .minimal => 18

private def tailOkBase : Preset → Nat
  | .mainnet => 32
  | .minimal => 27

private def tailOvBase : Preset → Nat
  | .mainnet => 35
  | .minimal => 30

private def loop1Instr (p : Preset) : Nat → Arm64.Instr
  | 0 => iL1Cbz
  | 1 => iL1LdrIdx
  | 2 => iCmpIdx
  | 3 => iBneNext
  | 4 => iL1LdrAmt
  | 5 => iAddsAcc
  | 6 => iL1BhsOv p
  | 7 => iL1AddPtr
  | 8 => iL1SubCnt
  | _ => iL1LoopB

private def loop2Instr : Nat → Arm64.Instr
  | 0 => iL2LdrIdx
  | 1 => iCmpIdx
  | 2 => iBneNext
  | 3 => iL2LdrAmt
  | 4 => iAddsAcc
  | 5 => iL2BhsOv
  | 6 => iL2AddPtr
  | 7 => iL2SubsCnt
  | _ => iL2BneLoop

private def tailOkInstr : Nat → Arm64.Instr
  | 0 => iStrOut
  | 1 => iRetMov0
  | _ => iRet

private def tailOvInstr : Nat → Arm64.Instr
  | 0 => iRetMov4
  | _ => iRet

-- Prologue & Mid decodes
private theorem dec_m0 : Arm64.decode words0[0] = some iLdrBIdx    := by decide
private theorem dec_m1 : Arm64.decode words0[1] = some iMovZeroAcc := by decide
private theorem dec_m2 : Arm64.decode words0[2] = some imMovzOff   := by decide
private theorem dec_m3 : Arm64.decode words0[3] = some imMovk29    := by decide
private theorem dec_m4 : Arm64.decode words0[4] = some imLdrOff    := by decide
private theorem dec_m5 : Arm64.decode words0[5] = some imMovzCnt   := by decide
private theorem dec_m6 : Arm64.decode words0[6] = some imMovk29    := by decide
private theorem dec_m7 : Arm64.decode words0[7] = some imLdrCnt    := by decide
private theorem dec_m8 : Arm64.decode words0[8] = some iAddWdrBase := by decide

private theorem dec_n0 : Arm64.decode words1[0] = some iLdrBIdx    := by decide
private theorem dec_n1 : Arm64.decode words1[1] = some iMovZeroAcc := by decide
private theorem dec_n2 : Arm64.decode words1[2] = some inLdrOff    := by decide
private theorem dec_n3 : Arm64.decode words1[3] = some inLdrCnt    := by decide
private theorem dec_n4 : Arm64.decode words1[4] = some iAddWdrBase := by decide

private theorem dec_mid_m0 : Arm64.decode words0[19] = some imMovzPay         := by decide
private theorem dec_mid_m1 : Arm64.decode words0[20] = some imMovk29          := by decide
private theorem dec_mid_m2 : Arm64.decode words0[21] = some iAddPayBase       := by decide
private theorem dec_mid_m3 : Arm64.decode words0[22] = some (iMovPayCnt .mainnet) := by decide

private theorem dec_mid_n0 : Arm64.decode words1[15] = some inMovzPay         := by decide
private theorem dec_mid_n1 : Arm64.decode words1[16] = some iAddPayBase       := by decide
private theorem dec_mid_n2 : Arm64.decode words1[17] = some (iMovPayCnt .minimal) := by decide

private theorem dec_loop1 (p : Preset) (j : Nat) (hj : j < 10) :
    Arm64.decode ((presetWords p)[loop1Base p + j]'(by
      cases p <;> simp only [presetWords, loop1Base, words0_size, words1_size] <;> omega)) =
      some (loop1Instr p j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> decide +revert

private theorem dec_loop2 (p : Preset) (j : Nat) (hj : j < 9) :
    Arm64.decode ((presetWords p)[loop2Base p + j]'(by
      cases p <;> simp only [presetWords, loop2Base, words0_size, words1_size] <;> omega)) =
      some (loop2Instr j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> decide +revert

private theorem dec_tail_ok (p : Preset) (j : Nat) (hj : j < 3) :
    Arm64.decode ((presetWords p)[tailOkBase p + j]'(by
      cases p <;> simp only [presetWords, tailOkBase, words0_size, words1_size] <;> omega)) =
      some (tailOkInstr j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl <;> cases p <;> decide +revert

private theorem dec_tail_ov (p : Preset) (j : Nat) (hj : j < 2) :
    Arm64.decode ((presetWords p)[tailOvBase p + j]'(by
      cases p <;> simp only [presetWords, tailOvBase, words0_size, words1_size] <;> omega)) =
      some (tailOvInstr j) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl <;> cases p <;> decide +revert

private theorem fetch_at (e : Env) (p : Preset) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hload : e.prog.CodeLoaded mem) (k : Nat) (hk : k < (presetWords p).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((presetWords p)[k]'hk) := by
  rw [himg]
  exact fetch_word_at e.base (presetWords p) mem (himg ▸ hload) ⟨k, hk⟩

private theorem fetch_loop1 {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 10) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (loop1Base p + j))) =
      some (loop1Instr p j) := by
  have hsz : loop1Base p + j < (presetWords p).size := by
    cases p <;> simp only [presetWords, loop1Base, words0_size, words1_size] <;> omega
  rw [fetch_word_at base (presetWords p) m hload ⟨loop1Base p + j, hsz⟩]
  exact dec_loop1 p j hj

private theorem fetch_loop2 {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 9) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (loop2Base p + j))) =
      some (loop2Instr j) := by
  have hsz : loop2Base p + j < (presetWords p).size := by
    cases p <;> simp only [presetWords, loop2Base, words0_size, words1_size] <;> omega
  rw [fetch_word_at base (presetWords p) m hload ⟨loop2Base p + j, hsz⟩]
  exact dec_loop2 p j hj

private theorem fetch_tail_ok {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 3) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (tailOkBase p + j))) =
      some (tailOkInstr j) := by
  have hsz : tailOkBase p + j < (presetWords p).size := by
    cases p <;> simp only [presetWords, tailOkBase, words0_size, words1_size] <;> omega
  rw [fetch_word_at base (presetWords p) m hload ⟨tailOkBase p + j, hsz⟩]
  exact dec_tail_ok p j hj

private theorem fetch_tail_ov {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 2) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (tailOvBase p + j))) =
      some (tailOvInstr j) := by
  have hsz : tailOvBase p + j < (presetWords p).size := by
    cases p <;> simp only [presetWords, tailOvBase, words0_size, words1_size] <;> omega
  rw [fetch_word_at base (presetWords p) m hload ⟨tailOvBase p + j, hsz⟩]
  exact dec_tail_ov p j hj

/-! ### PC Arithmetic Helpers -/

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1

private theorem pc_l1_cbz_mid (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop1Base p + 0)) + 0x28#64 =
      base + BitVec.ofNat 64 (4 * midBase p) := by
  cases p <;> simp only [loop1Base, midBase] <;> bv_omega

private theorem pc_l1_bne_next (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop1Base p + 3)) + 0x10#64 =
      base + BitVec.ofNat 64 (4 * (loop1Base p + 7)) := by
  cases p <;> simp only [loop1Base] <;> bv_omega

private theorem pc_l1_bhs_ov (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop1Base p + 6)) +
      (match p with | .mainnet => 0x50#64 | .minimal => 0x4c#64) =
      base + BitVec.ofNat 64 (4 * (tailOvBase p + 0)) := by
  cases p <;> simp only [loop1Base, tailOvBase] <;> bv_omega

private theorem pc_l1_back (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop1Base p + 9)) + 0xffffffffffffffdc#64 =
      base + BitVec.ofNat 64 (4 * (loop1Base p + 0)) := by
  cases p <;> simp only [loop1Base] <;> bv_omega

private theorem pc_l2_bne_next (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop2Base p + 2)) + 0x10#64 =
      base + BitVec.ofNat 64 (4 * (loop2Base p + 6)) := by
  cases p <;> simp only [loop2Base] <;> bv_omega

private theorem pc_l2_bhs_ov (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop2Base p + 5)) + 0x1c#64 =
      base + BitVec.ofNat 64 (4 * (tailOvBase p + 0)) := by
  cases p <;> simp only [loop2Base, tailOvBase] <;> bv_omega

private theorem pc_l2_back (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop2Base p + 8)) + 0xffffffffffffffe0#64 =
      base + BitVec.ofNat 64 (4 * (loop2Base p + 0)) := by
  cases p <;> simp only [loop2Base] <;> bv_omega

private theorem pc_l2_done (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (loop2Base p + 8)) + 4#64 =
      base + BitVec.ofNat 64 (4 * (tailOkBase p + 0)) := by
  cases p <;> simp only [loop2Base, tailOkBase] <;> bv_omega

/-! ### Bitvector, Arithmetic & Permission Helpers -/

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem readReg64_gpr_ne {s : Arm64.State} {i j : BitVec 5} (hi : i ≠ 31#5) (hj : j ≠ 31#5)
    (hne : i ≠ j) (v : BitVec 64) :
    (s.writeReg64 (.gpr j) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi, hj, regFile_read_write_ne _ _ hne]

private theorem project_status (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).status = (f.readReg64 (argReg 0)).toNat := rfl

private theorem project_after (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).after = fun p => f.mem.read8 p := rfl

private theorem project_reads (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).reads = dataBytes e false evs := rfl

private theorem project_writes (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).writes = dataBytes e true evs := rfl

private theorem project_calls (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).calls = calls e evs := rfl

private theorem project_stack (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).stack = stackUse e evs := rfl

private theorem project_steps (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).steps = evs.length := rfl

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

private theorem state_off_fits (p : Preset) :
    builderPendingWithdrawalsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem state_cnt_fits (p : Preset) :
    builderPendingWithdrawalsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem payments_end_le (p : Preset) :
    builderPendingPaymentsOffset p + paymentMemBytes * paymentsCount p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem fits_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx off : Nat} (hidx : idx < partCount m a) (hoff : off + 8 ≤ withdrawalMemBytes) :
    Fits (withdrawalAddr m a idx + off) 8 := by
  unfold Fits at hpart ⊢
  have hmul : withdrawalMemBytes * idx + withdrawalMemBytes ≤ withdrawalMemBytes * partCount m a := by
    calc withdrawalMemBytes * idx + withdrawalMemBytes
        = withdrawalMemBytes * idx + withdrawalMemBytes * 1 := by rw [Nat.mul_one]
      _ = withdrawalMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ withdrawalMemBytes * partCount m a := Nat.mul_le_mul_left _ hidx
  unfold withdrawalAddr
  omega

private theorem within_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx : Nat} (hidx : idx < partCount m a) (off : Nat) (hoff : off + 8 ≤ withdrawalMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
      (addr (withdrawalAddr m a idx + off + j)) := by
  have hfit' := fits_withdrawal_field m a hpart hidx hoff
  unfold Fits at hfit' hpart
  have hmul : withdrawalMemBytes * idx + withdrawalMemBytes ≤ withdrawalMemBytes * partCount m a := by
    calc withdrawalMemBytes * idx + withdrawalMemBytes
        = withdrawalMemBytes * idx + withdrawalMemBytes * 1 := by rw [Nat.mul_one]
      _ = withdrawalMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ withdrawalMemBytes * partCount m a := Nat.mul_le_mul_left _ hidx
  have hlt : withdrawalAddr m a idx + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalAddr at hlt ⊢
  omega

private theorem fits_payment_field (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {idx off : Nat} (hidx : idx < paymentsCount a.preset) (hoff : off + 8 ≤ paymentMemBytes) :
    Fits (paymentAddr a idx + off) 8 := by
  unfold Fits at hfit ⊢
  have hend := payments_end_le a.preset
  have hmul : paymentMemBytes * idx + paymentMemBytes ≤ paymentMemBytes * paymentsCount a.preset := by
    calc paymentMemBytes * idx + paymentMemBytes
        = paymentMemBytes * idx + paymentMemBytes * 1 := by rw [Nat.mul_one]
      _ = paymentMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ paymentMemBytes * paymentsCount a.preset := Nat.mul_le_mul_left _ hidx
  unfold paymentAddr
  omega

private theorem within_payment_field (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {idx : Nat} (hidx : idx < paymentsCount a.preset) (off : Nat) (hoff : off + 8 ≤ paymentMemBytes)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (paymentAddr a idx + off + j)) := by
  have hfit' := fits_payment_field a hfit hidx hoff
  unfold Fits at hfit' hfit
  have hend := payments_end_le a.preset
  have hmul : paymentMemBytes * idx + paymentMemBytes ≤ paymentMemBytes * paymentsCount a.preset := by
    calc paymentMemBytes * idx + paymentMemBytes
        = paymentMemBytes * idx + paymentMemBytes * 1 := by rw [Nat.mul_one]
      _ = paymentMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ paymentMemBytes * paymentsCount a.preset := Nat.mul_le_mul_left _ hidx
  have hlt : paymentAddr a idx + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold paymentAddr at hlt ⊢
  omega

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

private theorem canRead8_of_within (m : Arm64.Memory) (base len : Nat)
    (h : ∀ p, Within base len p → m.canRead p 1 = true)
    (a : Nat) (hfit : Fits a 8) (hw : ∀ j < 8, Within base len (addr (a + j))) :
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

/-! ### DWalk, CodeLoaded & Step Lemmas -/

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest)

private theorem dwalk_step_nc_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (hs' : s' = prog.evalInst i s)
    (rest : DWalk prog mkEv 0 s' f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) :=
  dwalk_step_nc hrun hf hnc hnr (hs' ▸ rest)

private theorem gpr_preserved_ne {k : Nat} (hk1 : 19 ≤ k) (hk2 : k ≤ 29)
    (r : BitVec 5) (hr : r.toNat < 19) : BitVec.ofNat 5 k ≠ r := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  omega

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
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      ite_true, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, addWithCarry64_false_c _ _, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm.setWidth 64)).advancePC := by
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

private theorem step_subs_imm1 (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) 1#12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = 1#64) ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) 1#12 false) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - 1#64)).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~1#64) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend, Arm64.State.readReg, Arm64.State.writeReg,
      show (1#12 : BitVec 12).setWidth 64 = 1#64 from rfl, addWithCarry64_sub1_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, subs_z_iff _ _, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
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
  refine ⟨rfl, rfl, rfl, rfl, subs_z_iff _ _, fun _ => rfl⟩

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

private def loop1Accesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loop1Accesses m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loop1Accesses m a acc (idx + 1) rem

private def loop2Accesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess := ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      [rdIdx, ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩]
    else
      [rdIdx]
  | acc, idx, rem' + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩
      if acc + paymentAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loop2Accesses m a (acc + paymentAmount m a idx) (idx + 1) rem'
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loop2Accesses m a acc (idx + 1) rem'

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr a.builderIndex, 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsOffset a.preset), 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsCountOffset a.preset), 8⟩] ++
    loop1Accesses m a 0 0 (partCount m a) ++
    match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
    | none => []
    | some acc1 =>
      loop2Accesses m a acc1 0 (paymentsCount a.preset - 1) ++
        match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
        | some _ => [⟨true, addr a.out, 8⟩]
        | none => []

private def loop1Steps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        10 + loop1Steps m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        7
    else
      7 + loop1Steps m a acc (idx + 1) rem

private def loop2Steps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → Nat
  | acc, idx, 0 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then 9 else 6
    else 6
  | acc, idx, rem' + 1 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        9 + loop2Steps m a (acc + paymentAmount m a idx) (idx + 1) rem'
      else 6
    else
      6 + loop2Steps m a acc (idx + 1) rem'

private def proSteps : Preset → Nat
  | .mainnet => 9
  | .minimal => 5

private def midSteps : Preset → Nat
  | .mainnet => 4
  | .minimal => 3

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  proSteps a.preset +
    loop1Steps m a 0 0 (partCount m a) +
    match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
    | none => 2
    | some acc1 =>
      midSteps a.preset +
        loop2Steps m a acc1 0 (paymentsCount a.preset - 1) +
        match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
        | some _ => 3
        | none => 2

private theorem loop1Steps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      loop1Steps m a acc idx rem ≤
        match withdrawalsLoopOutcome m a acc idx rem with
        | some _ => 1 + 10 * rem
        | none => 10 * rem
  | 0, acc, _ => by simp [loop1Steps, withdrawalsLoopOutcome]
  | rem + 1, acc, idx => by
    simp only [loop1Steps, withdrawalsLoopOutcome]
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte]
        have ih := loop1Steps_le m a rem (acc + withdrawalAmount m a idx) (idx + 1)
        cases hres : withdrawalsLoopOutcome m a (acc + withdrawalAmount m a idx) (idx + 1) rem with
        | some _ =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + (1 + 10 * rem) = 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
        | none =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + 10 * rem = 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
      · simp only [hstep, ↓reduceIte]; rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [hmatch, ↓reduceIte]
      have ih := loop1Steps_le m a rem acc (idx + 1)
      cases hres : withdrawalsLoopOutcome m a acc (idx + 1) rem with
      | some _ =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h7 : 7 + (1 + 10 * rem) ≤ 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 7) h7
      | none =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h7 : 7 + 10 * rem ≤ 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 7) h7

private theorem loop2Steps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem' acc idx,
      loop2Steps m a acc idx rem' ≤ 9 * (rem' + 1)
  | 0, acc, idx => by
    dsimp only [loop2Steps]
    by_cases hm : paymentBuilderIndex m a idx = builderIndexVal m a <;>
      by_cases hs : acc + paymentAmount m a idx < 2 ^ 64 <;>
      simp [hm, hs]
  | rem' + 1, acc, idx => by
    simp only [loop2Steps]
    by_cases hm : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte]
      by_cases hs : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte]
        have ih := loop2Steps_le m a rem' (acc + paymentAmount m a idx) (idx + 1)
        omega
      · simp only [hs, ↓reduceIte]; omega
    · simp only [hm, ↓reduceIte]
      have ih := loop2Steps_le m a rem' acc (idx + 1)
      omega

private theorem paymentsLoopOutcome_succ (m : Lantern.Reference.Memory) (a : Args)
    (acc idx rem : Nat) :
    paymentsLoopOutcome m a acc idx (rem + 1) =
      if paymentBuilderIndex m a idx = builderIndexVal m a then
        if acc + paymentAmount m a idx < 2 ^ 64
        then paymentsLoopOutcome m a (acc + paymentAmount m a idx) (idx + 1) rem
        else none
      else paymentsLoopOutcome m a acc (idx + 1) rem := rfl

private theorem expectedSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have hl1 := loop1Steps_le m a (partCount m a) 0 0
  have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc
  cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | none =>
    rw [h1] at hl1; dsimp only at hl1 ⊢
    have hpro : proSteps a.preset + 2 ≤ match a.preset with | .mainnet => 17 | .minimal => 12 := by
      cases a.preset <;> decide
    calc proSteps a.preset + loop1Steps m a 0 0 (partCount m a) + 2
        ≤ proSteps a.preset + 10 * partCount m a + 2 :=
          Nat.add_le_add_right (Nat.add_le_add_left hl1 _) 2
      _ = (proSteps a.preset + 2) + 10 * partCount m a := by ac_rfl
      _ ≤ (match a.preset with | .mainnet => 17 | .minimal => 12) + 10 * partCount m a :=
          Nat.add_le_add_right hpro _
      _ ≤ (match a.preset with | .mainnet => 17 | .minimal => 12) + 10 * partCount m a +
            9 * paymentsCount a.preset := Nat.le_add_right _ _
  | some acc1 =>
    rw [h1] at hl1; dsimp only at hl1 ⊢
    have hl2 := loop2Steps_le m a (paymentsCount a.preset - 1) acc1 0
    rw [hpc_eq] at hl2
    have hpro : proSteps a.preset + 1 + midSteps a.preset + 3 ≤
        match a.preset with | .mainnet => 17 | .minimal => 12 := by
      cases a.preset <;> decide
    cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
    | some _ =>
      dsimp only
      calc proSteps a.preset + loop1Steps m a 0 0 (partCount m a) +
          (midSteps a.preset + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) + 3)
          ≤ proSteps a.preset + (1 + 10 * partCount m a) +
              (midSteps a.preset + 9 * paymentsCount a.preset + 3) :=
            Nat.add_le_add (Nat.add_le_add_left hl1 _)
              (Nat.add_le_add_right (Nat.add_le_add_left hl2 _) 3)
        _ = (proSteps a.preset + 1 + midSteps a.preset + 3) +
              10 * partCount m a + 9 * paymentsCount a.preset := by ac_rfl
        _ ≤ (match a.preset with | .mainnet => 17 | .minimal => 12) +
              10 * partCount m a + 9 * paymentsCount a.preset :=
            Nat.add_le_add_right (Nat.add_le_add_right hpro _) _
    | none =>
      dsimp only
      calc proSteps a.preset + loop1Steps m a 0 0 (partCount m a) +
          (midSteps a.preset + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) + 2)
          ≤ proSteps a.preset + (1 + 10 * partCount m a) +
              (midSteps a.preset + 9 * paymentsCount a.preset + 3) :=
            Nat.add_le_add (Nat.add_le_add_left hl1 _)
              (Nat.add_le_add (Nat.add_le_add_left hl2 _) (by decide : 2 ≤ 3))
        _ = (proSteps a.preset + 1 + midSteps a.preset + 3) +
              10 * partCount m a + 9 * paymentsCount a.preset := by ac_rfl
        _ ≤ (match a.preset with | .mainnet => 17 | .minimal => 12) +
              10 * partCount m a + 9 * paymentsCount a.preset :=
            Nat.add_le_add_right (Nat.add_le_add_right hpro _) _

private theorem loop1Accesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx accd, accd ∈ loop1Accesses m a acc idx rem → accd.write = false
  | 0, _, _, _, h => by simp [loop1Accesses] at h
  | rem + 1, acc, idx, accd, h => by
    simp only [loop1Accesses] at h
    by_cases hm : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | rfl | hr
        · rfl
        · rfl
        · exact loop1Accesses_writes_empty m a rem _ (idx + 1) accd hr
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
    · simp only [hm, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hr
      · rfl
      · exact loop1Accesses_writes_empty m a rem acc (idx + 1) accd hr

private theorem loop2Accesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem' acc idx accd, accd ∈ loop2Accesses m a acc idx rem' → accd.write = false
  | 0, acc, idx, accd, h => by
    dsimp only [loop2Accesses] at h
    by_cases hm : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
    · simp only [hm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; rfl
  | rem' + 1, acc, idx, accd, h => by
    simp only [loop2Accesses] at h
    by_cases hm : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | rfl | hr
        · rfl
        · rfl
        · exact loop2Accesses_writes_empty m a rem' _ (idx + 1) accd hr
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
    · simp only [hm, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hr
      · rfl
      · exact loop2Accesses_writes_empty m a rem' acc (idx + 1) accd hr

private theorem loop1Accesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx accd,
      idx + rem = partCount m a →
      Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) →
      accd ∈ loop1Accesses m a acc idx rem →
      ∀ p ∈ accd.addresses,
        Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p
  | 0, _, _, _, _, _, h, _, _ => by simp [loop1Accesses] at h
  | rem + 1, acc, idx, accd, hsum, hfit, h, p, hp => by
    have hidx : idx < partCount m a := by omega
    simp only [loop1Accesses] at h
    by_cases hm : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | rfl | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_withdrawal_field m a hfit hidx (by decide : withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_withdrawal_field m a hfit hidx _ (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_withdrawal_field m a hfit hidx (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_withdrawal_field m a hfit hidx _ (by decide) j hj
        · exact loop1Accesses_reads_subset m a rem _ (idx + 1) accd (by omega) hfit hrest p hp
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_withdrawal_field m a hfit hidx (by decide : withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_withdrawal_field m a hfit hidx _ (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_withdrawal_field m a hfit hidx (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_withdrawal_field m a hfit hidx _ (by decide) j hj
    · simp only [hm, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_withdrawal_field m a hfit hidx (by decide : withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes)
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact within_withdrawal_field m a hfit hidx _ (by decide) j hj
      · exact loop1Accesses_reads_subset m a rem acc (idx + 1) accd (by omega) hfit hrest p hp

private theorem loop2Accesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem' acc idx accd,
      idx + (rem' + 1) = paymentsCount a.preset →
      Fits a.state (beaconStateMinBytes a.preset) →
      accd ∈ loop2Accesses m a acc idx rem' →
      ∀ p ∈ accd.addresses,
        Within a.state (beaconStateMinBytes a.preset) p
  | 0, acc, idx, accd, hsum, hfit, h, p, hp => by
    have hidx : idx < paymentsCount a.preset := by omega
    dsimp only [loop2Accesses] at h
    by_cases hm : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_payment_field a hfit hidx (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact within_payment_field a hfit hidx _ (by decide) j hj
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_payment_field a hfit hidx (by decide : paymentAmountOffset + 8 ≤ paymentMemBytes)
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact within_payment_field a hfit hidx _ (by decide) j hj
    · simp only [hm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hfit' := fits_payment_field a hfit hidx (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
      rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
      exact within_payment_field a hfit hidx _ (by decide) j hj
  | rem' + 1, acc, idx, accd, hsum, hfit, h, p, hp => by
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses] at h
    by_cases hm : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | rfl | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_payment_field a hfit hidx (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_payment_field a hfit hidx _ (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_payment_field a hfit hidx (by decide : paymentAmountOffset + 8 ≤ paymentMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_payment_field a hfit hidx _ (by decide) j hj
        · exact loop2Accesses_reads_subset m a rem' _ (idx + 1) accd (by omega) hfit hrest p hp
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_payment_field a hfit hidx (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_payment_field a hfit hidx _ (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' := fits_payment_field a hfit hidx (by decide : paymentAmountOffset + 8 ≤ paymentMemBytes)
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact within_payment_field a hfit hidx _ (by decide) j hj
    · simp only [hm, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_payment_field a hfit hidx (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact within_payment_field a hfit hidx _ (by decide) j hj
      · exact loop2Accesses_reads_subset m a rem' acc (idx + 1) accd (by omega) hfit hrest p hp

/-! ### Tail & Loop Execution -/

private theorem tail_ok_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (resVal : Nat)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailOkBase a.preset + 0)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 resVal)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← himg]; exact hlod
  -- 0: str x3, [x2]
  have hf0 : e.prog.fetchMem s.mem s.pc = some iStrOut := by
    rw [himg, hmem, hpc]; simpa [tailOkInstr] using fetch_tail_ok hloadp (j := 0) (by decide)
  have hst0 := step_str_off e.prog s 3#5 2#5 0#64 (addr a.out) (BitVec.ofNat 64 resVal)
    (by rw [hx2, BitVec.add_zero]) hx3 (by rw [hmem]; exact hcanW_out)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iStrOut s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailOkBase a.preset + 1)) := by
    rw [hs1, hst0.1, hpc]; exact pc_step e.base (tailOkBase a.preset)
  have hs1_mem : s1.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) := by
    rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
  have hs1_load : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s1.mem := by
    rw [hs1_mem]
    refine codeLoaded_write64_outside hloadp rfl (ofWords_code_length e.base (presetWords a.preset).toList)
      a.out (BitVec.ofNat 64 resVal) hfit_out (fun q hq him => ?_)
    apply hdataApart q hq
    unfold image; rw [htb]
    dsimp only [Arm64.Program.ofWords] at him
    simpa only [ofWords_code_length, Array.length_toList] using him
  -- 1: mov x0, #0
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iRetMov0 := by
    rw [himg, hs1_pc]; simpa [tailOkInstr] using fetch_tail_ok hs1_load (j := 1) (by decide)
  have hst1 := step_movz e.prog s1 0#5 (by decide) 0#16
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRetMov0 s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (tailOkBase a.preset + 2)) := by
    rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base (tailOkBase a.preset + 1)
  have hs2_mem : s2.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) := by
    rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hs2_load : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s2.mem := by
    rw [hs2_mem, ← hs1_mem]; exact hs1_load
  -- 2: ret
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iRet := by
    rw [himg, hs2_pc]; simpa [tailOkInstr] using fetch_tail_ok hs2_load (j := 2) (by decide)
  have hst2 := step_ret e.prog s2
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet s2 := ⟨_, rfl⟩
  have hwalk2 : DWalk e.prog e.mkEvent 0 s2 f [e.mkEvent iRet s2] := by
    rw [hf]
    exact DWalk.last hs2_run hf2 rfl (by rw [hst2.2.2.1]; exact hs2_run)
  have hwalk1 : DWalk e.prog e.mkEvent 0 s1 f [e.mkEvent iRetMov0 s1, e.mkEvent iRet s2] :=
    dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hwalk2
  have hwalk0 : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent iStrOut s, e.mkEvent iRetMov0 s1, e.mkEvent iRet s2] :=
    dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hwalk1
  have hev0 : e.mkEvent iStrOut s = ⟨s.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]
    rw [hsp, evalAddrMode, hx2, BitVec.add_zero]
  have hev1 : e.mkEvent iRetMov0 s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  have hev2 : e.mkEvent iRet s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  refine ⟨f, [e.mkEvent iStrOut s, e.mkEvent iRetMov0 s1, e.mkEvent iRet s2], hwalk0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [argReg] at hx30 ⊢; rw [hf, hst2.1, hs2]; dsimp only [iRetMov0]; rw [hst1.2.2.2.2.2.2 _ (by decide), hs1, hst0.2.2.2.2 _]; exact hx30
  · rw [hf, hst2.2.2.2.1]; exact hs2_sp
  · rw [hf, hst2.2.1, hs2_mem]
  · change f.readReg64 (.gpr 0#5) = 0#64
    rw [hf, hst2.2.2.2.2 _]
    have h0 : s2.readReg64 (.gpr 0#5) = (0#16 : BitVec 16).setWidth 64 := by rw [hs2, hst1.2.2.2.2.2.1]
    exact h0.trans rfl
  · intro k hk1 hk2
    have hkne0 : k ≠ 0 := by omega
    have hbv_k : BitVec.ofNat 5 k ≠ 0#5 := fun hc => by
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact hkne0 ht
    dsimp only [argReg] at hsaved ⊢
    rw [hf, hst2.2.2.2.2 _, hs2]; dsimp only [iRetMov0]; rw [hst1.2.2.2.2.2.2 _ hbv_k, hs1, hst0.2.2.2.2 _]
    exact hsaved k hk1 hk2
  · dsimp only [argReg] at hx18 ⊢
    rw [hf, hst2.2.2.2.2 _, hs2]; dsimp only [iRetMov0]; rw [hst1.2.2.2.2.2.2 _ (by decide), hs1, hst0.2.2.2.2 _]
    exact hx18
  · rw [hev0, hev1, hev2]; rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hev0]; exact ⟨rfl, rfl⟩
    · rw [hev1]; exact ⟨rfl, rfl⟩
    · rw [hev2]; exact ⟨rfl, rfl⟩

private theorem tail_ov_eval (e : Env) (_m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailOvBase a.preset + 0)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      f.mem = e.state.mem ∧
      f.readReg64 (argReg 0) = 4#64 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← himg]; exact hlod
  -- 0: mov x0, #4
  have hf0 : e.prog.fetchMem s.mem s.pc = some iRetMov4 := by
    rw [himg, hmem, hpc]; simpa [tailOvInstr] using fetch_tail_ov hloadp (j := 0) (by decide)
  have hst0 := step_movz e.prog s 0#5 (by decide) 4#16
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iRetMov4 s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailOvBase a.preset + 1)) := by
    rw [hs1, hst0.1, hpc]; exact pc_step e.base (tailOvBase a.preset)
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
  -- 1: ret
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iRet := by
    rw [himg, hs1_mem, hs1_pc]; simpa [tailOvInstr] using fetch_tail_ov hloadp (j := 1) (by decide)
  have hst1 := step_ret e.prog s1
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet s1 := ⟨_, rfl⟩
  have hwalk1 : DWalk e.prog e.mkEvent 0 s1 f [e.mkEvent iRet s1] := by
    rw [hf]
    exact DWalk.last hs1_run hf1 rfl (by rw [hst1.2.2.1]; exact hs1_run)
  have hwalk0 : DWalk e.prog e.mkEvent 0 s f [e.mkEvent iRetMov4 s, e.mkEvent iRet s1] :=
    dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hwalk1
  have hev0 : e.mkEvent iRetMov4 s = ⟨s.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
  have hev1 : e.mkEvent iRet s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  refine ⟨f, [e.mkEvent iRetMov4 s, e.mkEvent iRet s1], hwalk0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hf, hst1.1, hs1]; dsimp only [iRetMov4]; rw [hst0.2.2.2.2.2.2 _ (by decide)]; exact hx30
  · rw [hf, hst1.2.2.2.1]; exact hs1_sp
  · rw [hf, hst1.2.1, hs1_mem]
  · change f.readReg64 (.gpr 0#5) = 4#64
    rw [hf, hst1.2.2.2.2 _]
    have h4 : s1.readReg64 (.gpr 0#5) = (4#16 : BitVec 16).setWidth 64 := by
      rw [hs1]; dsimp only [iRetMov4]; exact hst0.2.2.2.2.2.1
    exact h4.trans rfl
  · intro k hk1 hk2
    have hkne0 : k ≠ 0 := by omega
    have hbv_k : BitVec.ofNat 5 k ≠ 0#5 := fun hc => by
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact hkne0 ht
    dsimp only [argReg] at hsaved ⊢
    rw [hf, hst1.2.2.2.2 _, hs1]; dsimp only [iRetMov4]; rw [hst0.2.2.2.2.2.2 _ hbv_k]
    exact hsaved k hk1 hk2
  · dsimp only [argReg] at hx18 ⊢
    rw [hf, hst1.2.2.2.2 _, hs1]; dsimp only [iRetMov4]; rw [hst0.2.2.2.2.2.2 _ (by decide)]
    exact hx18
  · rw [hev0, hev1]; rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hev0]; exact ⟨rfl, rfl⟩
    · rw [hev1]; exact ⟨rfl, rfl⟩

private theorem eval_loop2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hstate : Fits a.state (beaconStateMinBytes a.preset))
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hm_all : ∀ p, e.state.mem.read8 p = m p)
    (hcanR_st : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hlod : e.prog.CodeLoaded e.state.mem) :
    ∀ (rem' idx acc : Nat),
      idx + (rem' + 1) = paymentsCount a.preset →
      acc < 2 ^ 64 →
      ∀ (s : Arm64.State),
        s.status = .Running →
        s.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 0)) →
        s.mem = e.state.mem →
        s.sp = e.state.sp →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) →
        s.readReg64 (.gpr 2#5) = addr a.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (paymentAddr a idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) →
        (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
        s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
        s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) →
        ∃ f evs,
          DWalk e.prog e.mkEvent 0 s f evs ∧
          f.pc = e.state.readReg64 (.gpr 30#5) ∧
          f.sp = e.state.sp ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            loop2Accesses m a acc idx rem' ++
              (match paymentsLoopOutcome m a acc idx (rem' + 1) with
               | some _ => [⟨true, addr a.out, 8⟩]
               | none => []) ∧
          evs.length =
            loop2Steps m a acc idx rem' +
              (match paymentsLoopOutcome m a acc idx (rem' + 1) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
          match paymentsLoopOutcome m a acc idx (rem' + 1) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = e.state.mem := by
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← himg]; exact hlod
  intro rem'
  induction rem' with
  | zero =>
    intro idx acc hsum hacc_lt s hrun hpc hmem hsp hx1 hx2 hx3 hx4 hx5 hsaved hx18 hx30
    have hidx : idx < paymentsCount a.preset := by omega
    -- 0: ldr x6, [x4, #0x28]
    have hfit_vi : Fits (paymentAddr a idx + paymentBuilderIndexOffset) 8 :=
      fits_payment_field a hstate hidx (by decide)
    have hea_vi : s.readReg64 (.gpr 4#5) + 0x28#64 = addr (paymentAddr a idx + paymentBuilderIndexOffset) := by
      rw [hx4]; unfold paymentBuilderIndexOffset; rw [← BitVec.ofNat_add]
    have hcanR_vi : s.mem.canRead (addr (paymentAddr a idx + paymentBuilderIndexOffset)) 8 = true := by
      rw [hmem]
      exact canRead8_of_within e.state.mem _ _ hcanR_st _ hfit_vi fun j hj =>
        within_payment_field a hstate hidx _ (by decide) j hj
    have hread_vi : s.mem.read64 (addr (paymentAddr a idx + paymentBuilderIndexOffset)) =
        BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hmem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
      unfold paymentBuilderIndex; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
    have hf0 : e.prog.fetchMem s.mem s.pc = some iL2LdrIdx := by
      rw [himg, hmem, hpc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 0) (by decide)
    have hst0 := step_ldr_off e.prog s 6#5 4#5 (by decide) 0x28#64 _ hea_vi hcanR_vi
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iL2LdrIdx s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 1)) := by
      rw [hs1, hst0.1, hpc]; exact pc_step e.base (loop2Base a.preset)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
    have hs1_x6 : s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hs1, hst0.2.2.2.2.2.1, hread_vi]
    have hs1_other : ∀ k, k ≠ 6#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    -- 1: subs xzr, x6, x1
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iCmpIdx := by
      rw [himg, hs1_mem, hs1_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 1) (by decide)
    have hst1 := step_cmp_subs e.prog s1 6#5 1#5
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iCmpIdx s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 2)) := by
      rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base (loop2Base a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_regs : ∀ k, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by rw [hs2, hst1.2.2.2.2.2]
    have hs2_z : s2.pstate.z = decide (paymentBuilderIndex m a idx = builderIndexVal m a) := by
      rw [hs2, hst1.2.2.2.2.1, hs1_x6, hs1_other 1#5 (by decide), hx1]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      have hev_lt : paymentBuilderIndex m a idx < 2 ^ 64 := u64At_lt m _
      have hvi_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hev_lt, Nat.mod_eq_of_lt hvi_lt] at ht
        exact ht
      · intro h; rw [h]
    -- 2: b.ne +0x10
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iBneNext := by
      rw [himg, hs2_mem, hs2_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 2) (by decide)
    have hst2 := step_bcond_ne e.prog s2 0x10#64
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iBneNext s2 := ⟨_, rfl⟩
    have hev0 : e.mkEvent iL2LdrIdx s =
        ⟨s.pc, e.state.sp, [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp, evalAddrMode, hea_vi]
    have hev1 : e.mkEvent iCmpIdx s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    have hev2 : e.mkEvent iBneNext s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · have hz_t : s2.pstate.z = true := by rw [hs2_z]; simp [hmatch]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 3)) := by
        rw [hs3, hst2.1, hz_t]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, hs2_pc]
        exact pc_step e.base (loop2Base a.preset + 2)
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by
        rw [hs3, hst2.2.2.2.2.2, hs2_regs]
      -- 3: ldr x6, [x4, #0x20]
      have hfit_amt : Fits (paymentAddr a idx + paymentAmountOffset) 8 :=
        fits_payment_field a hstate hidx (by decide)
      have hea_amt : s3.readReg64 (.gpr 4#5) + 0x20#64 = addr (paymentAddr a idx + paymentAmountOffset) := by
        rw [hs3_regs, hs1_other 4#5 (by decide), hx4]; unfold paymentAmountOffset; rw [← BitVec.ofNat_add]
      have hcanR_amt : s3.mem.canRead (addr (paymentAddr a idx + paymentAmountOffset)) 8 = true := by
        rw [hs3_mem]
        exact canRead8_of_within e.state.mem _ _ hcanR_st _ hfit_amt fun j hj =>
          within_payment_field a hstate hidx _ (by decide) j hj
      have hread_amt : s3.mem.read64 (addr (paymentAddr a idx + paymentAmountOffset)) =
          BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs3_mem]
        apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
        unfold paymentAmount; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some iL2LdrAmt := by
        rw [himg, hs3_mem, hs3_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 3) (by decide)
      have hst3 := step_ldr_off e.prog s3 6#5 4#5 (by decide) 0x20#64 _ hea_amt hcanR_amt
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iL2LdrAmt s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 4)) := by
        rw [hs4, hst3.1, hs3_pc]; exact pc_step e.base (loop2Base a.preset + 3)
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_x6 : s4.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs4, hst3.2.2.2.2.2.1, hread_amt]
      have hs4_other : ∀ k, k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs4, hst3.2.2.2.2.2.2 _ hk, hs3_regs, hs1_other _ hk]
      -- 4: adds x3, x3, x6
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddsAcc := by
        rw [himg, hs4_mem, hs4_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 4) (by decide)
      have hst4 := step_adds_shift e.prog s4 3#5 3#5 6#5 (by decide)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddsAcc s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 5)) := by
        rw [hs5, hst4.1, hs4_pc]; exact pc_step e.base (loop2Base a.preset + 4)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hamt_lt : paymentAmount m a idx < 2 ^ 64 := u64At_lt m _
      have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ acc + paymentAmount m a idx) := by
        rw [hs5, hst4.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
        rw [hs5, hst4.2.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, ← BitVec.ofNat_add]
      have hs5_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk3 hk6 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk3, hs4_other _ hk6]
      -- 5: b.hs tailOv
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iL2BhsOv := by
        rw [himg, hs5_mem, hs5_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 5) (by decide)
      have hst5 := step_bcond_cs e.prog s5 0x1c#64
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iL2BhsOv s5 := ⟨_, rfl⟩
      have hev3 : e.mkEvent iL2LdrAmt s3 =
          ⟨s3.pc, e.state.sp, [⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp, evalAddrMode, hea_amt]
      have hev4 : e.mkEvent iAddsAcc s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent iL2BhsOv s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · have hc_f : s5.pstate.c = false := by rw [hs5_c]; simp [hstep]
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 6)) := by
          rw [hs6, hst5.1, hc_f]; simp only [Bool.false_eq_true, ite_false, hs5_pc]
          exact pc_step e.base (loop2Base a.preset + 5)
        have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
        have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
        have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
        have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
          rw [hs6, hst5.2.2.2.2.2, hs5_x3]
        have hs6_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk3 hk6 => by rw [hs6, hst5.2.2.2.2.2, hs5_other _ hk3 hk6]
        -- 6: add x4, x4, #0x38
        have hf6 : e.prog.fetchMem s6.mem s6.pc = some iL2AddPtr := by
          rw [himg, hs6_mem, hs6_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 6) (by decide)
        have hst6 := step_add_imm e.prog s6 4#5 4#5 (by decide) 0x038#12
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iL2AddPtr s6 := ⟨_, rfl⟩
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 7)) := by
          rw [hs7, hst6.1, hs6_pc]; exact pc_step e.base (loop2Base a.preset + 6)
        have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst6.2.1, hs6_mem]
        have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
        have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
        have hs7_other : ∀ k, k ≠ 4#5 → k ≠ 3#5 → k ≠ 6#5 →
            s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk4 hk3 hk6 => by
          rw [hs7, hst6.2.2.2.2.2.2 _ hk4, hs6_other _ hk3 hk6]
        -- 7: subs x5, x5, #1
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iL2SubsCnt := by
          rw [himg, hs7_mem, hs7_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 7) (by decide)
        have hst7 := step_subs_imm1 e.prog s7 5#5 5#5 (by decide)
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iL2SubsCnt s7 := ⟨_, rfl⟩
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 8)) := by
          rw [hs8, hst7.1, hs7_pc]; exact pc_step e.base (loop2Base a.preset + 7)
        have hs8_mem : s8.mem = e.state.mem := by rw [hs8, hst7.2.1, hs7_mem]
        have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
        have hs8_sp : s8.sp = e.state.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
        have hs8_z : s8.pstate.z = true := by
          rw [hs8, hst7.2.2.2.2.1, hs7_other 5#5 (by decide) (by decide) (by decide), hx5]; decide
        have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 3#5 → k ≠ 6#5 →
            s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk5 hk4 hk3 hk6 => by
          rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk4 hk3 hk6]
        -- 8: b.ne loop2 (not taken -> tailOk)
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some iL2BneLoop := by
          rw [himg, hs8_mem, hs8_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 8) (by decide)
        have hst8 := step_bcond_ne e.prog s8 0xffffffffffffffe0#64
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iL2BneLoop s8 := ⟨_, rfl⟩
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (tailOkBase a.preset + 0)) := by
          rw [hs9, hst8.1, hs8_z]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, hs8_pc]
          exact pc_l2_done e.base a.preset
        have hs9_mem : s9.mem = e.state.mem := by rw [hs9, hst8.2.1, hs8_mem]
        have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
        have hs9_sp : s9.sp = e.state.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
        have hs9_regs : ∀ k, s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := fun k => by rw [hs9, hst8.2.2.2.2.2]
        have hev6 : e.mkEvent iL2AddPtr s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
        have hev7 : e.mkEvent iL2SubsCnt s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
        have hev8 : e.mkEvent iL2BneLoop s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        obtain ⟨f, tailEvs, hwT, hf_pc, hf_sp, hf_mem, hf_x0, hf_sav, hf_18, hT_acc, hT_len, hT_evs⟩ :=
          tail_ok_eval e m a himg htb hmk hfit_out hdataApart hlod (acc + paymentAmount m a idx)
            s9 hs9_run hs9_pc hs9_mem hs9_sp
            (by rw [hs9_regs, hs8_other 2#5 (by decide) (by decide) (by decide) (by decide), hx2])
            (by rw [hs9_regs, hs8, hst7.2.2.2.2.2.2 _ (by decide), hs7, hst6.2.2.2.2.2.2 _ (by decide), hs6_x3])
            hcanW_out
            (fun k hk1 hk2 => by
              dsimp only [argReg] at hsaved ⊢
              rw [hs9_regs, hs8_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))]
              exact hsaved k hk1 hk2)
            (by dsimp only [argReg] at hx18 ⊢; rw [hs9_regs, hs8_other _ (by decide) (by decide) (by decide) (by decide)]; exact hx18)
            (by dsimp only [argReg] at hx30 ⊢; rw [hs9_regs, hs8_other _ (by decide) (by decide) (by decide) (by decide)]; exact hx30)
        have hw8 := dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hwT
        have hw7 := dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 hw8
        have hw6 := dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 hw7
        have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw6
        have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
        have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
        have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
        have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
        have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
        rw [paymentsLoopOutcome_succ, ite_eq_left hmatch, ite_eq_left hstep]
        dsimp only [paymentsLoopOutcome]
        refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, hstep, hf_x0, hf_mem⟩
        · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hT_acc]
          simp [loop2Accesses, hmatch]
        · simp only [List.length_cons, hT_len, loop2Steps, hmatch, hstep, ↓reduceIte]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · rw [hev0]; exact ⟨rfl, rfl⟩
          · rw [hev1]; exact ⟨rfl, rfl⟩
          · rw [hev2]; exact ⟨rfl, rfl⟩
          · rw [hev3]; exact ⟨rfl, rfl⟩
          · rw [hev4]; exact ⟨rfl, rfl⟩
          · rw [hev5]; exact ⟨rfl, rfl⟩
          · rw [hev6]; exact ⟨rfl, rfl⟩
          · rw [hev7]; exact ⟨rfl, rfl⟩
          · rw [hev8]; exact ⟨rfl, rfl⟩
          · exact hT_evs ev hrest
      · -- Overflow in last iteration of loop 2
        have hc_t : s5.pstate.c = true := by rw [hs5_c, decide_eq_true (by omega)]
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (tailOvBase a.preset + 0)) := by
          rw [hs6, hst5.1, ite_eq_left hc_t, hs5_pc]; exact pc_l2_bhs_ov e.base a.preset
        have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
        have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
        have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
        have hs6_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk3 hk6 => by rw [hs6, hst5.2.2.2.2.2, hs5_other _ hk3 hk6]
        obtain ⟨f, tailEvs, hwT, hf_pc, hf_sp, hf_mem, hf_x0, hf_sav, hf_18, hT_acc, hT_len, hT_evs⟩ :=
          tail_ov_eval e m a himg hmk hlod s6 hs6_run hs6_pc hs6_mem hs6_sp
            (fun k hk1 hk2 => by
              dsimp only [argReg] at hsaved ⊢
              rw [hs6_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))]
              exact hsaved k hk1 hk2)
            (by dsimp only [argReg] at hx18 ⊢; rw [hs6_other _ (by decide) (by decide)]; exact hx18)
            (by dsimp only [argReg] at hx30 ⊢; rw [hs6_other _ (by decide) (by decide)]; exact hx30)
        have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hwT
        have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
        have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
        have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
        have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
        have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
        rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, hstep, ite_true, ite_false]
        refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, hf_x0, hf_mem⟩
        · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hT_acc]; simp [loop2Accesses, hmatch]
        · simp only [List.length_cons, hT_len, loop2Steps, hmatch, hstep, ite_true, ite_false]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · rw [hev0]; exact ⟨rfl, rfl⟩
          · rw [hev1]; exact ⟨rfl, rfl⟩
          · rw [hev2]; exact ⟨rfl, rfl⟩
          · rw [hev3]; exact ⟨rfl, rfl⟩
          · rw [hev4]; exact ⟨rfl, rfl⟩
          · rw [hev5]; exact ⟨rfl, rfl⟩
          · exact hT_evs ev hrest
    · -- No match in last iteration of loop 2
      have hz_f : s2.pstate.z = false := by rw [hs2_z]; simp [hmatch]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 6)) := by
        rw [hs3, hst2.1, hz_f]; simp only [Bool.not_false, ite_true, hs2_pc]
        exact pc_l2_bne_next e.base a.preset
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_other : ∀ k, k ≠ 6#5 → s3.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs3, hst2.2.2.2.2.2, hs2_regs, hs1_other _ hk]
      -- 6: add x4, x4, #0x38
      have hf6 : e.prog.fetchMem s3.mem s3.pc = some iL2AddPtr := by
        rw [himg, hs3_mem, hs3_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 6) (by decide)
      have hst6 := step_add_imm e.prog s3 4#5 4#5 (by decide) 0x038#12
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iL2AddPtr s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 7)) := by
        rw [hs4, hst6.1, hs3_pc]; exact pc_step e.base (loop2Base a.preset + 6)
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst6.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst6.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst6.2.2.2.1]; exact hs3_sp
      have hs4_other : ∀ k, k ≠ 4#5 → k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk4 hk6 => by rw [hs4, hst6.2.2.2.2.2.2 _ hk4, hs3_other _ hk6]
      -- 7: subs x5, x5, #1
      have hf7 : e.prog.fetchMem s4.mem s4.pc = some iL2SubsCnt := by
        rw [himg, hs4_mem, hs4_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 7) (by decide)
      have hst7 := step_subs_imm1 e.prog s4 5#5 5#5 (by decide)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iL2SubsCnt s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 8)) := by
        rw [hs5, hst7.1, hs4_pc]; exact pc_step e.base (loop2Base a.preset + 7)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst7.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst7.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst7.2.2.2.1]; exact hs4_sp
      have hs5_z : s5.pstate.z = true := by
        rw [hs5, hst7.2.2.2.2.1, hs4_other 5#5 (by decide) (by decide), hx5]; decide
      have hs5_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk5 hk4 hk6 => by rw [hs5, hst7.2.2.2.2.2.2 _ hk5, hs4_other _ hk4 hk6]
      -- 8: b.ne loop2 (not taken -> tailOk)
      have hf8 : e.prog.fetchMem s5.mem s5.pc = some iL2BneLoop := by
        rw [himg, hs5_mem, hs5_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 8) (by decide)
      have hst8 := step_bcond_ne e.prog s5 0xffffffffffffffe0#64
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iL2BneLoop s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (tailOkBase a.preset + 0)) := by
        rw [hs6, hst8.1, hs5_z]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, hs5_pc]
        exact pc_l2_done e.base a.preset
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst8.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst8.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst8.2.2.2.1]; exact hs5_sp
      have hs6_regs : ∀ k, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k => by rw [hs6, hst8.2.2.2.2.2]
      have hev6 : e.mkEvent iL2AddPtr s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev7 : e.mkEvent iL2SubsCnt s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev8 : e.mkEvent iL2BneLoop s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      obtain ⟨f, tailEvs, hwT, hf_pc, hf_sp, hf_mem, hf_x0, hf_sav, hf_18, hT_acc, hT_len, hT_evs⟩ :=
        tail_ok_eval e m a himg htb hmk hfit_out hdataApart hlod acc s6 hs6_run hs6_pc hs6_mem hs6_sp
          (by rw [hs6_regs, hs5_other 2#5 (by decide) (by decide) (by decide), hx2])
          (by rw [hs6_regs, hs5_other 3#5 (by decide) (by decide) (by decide), hx3])
          hcanW_out
          (fun k hk1 hk2 => by
            dsimp only [argReg] at hsaved ⊢
            rw [hs6_regs, hs5_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))]
            exact hsaved k hk1 hk2)
          (by dsimp only [argReg] at hx18 ⊢; rw [hs6_regs, hs5_other _ (by decide) (by decide) (by decide)]; exact hx18)
          (by dsimp only [argReg] at hx30 ⊢; rw [hs6_regs, hs5_other _ (by decide) (by decide) (by decide)]; exact hx30)
      have hw5 := dwalk_step_nc_eq hs5_run hf8 rfl rfl hs6 hwT
      have hw4 := dwalk_step_nc_eq hs4_run hf7 rfl rfl hs5 hw5
      have hw3 := dwalk_step_nc_eq hs3_run hf6 rfl rfl hs4 hw4
      have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
      have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
      have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
      rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, ite_false]
      refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, hacc_lt, hf_x0, hf_mem⟩
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev6, hev7, hev8, hT_acc]; simp [loop2Accesses, hmatch]
      · simp only [List.length_cons, hT_len, loop2Steps, hmatch, ite_false]
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · rw [hev0]; exact ⟨rfl, rfl⟩
        · rw [hev1]; exact ⟨rfl, rfl⟩
        · rw [hev2]; exact ⟨rfl, rfl⟩
        · rw [hev6]; exact ⟨rfl, rfl⟩
        · rw [hev7]; exact ⟨rfl, rfl⟩
        · rw [hev8]; exact ⟨rfl, rfl⟩
        · exact hT_evs ev hrest
  | succ rem' ih =>
    intro idx acc hsum hacc_lt s hrun hpc hmem hsp hx1 hx2 hx3 hx4 hx5 hsaved hx18 hx30
    have hidx : idx < paymentsCount a.preset := by omega
    have hrem_lt : rem' + 2 < 2 ^ 64 := by
      have hpc_lt : paymentsCount a.preset ≤ 64 := by cases a.preset <;> decide
      omega
    -- 0: ldr x6, [x4, #0x28]
    have hfit_vi : Fits (paymentAddr a idx + paymentBuilderIndexOffset) 8 :=
      fits_payment_field a hstate hidx (by decide)
    have hea_vi : s.readReg64 (.gpr 4#5) + 0x28#64 = addr (paymentAddr a idx + paymentBuilderIndexOffset) := by
      rw [hx4]; unfold paymentBuilderIndexOffset; rw [← BitVec.ofNat_add]
    have hcanR_vi : s.mem.canRead (addr (paymentAddr a idx + paymentBuilderIndexOffset)) 8 = true := by
      rw [hmem]
      exact canRead8_of_within e.state.mem _ _ hcanR_st _ hfit_vi fun j hj =>
        within_payment_field a hstate hidx _ (by decide) j hj
    have hread_vi : s.mem.read64 (addr (paymentAddr a idx + paymentBuilderIndexOffset)) =
        BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hmem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
      unfold paymentBuilderIndex; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
    have hf0 : e.prog.fetchMem s.mem s.pc = some iL2LdrIdx := by
      rw [himg, hmem, hpc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 0) (by decide)
    have hst0 := step_ldr_off e.prog s 6#5 4#5 (by decide) 0x28#64 _ hea_vi hcanR_vi
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iL2LdrIdx s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 1)) := by
      rw [hs1, hst0.1, hpc]; exact pc_step e.base (loop2Base a.preset)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
    have hs1_x6 : s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hs1, hst0.2.2.2.2.2.1, hread_vi]
    have hs1_other : ∀ k, k ≠ 6#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    -- 1: subs xzr, x6, x1
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iCmpIdx := by
      rw [himg, hs1_mem, hs1_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 1) (by decide)
    have hst1 := step_cmp_subs e.prog s1 6#5 1#5
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iCmpIdx s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 2)) := by
      rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base (loop2Base a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_regs : ∀ k, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by rw [hs2, hst1.2.2.2.2.2]
    have hs2_z : s2.pstate.z = decide (paymentBuilderIndex m a idx = builderIndexVal m a) := by
      rw [hs2, hst1.2.2.2.2.1, hs1_x6, hs1_other 1#5 (by decide), hx1]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      have hev_lt : paymentBuilderIndex m a idx < 2 ^ 64 := u64At_lt m _
      have hvi_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hev_lt, Nat.mod_eq_of_lt hvi_lt] at ht
        exact ht
      · intro h; rw [h]
    -- 2: b.ne +0x10
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iBneNext := by
      rw [himg, hs2_mem, hs2_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 2) (by decide)
    have hst2 := step_bcond_ne e.prog s2 0x10#64
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iBneNext s2 := ⟨_, rfl⟩
    have hev0 : e.mkEvent iL2LdrIdx s =
        ⟨s.pc, e.state.sp, [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp, evalAddrMode, hea_vi]
    have hev1 : e.mkEvent iCmpIdx s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    have hev2 : e.mkEvent iBneNext s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · have hz_t : s2.pstate.z = true := by rw [hs2_z]; simp [hmatch]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 3)) := by
        rw [hs3, hst2.1, hz_t]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, hs2_pc]
        exact pc_step e.base (loop2Base a.preset + 2)
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by
        rw [hs3, hst2.2.2.2.2.2, hs2_regs]
      -- 3: ldr x6, [x4, #0x20]
      have hfit_amt : Fits (paymentAddr a idx + paymentAmountOffset) 8 :=
        fits_payment_field a hstate hidx (by decide)
      have hea_amt : s3.readReg64 (.gpr 4#5) + 0x20#64 = addr (paymentAddr a idx + paymentAmountOffset) := by
        rw [hs3_regs, hs1_other 4#5 (by decide), hx4]; unfold paymentAmountOffset; rw [← BitVec.ofNat_add]
      have hcanR_amt : s3.mem.canRead (addr (paymentAddr a idx + paymentAmountOffset)) 8 = true := by
        rw [hs3_mem]
        exact canRead8_of_within e.state.mem _ _ hcanR_st _ hfit_amt fun j hj =>
          within_payment_field a hstate hidx _ (by decide) j hj
      have hread_amt : s3.mem.read64 (addr (paymentAddr a idx + paymentAmountOffset)) =
          BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs3_mem]
        apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
        unfold paymentAmount; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some iL2LdrAmt := by
        rw [himg, hs3_mem, hs3_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 3) (by decide)
      have hst3 := step_ldr_off e.prog s3 6#5 4#5 (by decide) 0x20#64 _ hea_amt hcanR_amt
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iL2LdrAmt s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 4)) := by
        rw [hs4, hst3.1, hs3_pc]; exact pc_step e.base (loop2Base a.preset + 3)
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_x6 : s4.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs4, hst3.2.2.2.2.2.1, hread_amt]
      have hs4_other : ∀ k, k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs4, hst3.2.2.2.2.2.2 _ hk, hs3_regs, hs1_other _ hk]
      -- 4: adds x3, x3, x6
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddsAcc := by
        rw [himg, hs4_mem, hs4_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 4) (by decide)
      have hst4 := step_adds_shift e.prog s4 3#5 3#5 6#5 (by decide)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddsAcc s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 5)) := by
        rw [hs5, hst4.1, hs4_pc]; exact pc_step e.base (loop2Base a.preset + 4)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hamt_lt : paymentAmount m a idx < 2 ^ 64 := u64At_lt m _
      have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ acc + paymentAmount m a idx) := by
        rw [hs5, hst4.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
        rw [hs5, hst4.2.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, ← BitVec.ofNat_add]
      have hs5_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk3 hk6 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk3, hs4_other _ hk6]
      -- 5: b.hs tailOv
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iL2BhsOv := by
        rw [himg, hs5_mem, hs5_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 5) (by decide)
      have hst5 := step_bcond_cs e.prog s5 0x1c#64
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iL2BhsOv s5 := ⟨_, rfl⟩
      have hev3 : e.mkEvent iL2LdrAmt s3 =
          ⟨s3.pc, e.state.sp, [⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp, evalAddrMode, hea_amt]
      have hev4 : e.mkEvent iAddsAcc s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent iL2BhsOv s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · have hc_f : s5.pstate.c = false := by rw [hs5_c]; simp [hstep]
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 6)) := by
          rw [hs6, hst5.1, hc_f]; simp only [Bool.false_eq_true, ite_false, hs5_pc]
          exact pc_step e.base (loop2Base a.preset + 5)
        have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
        have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
        have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
        have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
          rw [hs6, hst5.2.2.2.2.2, hs5_x3]
        have hs6_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk3 hk6 => by rw [hs6, hst5.2.2.2.2.2, hs5_other _ hk3 hk6]
        -- 6: add x4, x4, #0x38
        have hf6 : e.prog.fetchMem s6.mem s6.pc = some iL2AddPtr := by
          rw [himg, hs6_mem, hs6_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 6) (by decide)
        have hst6 := step_add_imm e.prog s6 4#5 4#5 (by decide) 0x038#12
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iL2AddPtr s6 := ⟨_, rfl⟩
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 7)) := by
          rw [hs7, hst6.1, hs6_pc]; exact pc_step e.base (loop2Base a.preset + 6)
        have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst6.2.1, hs6_mem]
        have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
        have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
        have hs7_x4 : s7.readReg64 (.gpr 4#5) = addr (paymentAddr a (idx + 1)) := by
          rw [hs7, hst6.2.2.2.2.2.1, hs6_other 4#5 (by decide) (by decide), hx4]
          change addr (paymentAddr a idx) + BitVec.ofNat 64 paymentMemBytes = addr (paymentAddr a (idx + 1))
          have hpn : paymentAddr a idx + paymentMemBytes = paymentAddr a (idx + 1) := by
            unfold paymentAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          rw [← BitVec.ofNat_add, hpn]
        have hs7_other : ∀ k, k ≠ 4#5 → k ≠ 3#5 → k ≠ 6#5 →
            s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk4 hk3 hk6 => by
          rw [hs7, hst6.2.2.2.2.2.2 _ hk4, hs6_other _ hk3 hk6]
        -- 7: subs x5, x5, #1
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iL2SubsCnt := by
          rw [himg, hs7_mem, hs7_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 7) (by decide)
        have hst7 := step_subs_imm1 e.prog s7 5#5 5#5 (by decide)
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iL2SubsCnt s7 := ⟨_, rfl⟩
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 8)) := by
          rw [hs8, hst7.1, hs7_pc]; exact pc_step e.base (loop2Base a.preset + 7)
        have hs8_mem : s8.mem = e.state.mem := by rw [hs8, hst7.2.1, hs7_mem]
        have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
        have hs8_sp : s8.sp = e.state.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
        have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) := by
          rw [hs8, hst7.2.2.2.2.2.1, hs7_other 5#5 (by decide) (by decide) (by decide), hx5]
          rw [show rem' + 1 + 1 = (rem' + 1) + 1 from rfl, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _
        have hs8_z : s8.pstate.z = false := by
          rw [hs8, hst7.2.2.2.2.1, hs7_other 5#5 (by decide) (by decide) (by decide), hx5]
          rw [decide_eq_false_iff_not]
          intro hc
          have ht := congrArg BitVec.toNat hc
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
          change rem' + 1 + 1 = 1 at ht
          omega
        have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 3#5 → k ≠ 6#5 →
            s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk5 hk4 hk3 hk6 => by
          rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk4 hk3 hk6]
        -- 8: b.ne loop2 (taken)
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some iL2BneLoop := by
          rw [himg, hs8_mem, hs8_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 8) (by decide)
        have hst8 := step_bcond_ne e.prog s8 0xffffffffffffffe0#64
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iL2BneLoop s8 := ⟨_, rfl⟩
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 0)) := by
          rw [hs9, hst8.1, hs8_z]; simp only [Bool.not_false, ite_true, hs8_pc]
          exact pc_l2_back e.base a.preset
        have hs9_mem : s9.mem = e.state.mem := by rw [hs9, hst8.2.1, hs8_mem]
        have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
        have hs9_sp : s9.sp = e.state.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
        have hs9_regs : ∀ k, s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := fun k => by rw [hs9, hst8.2.2.2.2.2]
        have hev6 : e.mkEvent iL2AddPtr s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
        have hev7 : e.mkEvent iL2SubsCnt s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
        have hev8 : e.mkEvent iL2BneLoop s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ :=
          ih (idx + 1) (acc + paymentAmount m a idx) (by omega) hstep
            s9 hs9_run hs9_pc hs9_mem hs9_sp
            (by rw [hs9_regs, hs8_other 1#5 (by decide) (by decide) (by decide) (by decide), hx1])
            (by rw [hs9_regs, hs8_other 2#5 (by decide) (by decide) (by decide) (by decide), hx2])
            (by rw [hs9_regs, hs8, hst7.2.2.2.2.2.2 _ (by decide), hs7, hst6.2.2.2.2.2.2 _ (by decide), hs6_x3])
            (by rw [hs9_regs, hs8, hst7.2.2.2.2.2.2 _ (by decide), hs7_x4])
            (by rw [hs9_regs, hs8_x5])
            (fun k hk1 hk2 => by
              dsimp only [argReg] at hsaved ⊢
              rw [hs9_regs, hs8_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))]
              exact hsaved k hk1 hk2)
            (by dsimp only [argReg] at hx18 ⊢; rw [hs9_regs, hs8_other _ (by decide) (by decide) (by decide) (by decide)]; exact hx18)
            (by dsimp only [argReg] at hx30 ⊢; rw [hs9_regs, hs8_other _ (by decide) (by decide) (by decide) (by decide)]; exact hx30)
        have hw8 := dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw_r
        have hw7 := dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 hw8
        have hw6 := dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 hw7
        have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw6
        have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
        have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
        have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
        have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
        have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
        rw [paymentsLoopOutcome_succ]; simp only [hmatch, hstep, ite_true]
        refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by
          cases hres : paymentsLoopOutcome m a (acc + paymentAmount m a idx) (idx + 1) (rem' + 1) <;>
            rw [hres] at hr_out <;> exact hr_out⟩
        · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hr_acc]
          simp [loop2Accesses, hmatch, hstep]
        · simp only [List.length_cons, hr_len, loop2Steps, hmatch, hstep, ↓reduceIte]; omega
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · rw [hev0]; exact ⟨rfl, rfl⟩
          · rw [hev1]; exact ⟨rfl, rfl⟩
          · rw [hev2]; exact ⟨rfl, rfl⟩
          · rw [hev3]; exact ⟨rfl, rfl⟩
          · rw [hev4]; exact ⟨rfl, rfl⟩
          · rw [hev5]; exact ⟨rfl, rfl⟩
          · rw [hev6]; exact ⟨rfl, rfl⟩
          · rw [hev7]; exact ⟨rfl, rfl⟩
          · rw [hev8]; exact ⟨rfl, rfl⟩
          · exact hr_evs ev hrest
      · -- Overflow in loop 2
        have hc_t : s5.pstate.c = true := by rw [hs5_c, decide_eq_true (by omega)]
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (tailOvBase a.preset + 0)) := by
          rw [hs6, hst5.1, ite_eq_left hc_t, hs5_pc]; exact pc_l2_bhs_ov e.base a.preset
        have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
        have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
        have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
        have hs6_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk3 hk6 => by rw [hs6, hst5.2.2.2.2.2, hs5_other _ hk3 hk6]
        obtain ⟨f, tailEvs, hwT, hf_pc, hf_sp, hf_mem, hf_x0, hf_sav, hf_18, hT_acc, hT_len, hT_evs⟩ :=
          tail_ov_eval e m a himg hmk hlod s6 hs6_run hs6_pc hs6_mem hs6_sp
            (fun k hk1 hk2 => by
              dsimp only [argReg] at hsaved ⊢
              rw [hs6_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))]
              exact hsaved k hk1 hk2)
            (by dsimp only [argReg] at hx18 ⊢; rw [hs6_other _ (by decide) (by decide)]; exact hx18)
            (by dsimp only [argReg] at hx30 ⊢; rw [hs6_other _ (by decide) (by decide)]; exact hx30)
        have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hwT
        have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
        have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
        have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
        have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
        have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
        rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, hstep, ite_true, ite_false]
        refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, hf_x0, hf_mem⟩
        · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hT_acc]; simp [loop2Accesses, hmatch, hstep]
        · simp only [List.length_cons, hT_len, loop2Steps, hmatch, hstep, ite_true, ite_false]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · rw [hev0]; exact ⟨rfl, rfl⟩
          · rw [hev1]; exact ⟨rfl, rfl⟩
          · rw [hev2]; exact ⟨rfl, rfl⟩
          · rw [hev3]; exact ⟨rfl, rfl⟩
          · rw [hev4]; exact ⟨rfl, rfl⟩
          · rw [hev5]; exact ⟨rfl, rfl⟩
          · exact hT_evs ev hrest
    · -- No match in loop 2
      have hz_f : s2.pstate.z = false := by rw [hs2_z]; simp [hmatch]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 6)) := by
        rw [hs3, hst2.1, hz_f]; simp only [Bool.not_false, ite_true, hs2_pc]
        exact pc_l2_bne_next e.base a.preset
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_other : ∀ k, k ≠ 6#5 → s3.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs3, hst2.2.2.2.2.2, hs2_regs, hs1_other _ hk]
      -- 6: add x4, x4, #0x38
      have hf6 : e.prog.fetchMem s3.mem s3.pc = some iL2AddPtr := by
        rw [himg, hs3_mem, hs3_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 6) (by decide)
      have hst6 := step_add_imm e.prog s3 4#5 4#5 (by decide) 0x038#12
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iL2AddPtr s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 7)) := by
        rw [hs4, hst6.1, hs3_pc]; exact pc_step e.base (loop2Base a.preset + 6)
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst6.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst6.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst6.2.2.2.1]; exact hs3_sp
      have hs4_x4 : s4.readReg64 (.gpr 4#5) = addr (paymentAddr a (idx + 1)) := by
        rw [hs4, hst6.2.2.2.2.2.1, hs3_other 4#5 (by decide), hx4]
        change addr (paymentAddr a idx) + BitVec.ofNat 64 paymentMemBytes = addr (paymentAddr a (idx + 1))
        have hpn : paymentAddr a idx + paymentMemBytes = paymentAddr a (idx + 1) := by
          unfold paymentAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [← BitVec.ofNat_add, hpn]
      have hs4_other : ∀ k, k ≠ 4#5 → k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk4 hk6 => by rw [hs4, hst6.2.2.2.2.2.2 _ hk4, hs3_other _ hk6]
      -- 7: subs x5, x5, #1
      have hf7 : e.prog.fetchMem s4.mem s4.pc = some iL2SubsCnt := by
        rw [himg, hs4_mem, hs4_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 7) (by decide)
      have hst7 := step_subs_imm1 e.prog s4 5#5 5#5 (by decide)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iL2SubsCnt s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 8)) := by
        rw [hs5, hst7.1, hs4_pc]; exact pc_step e.base (loop2Base a.preset + 7)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst7.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst7.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst7.2.2.2.1]; exact hs4_sp
      have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs5, hst7.2.2.2.2.2.1, hs4_other 5#5 (by decide) (by decide), hx5]
        rw [show rem' + 1 + 1 = (rem' + 1) + 1 from rfl, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have hs5_z : s5.pstate.z = false := by
        rw [hs5, hst7.2.2.2.2.1, hs4_other 5#5 (by decide) (by decide), hx5]
        rw [decide_eq_false_iff_not]
        intro hc
        have ht := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
        change rem' + 1 + 1 = 1 at ht
        omega
      have hs5_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk5 hk4 hk6 => by rw [hs5, hst7.2.2.2.2.2.2 _ hk5, hs4_other _ hk4 hk6]
      -- 8: b.ne loop2 (taken)
      have hf8 : e.prog.fetchMem s5.mem s5.pc = some iL2BneLoop := by
        rw [himg, hs5_mem, hs5_pc]; simpa [loop2Instr] using fetch_loop2 hloadp (j := 8) (by decide)
      have hst8 := step_bcond_ne e.prog s5 0xffffffffffffffe0#64
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iL2BneLoop s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 0)) := by
        rw [hs6, hst8.1, hs5_z]; simp only [Bool.not_false, ite_true, hs5_pc]
        exact pc_l2_back e.base a.preset
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst8.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst8.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst8.2.2.2.1]; exact hs5_sp
      have hs6_regs : ∀ k, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k => by rw [hs6, hst8.2.2.2.2.2]
      have hev6 : e.mkEvent iL2AddPtr s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev7 : e.mkEvent iL2SubsCnt s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev8 : e.mkEvent iL2BneLoop s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ :=
        ih (idx + 1) acc (by omega) hacc_lt
          s6 hs6_run hs6_pc hs6_mem hs6_sp
          (by rw [hs6_regs, hs5_other 1#5 (by decide) (by decide) (by decide), hx1])
          (by rw [hs6_regs, hs5_other 2#5 (by decide) (by decide) (by decide), hx2])
          (by rw [hs6_regs, hs5_other 3#5 (by decide) (by decide) (by decide), hx3])
          (by rw [hs6_regs, hs5, hst7.2.2.2.2.2.2 _ (by decide), hs4_x4])
          (by rw [hs6_regs, hs5_x5])
          (fun k hk1 hk2 => by
            dsimp only [argReg] at hsaved ⊢
            rw [hs6_regs, hs5_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))]
            exact hsaved k hk1 hk2)
          (by dsimp only [argReg] at hx18 ⊢; rw [hs6_regs, hs5_other _ (by decide) (by decide) (by decide)]; exact hx18)
          (by dsimp only [argReg] at hx30 ⊢; rw [hs6_regs, hs5_other _ (by decide) (by decide) (by decide)]; exact hx30)
      have hw5 := dwalk_step_nc_eq hs5_run hf8 rfl rfl hs6 hw_r
      have hw4 := dwalk_step_nc_eq hs4_run hf7 rfl rfl hs5 hw5
      have hw3 := dwalk_step_nc_eq hs3_run hf6 rfl rfl hs4 hw4
      have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
      have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
      have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
      rw [paymentsLoopOutcome_succ]; simp only [hmatch, ite_false]
      refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by
        cases hres : paymentsLoopOutcome m a acc (idx + 1) (rem' + 1) <;>
          rw [hres] at hr_out <;> exact hr_out⟩
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev6, hev7, hev8, hr_acc]
        simp [loop2Accesses, hmatch]
      · simp only [List.length_cons, hr_len, loop2Steps, hmatch, ite_false]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · rw [hev0]; exact ⟨rfl, rfl⟩
        · rw [hev1]; exact ⟨rfl, rfl⟩
        · rw [hev2]; exact ⟨rfl, rfl⟩
        · rw [hev6]; exact ⟨rfl, rfl⟩
        · rw [hev7]; exact ⟨rfl, rfl⟩
        · rw [hev8]; exact ⟨rfl, rfl⟩
        · exact hr_evs ev hrest

private theorem eval_mid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hstate : Fits a.state (beaconStateMinBytes a.preset))
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hm_all : ∀ p, e.state.mem.read8 p = m p)
    (hcanR_st : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (acc1 : Nat) (hacc1_lt : acc1 < 2 ^ 64)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * midBase a.preset))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (.gpr 0#5) = addr a.state)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a))
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc1)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses =
        loop2Accesses m a acc1 0 (paymentsCount a.preset - 1) ++
          (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
           | some _ => [⟨true, addr a.out, 8⟩]
           | none => []) ∧
      evs.length =
        midSteps a.preset + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) +
          (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
           | some _ => 3
           | none => 2) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = e.state.mem := by
  have hpc_ge : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc_ge
  cases hp : a.preset
  · -- Mainnet mid (4 instructions: 19..22)
    have himg' : e.prog = Arm64.Program.ofWords e.base (presetWords .mainnet).toList := hp ▸ himg
    have hlod' : (Arm64.Program.ofWords e.base (presetWords .mainnet).toList).CodeLoaded e.state.mem := by
      rw [← himg']; exact hlod
    have hpc' : s.pc = e.base + BitVec.ofNat 64 (4 * 19) := by rw [hpc, hp]; rfl
    -- 19: mov x16, #0xc910
    have hf0 : e.prog.fetchMem s.mem s.pc = some imMovzPay := by
      rw [hmem, hpc', fetch_at e .mainnet e.state.mem himg' hlod 19 (by decide)]; dsimp only [presetWords]; exact dec_mid_m0
    have hst0 := step_movz e.prog s 16#5 (by decide) 0xc910#16
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst imMovzPay s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 20) := by rw [hs1, hst0.1, hpc']; exact pc_step e.base 19
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
    have hs1_x16 : s1.readReg64 (.gpr 16#5) = (0xc910#16 : BitVec 16).setWidth 64 := by rw [hs1, hst0.2.2.2.2.2.1]
    have hs1_other : ∀ k, k ≠ 16#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    -- 20: movk x16, #0x29, lsl #16
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some imMovk29 := by
      rw [hs1_mem, hs1_pc, fetch_at e .mainnet e.state.mem himg' hlod 20 (by decide)]; dsimp only [presetWords]; exact dec_mid_m1
    have hst1 := step_movk16 e.prog s1 16#5 (by decide) 0x0029#16
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imMovk29 s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 21) := by rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base 20
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (builderPendingPaymentsOffset .mainnet) := by
      rw [hs2, hst1.2.2.2.2.2.1, hs1_x16]; decide
    have hs2_other : ∀ k, k ≠ 16#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk, hs1_other _ hk]
    -- 21: add x4, x0, x16
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iAddPayBase := by
      rw [hs2_mem, hs2_pc, fetch_at e .mainnet e.state.mem himg' hlod 21 (by decide)]; dsimp only [presetWords]; exact dec_mid_m2
    have hst2 := step_add_shift e.prog s2 4#5 0#5 16#5 (by decide)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iAddPayBase s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 22) := by rw [hs3, hst2.1, hs2_pc]; exact pc_step e.base 21
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = addr (paymentAddr a 0) := by
      rw [hs3, hst2.2.2.2.2.2.1, hs2_other 0#5 (by decide), hx0, hs2_x16]
      unfold paymentAddr; rw [Nat.mul_zero, Nat.add_zero, hp, ← BitVec.ofNat_add]
    have hs3_other : ∀ k, k ≠ 4#5 → k ≠ 16#5 → s3.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk4 hk16 => by
      rw [hs3, hst2.2.2.2.2.2.2 _ hk4, hs2_other _ hk16]
    -- 22: mov x5, #0x40
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some (iMovPayCnt .mainnet) := by
      rw [hs3_mem, hs3_pc, fetch_at e .mainnet e.state.mem himg' hlod 22 (by decide)]; dsimp only [presetWords]; exact dec_mid_m3
    have hst3 := step_movz e.prog s3 5#5 (by decide) 0x0040#16
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst (iMovPayCnt .mainnet) s3 := ⟨_, rfl⟩
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 0)) := by
      rw [hs4, hst3.1, hs3_pc, hp]; exact pc_step e.base 22
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (paymentsCount a.preset - 1 + 1) := by
      rw [hpc_eq, hp, hs4, hst3.2.2.2.2.2.1]; decide
    have hs4_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 16#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk5 hk4 hk16 => by rw [hs4, hst3.2.2.2.2.2.2 _ hk5, hs3_other _ hk4 hk16]
    have hev0 : e.mkEvent imMovzPay s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent imMovk29 s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    have hev2 : e.mkEvent iAddPayBase s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    have hev3 : e.mkEvent (iMovPayCnt .mainnet) s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
    have hl2 := eval_loop2 e m a himg htb hmk hstate hfit_out hdataApart hm_all hcanR_st hcanW_out hlod
      (paymentsCount a.preset - 1) 0 acc1 (by omega) hacc1_lt
      s4 hs4_run hs4_pc hs4_mem hs4_sp
      (by rw [hs4_other 1#5 (by decide) (by decide) (by decide), hx1])
      (by rw [hs4_other 2#5 (by decide) (by decide) (by decide), hx2])
      (by rw [hs4_other 3#5 (by decide) (by decide) (by decide), hx3])
      (by rw [hs4, hst3.2.2.2.2.2.2 _ (by decide), hs3_x4])
      hs4_x5
      (fun k hk1 hk2 => by
        dsimp only [argReg]
        rw [hs4_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
          (gpr_preserved_ne hk1 hk2 _ (by decide))
          (gpr_preserved_ne hk1 hk2 _ (by decide))]
        exact hsaved k hk1 hk2)
      (by dsimp only [argReg] at hx18 ⊢; rw [hs4_other _ (by decide) (by decide) (by decide)]; exact hx18)
      (by dsimp only [argReg] at hx30 ⊢; rw [hs4_other _ (by decide) (by decide) (by decide)]; exact hx30)
    rw [hpc_eq] at hl2
    obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ := hl2
    rw [hp] at hr_acc hr_len hr_out
    have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw_r
    have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
    have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
    have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
    refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by
      cases hres : paymentsLoopOutcome m a acc1 0 (paymentsCount .mainnet) <;>
        rw [hres] at hr_out <;> exact hr_out⟩
    · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hr_acc, List.nil_append]
    · simp only [List.length_cons, hr_len, midSteps]; omega
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hrest
      · rw [hev0]; exact ⟨rfl, rfl⟩
      · rw [hev1]; exact ⟨rfl, rfl⟩
      · rw [hev2]; exact ⟨rfl, rfl⟩
      · rw [hev3]; exact ⟨rfl, rfl⟩
      · exact hr_evs ev hrest
  · -- Minimal mid (3 instructions: 15..17)
    have himg' : e.prog = Arm64.Program.ofWords e.base (presetWords .minimal).toList := hp ▸ himg
    have hlod' : (Arm64.Program.ofWords e.base (presetWords .minimal).toList).CodeLoaded e.state.mem := by
      rw [← himg']; exact hlod
    have hpc' : s.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [hpc, hp]; rfl
    -- 15: mov x16, #0x2998
    have hf0 : e.prog.fetchMem s.mem s.pc = some inMovzPay := by
      rw [hmem, hpc', fetch_at e .minimal e.state.mem himg' hlod 15 (by decide)]; dsimp only [presetWords]; exact dec_mid_n0
    have hst0 := step_movz e.prog s 16#5 (by decide) 0x2998#16
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst inMovzPay s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [hs1, hst0.1, hpc']; exact pc_step e.base 15
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
    have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (builderPendingPaymentsOffset .minimal) := by
      rw [hs1, hst0.2.2.2.2.2.1]; decide
    have hs1_other : ∀ k, k ≠ 16#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    -- 16: add x4, x0, x16
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iAddPayBase := by
      rw [hs1_mem, hs1_pc, fetch_at e .minimal e.state.mem himg' hlod 16 (by decide)]; dsimp only [presetWords]; exact dec_mid_n1
    have hst1 := step_add_shift e.prog s1 4#5 0#5 16#5 (by decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iAddPayBase s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 17) := by rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base 16
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = addr (paymentAddr a 0) := by
      rw [hs2, hst1.2.2.2.2.2.1, hs1_other 0#5 (by decide), hx0, hs1_x16]
      unfold paymentAddr; rw [Nat.mul_zero, Nat.add_zero, hp, ← BitVec.ofNat_add]
    have hs2_other : ∀ k, k ≠ 4#5 → k ≠ 16#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk4 hk16 => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk4, hs1_other _ hk16]
    -- 17: mov x5, #0x10
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some (iMovPayCnt .minimal) := by
      rw [hs2_mem, hs2_pc, fetch_at e .minimal e.state.mem himg' hlod 17 (by decide)]; dsimp only [presetWords]; exact dec_mid_n2
    have hst2 := step_movz e.prog s2 5#5 (by decide) 0x0010#16
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst (iMovPayCnt .minimal) s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loop2Base a.preset + 0)) := by
      rw [hs3, hst2.1, hs2_pc, hp]; exact pc_step e.base 17
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (paymentsCount a.preset - 1 + 1) := by
      rw [hpc_eq, hp, hs3, hst2.2.2.2.2.2.1]; decide
    have hs3_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 16#5 → s3.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk5 hk4 hk16 => by rw [hs3, hst2.2.2.2.2.2.2 _ hk5, hs2_other _ hk4 hk16]
    have hev0 : e.mkEvent inMovzPay s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iAddPayBase s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    have hev2 : e.mkEvent (iMovPayCnt .minimal) s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    have hl2 := eval_loop2 e m a himg htb hmk hstate hfit_out hdataApart hm_all hcanR_st hcanW_out hlod
      (paymentsCount a.preset - 1) 0 acc1 (by omega) hacc1_lt
      s3 hs3_run hs3_pc hs3_mem hs3_sp
      (by rw [hs3_other 1#5 (by decide) (by decide) (by decide), hx1])
      (by rw [hs3_other 2#5 (by decide) (by decide) (by decide), hx2])
      (by rw [hs3_other 3#5 (by decide) (by decide) (by decide), hx3])
      (by rw [hs3, hst2.2.2.2.2.2.2 _ (by decide), hs2_x4])
      hs3_x5
      (fun k hk1 hk2 => by
        dsimp only [argReg]
        rw [hs3_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
          (gpr_preserved_ne hk1 hk2 _ (by decide))
          (gpr_preserved_ne hk1 hk2 _ (by decide))]
        exact hsaved k hk1 hk2)
      (by dsimp only [argReg] at hx18 ⊢; rw [hs3_other _ (by decide) (by decide) (by decide)]; exact hx18)
      (by dsimp only [argReg] at hx30 ⊢; rw [hs3_other _ (by decide) (by decide) (by decide)]; exact hx30)
    rw [hpc_eq] at hl2
    obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ := hl2
    rw [hp] at hr_acc hr_len hr_out
    have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw_r
    have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
    have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
    refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by
      cases hres : paymentsLoopOutcome m a acc1 0 (paymentsCount .minimal) <;>
        rw [hres] at hr_out <;> exact hr_out⟩
    · simp only [List.flatMap_cons, hev0, hev1, hev2, hr_acc, List.nil_append]
    · simp only [List.length_cons, hr_len, midSteps]; omega
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hrest
      · rw [hev0]; exact ⟨rfl, rfl⟩
      · rw [hev1]; exact ⟨rfl, rfl⟩
      · rw [hev2]; exact ⟨rfl, rfl⟩
      · exact hr_evs ev hrest

private theorem eval_loop1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hstate : Fits a.state (beaconStateMinBytes a.preset))
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hm_all : ∀ p, e.state.mem.read8 p = m p)
    (hcanR_st : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.state.mem.canRead p 1 = true)
    (hcanR_wdr : ∀ p, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p →
      e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hlod : e.prog.CodeLoaded e.state.mem) :
    ∀ (rem idx acc : Nat),
      idx + rem = partCount m a →
      acc < 2 ^ 64 →
      rem < 2 ^ 64 →
      ∀ (s : Arm64.State),
        s.status = .Running →
        s.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 0)) →
        s.mem = e.state.mem →
        s.sp = e.state.sp →
        s.readReg64 (.gpr 0#5) = addr a.state →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) →
        s.readReg64 (.gpr 2#5) = addr a.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
        (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
        s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
        s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) →
        ∃ f evs,
          DWalk e.prog e.mkEvent 0 s f evs ∧
          f.pc = e.state.readReg64 (.gpr 30#5) ∧
          f.sp = e.state.sp ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            loop1Accesses m a acc idx rem ++
              (match withdrawalsLoopOutcome m a acc idx rem with
               | none => []
               | some acc1 =>
                 loop2Accesses m a acc1 0 (paymentsCount a.preset - 1) ++
                   (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
                    | some _ => [⟨true, addr a.out, 8⟩]
                    | none => [])) ∧
          evs.length =
            loop1Steps m a acc idx rem +
              (match withdrawalsLoopOutcome m a acc idx rem with
               | none => 2
               | some acc1 =>
                 midSteps a.preset + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) +
                   (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
                    | some _ => 3
                    | none => 2)) ∧
          (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
          match (match withdrawalsLoopOutcome m a acc idx rem with
                 | some acc1 => paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset)
                 | none => none) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = e.state.mem := by
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← himg]; exact hlod
  intro rem
  induction rem with
  | zero =>
    intro idx acc _ hacc_lt _ s hrun hpc hmem hsp hx0 hx1 hx2 hx3 _ hx5 hsaved hx18 hx30
    have hf0 : e.prog.fetchMem s.mem s.pc = some iL1Cbz := by
      rw [himg, hmem, hpc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 0) (by decide)
    have hst0 := step_cbz e.prog s 5#5 0x28#64
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iL1Cbz s := ⟨_, rfl⟩
    have hz : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * midBase a.preset) := by
      rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.1, ite_eq_left hz, hpc]; exact pc_l1_cbz_mid e.base a.preset
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.2.2.1]; exact hsp
    have hs1_regs : ∀ k, s1.readReg64 (argReg k) = s.readReg64 (argReg k) := fun k => by
      dsimp only [argReg]; rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.2.2.2.2]
    have hev0 : e.mkEvent iL1Cbz s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    obtain ⟨f, midEvs, hwM, hf_pc, hf_sp, hf_sav, hf_18, hM_acc, hM_len, hM_evs, hM_out⟩ :=
      eval_mid e m a himg htb hmk hstate hfit_out hdataApart hm_all hcanR_st hcanW_out hlod acc hacc_lt
        s1 hs1_run hs1_pc hs1_mem hs1_sp
        (by simpa [argReg] using (hs1_regs 0).trans hx0)
        (by simpa [argReg] using (hs1_regs 1).trans hx1)
        (by simpa [argReg] using (hs1_regs 2).trans hx2)
        (by simpa [argReg] using (hs1_regs 3).trans hx3)
        (fun k hk1 hk2 => (hs1_regs k).trans (hsaved k hk1 hk2))
        ((hs1_regs 18).trans hx18)
        ((hs1_regs 30).trans hx30)
    have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hwM
    refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, hev0, List.nil_append, hM_acc, withdrawalsLoopOutcome, loop1Accesses]
    · rw [List.length_cons, hM_len, Nat.add_comm]; simp only [withdrawalsLoopOutcome, loop1Steps]
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hrest
      · rw [hev0]; exact ⟨rfl, rfl⟩
      · exact hM_evs ev hrest
    · simpa [withdrawalsLoopOutcome] using hM_out
  | succ rem ih =>
    intro idx acc hsum hacc_lt hrem_lt s hrun hpc hmem hsp hx0 hx1 hx2 hx3 hx4 hx5 hsaved hx18 hx30
    have hidx : idx < partCount m a := by omega
    -- 0: cbz x5, +0x28 (not taken)
    have hf0 : e.prog.fetchMem s.mem s.pc = some iL1Cbz := by
      rw [himg, hmem, hpc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 0) (by decide)
    have hst0 := step_cbz e.prog s 5#5 0x28#64
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iL1Cbz s := ⟨_, rfl⟩
    have hnz : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5, beq_eq_false_iff_ne]
      intro hc
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
      change rem + 1 = 0 at ht
      omega
    have hnz' : ¬((s.readReg64 (.gpr 5#5) == 0#64) = true) := by rw [hnz]; decide
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 1)) := by
      rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.1, ite_eq_right hnz', hpc]
      exact pc_step e.base (loop1Base a.preset)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.2.2.1]; exact hsp
    have hs1_regs : ∀ k, s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k => by
      rw [hs1]; dsimp only [iL1Cbz]; rw [hst0.2.2.2.2.2]
    -- 1: ldr x6, [x4, #0x20]
    have hfit_vi : Fits (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) 8 :=
      fits_withdrawal_field m a hpart hidx (by decide)
    have hea_vi : s1.readReg64 (.gpr 4#5) + 0x20#64 = addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) := by
      rw [hs1_regs, hx4]; unfold withdrawalBuilderIndexOffset; rw [← BitVec.ofNat_add]
    have hcanR_vi : s1.mem.canRead (addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset)) 8 = true := by
      rw [hs1_mem]
      exact canRead8_of_within e.state.mem _ _ hcanR_wdr _ hfit_vi fun j hj =>
        within_withdrawal_field m a hpart hidx _ (by decide) j hj
    have hread_vi : s1.mem.read64 (addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset)) =
        BitVec.ofNat 64 (withdrawalBuilderIndex m a idx) := by
      rw [hs1_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
      unfold withdrawalBuilderIndex; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iL1LdrIdx := by
      rw [himg, hs1_mem, hs1_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 1) (by decide)
    have hst1 := step_ldr_off e.prog s1 6#5 4#5 (by decide) 0x20#64 _ hea_vi hcanR_vi
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iL1LdrIdx s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 2)) := by
      rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base (loop1Base a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x6 : s2.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (withdrawalBuilderIndex m a idx) := by
      rw [hs2, hst1.2.2.2.2.2.1, hread_vi]
    have hs2_other : ∀ k, k ≠ 6#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk, hs1_regs]
    -- 2: subs xzr, x6, x1
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iCmpIdx := by
      rw [himg, hs2_mem, hs2_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 2) (by decide)
    have hst2 := step_cmp_subs e.prog s2 6#5 1#5
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCmpIdx s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 3)) := by
      rw [hs3, hst2.1, hs2_pc]; exact pc_step e.base (loop1Base a.preset + 2)
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k => by rw [hs3, hst2.2.2.2.2.2]
    have hs3_z : s3.pstate.z = decide (withdrawalBuilderIndex m a idx = builderIndexVal m a) := by
      rw [hs3, hst2.2.2.2.2.1, hs2_x6, hs2_other 1#5 (by decide), hx1]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hev_lt : withdrawalBuilderIndex m a idx < 2 ^ 64 := u64At_lt m _
      have hvi_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
      constructor
      · intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hev_lt, Nat.mod_eq_of_lt hvi_lt] at ht
        exact ht
      · intro h; rw [h]
    -- 3: b.ne +0x10
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iBneNext := by
      rw [himg, hs3_mem, hs3_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 3) (by decide)
    have hst3 := step_bcond_ne e.prog s3 0x10#64
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iBneNext s3 := ⟨_, rfl⟩
    have hev0 : e.mkEvent iL1Cbz s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iL1LdrIdx s1 =
        ⟨s1.pc, e.state.sp, [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp, evalAddrMode, hea_vi]
    have hev2 : e.mkEvent iCmpIdx s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    have hev3 : e.mkEvent iBneNext s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · have hz_t : s3.pstate.z = true := by rw [hs3_z]; simp [hmatch]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 4)) := by
        rw [hs4, hst3.1, hz_t]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, hs3_pc]
        exact pc_step e.base (loop1Base a.preset + 3)
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_regs : ∀ k, s4.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k => by
        rw [hs4, hst3.2.2.2.2.2, hs3_regs]
      -- 4: ldr x6, [x4, #0x18]
      have hfit_amt : Fits (withdrawalAddr m a idx + withdrawalAmountOffset) 8 :=
        fits_withdrawal_field m a hpart hidx (by decide)
      have hea_amt : s4.readReg64 (.gpr 4#5) + 0x18#64 = addr (withdrawalAddr m a idx + withdrawalAmountOffset) := by
        rw [hs4_regs, hs2_other 4#5 (by decide), hx4]
        unfold withdrawalAmountOffset; rw [← BitVec.ofNat_add]
      have hcanR_amt : s4.mem.canRead (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) 8 = true := by
        rw [hs4_mem]
        exact canRead8_of_within e.state.mem _ _ hcanR_wdr _ hfit_amt fun j hj =>
          within_withdrawal_field m a hpart hidx _ (by decide) j hj
      have hread_amt : s4.mem.read64 (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) =
          BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs4_mem]
        apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
        unfold withdrawalAmount; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iL1LdrAmt := by
        rw [himg, hs4_mem, hs4_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 4) (by decide)
      have hst4 := step_ldr_off e.prog s4 6#5 4#5 (by decide) 0x18#64 _ hea_amt hcanR_amt
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iL1LdrAmt s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 5)) := by
        rw [hs5, hst4.1, hs4_pc]; exact pc_step e.base (loop1Base a.preset + 4)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs5, hst4.2.2.2.2.2.1, hread_amt]
      have hs5_other : ∀ k, k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs5, hst4.2.2.2.2.2.2 _ hk, hs4_regs, hs2_other _ hk]
      -- 5: adds x3, x3, x6
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iAddsAcc := by
        rw [himg, hs5_mem, hs5_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 5) (by decide)
      have hst5 := step_adds_shift e.prog s5 3#5 3#5 6#5 (by decide)
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iAddsAcc s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 6)) := by
        rw [hs6, hst5.1, hs5_pc]; exact pc_step e.base (loop1Base a.preset + 5)
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
      have hamt_lt : withdrawalAmount m a idx < 2 ^ 64 := u64At_lt m _
      have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ acc + withdrawalAmount m a idx) := by
        rw [hs6, hst5.2.2.2.2.1, hs5_other 3#5 (by decide), hx3, hs5_x6, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
        rw [hs6, hst5.2.2.2.2.2.1, hs5_other 3#5 (by decide), hx3, hs5_x6, ← BitVec.ofNat_add]
      have hs6_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk3 hk6 => by rw [hs6, hst5.2.2.2.2.2.2 _ hk3, hs5_other _ hk6]
      -- 6: b.hs tailOv
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some (iL1BhsOv a.preset) := by
        rw [himg, hs6_mem, hs6_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 6) (by decide)
      have hst6 := step_bcond_cs e.prog s6 (match a.preset with | .mainnet => 0x50#64 | .minimal => 0x4c#64)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst (iL1BhsOv a.preset) s6 := ⟨_, rfl⟩
      have hev4 : e.mkEvent iL1LdrAmt s4 =
          ⟨s4.pc, e.state.sp, [⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp, evalAddrMode, hea_amt]
      have hev5 : e.mkEvent iAddsAcc s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent (iL1BhsOv a.preset) s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · have hc_f : s6.pstate.c = false := by rw [hs6_c]; simp [hstep]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 7)) := by
          rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.1, hc_f]; simp only [Bool.false_eq_true, ite_false, hs6_pc]
          exact pc_step e.base (loop1Base a.preset + 6)
        have hs7_mem : s7.mem = e.state.mem := by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.1, hs6_mem]
        have hs7_run : s7.status = .Running := by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.1]; exact hs6_run
        have hs7_sp : s7.sp = e.state.sp := by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.2.1]; exact hs6_sp
        have hs7_x3 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.2.2.2, hs6_x3]
        have hs7_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk3 hk6 => by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.2.2.2, hs6_other _ hk3 hk6]
        -- 7: add x4, x4, #0x28
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iL1AddPtr := by
          rw [himg, hs7_mem, hs7_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 7) (by decide)
        have hst7 := step_add_imm e.prog s7 4#5 4#5 (by decide) 0x028#12
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iL1AddPtr s7 := ⟨_, rfl⟩
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 8)) := by
          rw [hs8, hst7.1, hs7_pc]; exact pc_step e.base (loop1Base a.preset + 7)
        have hs8_mem : s8.mem = e.state.mem := by rw [hs8, hst7.2.1, hs7_mem]
        have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
        have hs8_sp : s8.sp = e.state.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
        have hs8_x4 : s8.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a (idx + 1)) := by
          rw [hs8, hst7.2.2.2.2.2.1, hs7_other 4#5 (by decide) (by decide), hx4]
          change addr (withdrawalAddr m a idx) + BitVec.ofNat 64 withdrawalMemBytes = addr (withdrawalAddr m a (idx + 1))
          have hwn : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
            unfold withdrawalAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          rw [← BitVec.ofNat_add, hwn]
        have hs8_other : ∀ k, k ≠ 4#5 → k ≠ 3#5 → k ≠ 6#5 → s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk4 hk3 hk6 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk4, hs7_other _ hk3 hk6]
        -- 8: sub x5, x5, #1
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some iL1SubCnt := by
          rw [himg, hs8_mem, hs8_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 8) (by decide)
        have hst8 := step_sub_imm1 e.prog s8 5#5 5#5 (by decide)
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iL1SubCnt s8 := ⟨_, rfl⟩
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 9)) := by
          rw [hs9, hst8.1, hs8_pc]; exact pc_step e.base (loop1Base a.preset + 8)
        have hs9_mem : s9.mem = e.state.mem := by rw [hs9, hst8.2.1, hs8_mem]
        have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
        have hs9_sp : s9.sp = e.state.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
        have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
          rw [hs9, hst8.2.2.2.2.2.1, hs8_other 5#5 (by decide) (by decide) (by decide), hx5]
          rw [BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _
        have hs9_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 3#5 → k ≠ 6#5 →
            s9.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk5 hk4 hk3 hk6 => by
          rw [hs9, hst8.2.2.2.2.2.2 _ hk5, hs8_other _ hk4 hk3 hk6]
        -- 9: b loop1Base
        have hf9 : e.prog.fetchMem s9.mem s9.pc = some iL1LoopB := by
          rw [himg, hs9_mem, hs9_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 9) (by decide)
        have hst9 := step_b e.prog s9 0xffffffffffffffdc#64
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iL1LoopB s9 := ⟨_, rfl⟩
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 0)) := by
          rw [hs10, hst9.1, hs9_pc]; exact pc_l1_back e.base a.preset
        have hs10_mem : s10.mem = e.state.mem := by rw [hs10, hst9.2.1, hs9_mem]
        have hs10_run : s10.status = .Running := by rw [hs10, hst9.2.2.1]; exact hs9_run
        have hs10_sp : s10.sp = e.state.sp := by rw [hs10, hst9.2.2.2.1]; exact hs9_sp
        have hs10_regs : ∀ k, s10.readReg64 (.gpr k) = s9.readReg64 (.gpr k) := fun k => by rw [hs10, hst9.2.2.2.2.2]
        have hev7 : e.mkEvent iL1AddPtr s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
        have hev8 : e.mkEvent iL1SubCnt s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        have hev9 : e.mkEvent iL1LoopB s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
        obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ :=
          ih (idx + 1) (acc + withdrawalAmount m a idx) (by omega) hstep (by omega)
            s10 hs10_run hs10_pc hs10_mem hs10_sp
            (by rw [hs10_regs, hs9_other 0#5 (by decide) (by decide) (by decide) (by decide), hx0])
            (by rw [hs10_regs, hs9_other 1#5 (by decide) (by decide) (by decide) (by decide), hx1])
            (by rw [hs10_regs, hs9_other 2#5 (by decide) (by decide) (by decide) (by decide), hx2])
            (by rw [hs10_regs, hs9, hst8.2.2.2.2.2.2 _ (by decide), hs8, hst7.2.2.2.2.2.2 _ (by decide), hs7_x3])
            (by rw [hs10_regs, hs9, hst8.2.2.2.2.2.2 _ (by decide), hs8_x4])
            (by rw [hs10_regs, hs9_x5])
            (fun k hk1 hk2 => by
              dsimp only [argReg] at hsaved ⊢
              rw [hs10_regs, hs9_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))]
              exact hsaved k hk1 hk2)
            (by dsimp only [argReg] at hx18 ⊢; rw [hs10_regs, hs9_other _ (by decide) (by decide) (by decide) (by decide)]; exact hx18)
            (by dsimp only [argReg] at hx30 ⊢; rw [hs10_regs, hs9_other _ (by decide) (by decide) (by decide) (by decide)]; exact hx30)
        have hw9 := dwalk_step_nc_eq hs9_run hf9 rfl rfl hs10 hw_r
        have hw8 := dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw9
        have hw7 := dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 hw8
        have hw6 := dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 hw7
        have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw6
        have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
        have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
        have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
        have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
        have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
        simp only [withdrawalsLoopOutcome, hmatch, hstep, ↓reduceIte]
        refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by exact hr_out⟩
        · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hr_acc]
          simp [loop1Accesses, hmatch, hstep]
        · simp only [List.length_cons, hr_len, loop1Steps, hmatch, hstep, ↓reduceIte]; omega
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · rw [hev0]; exact ⟨rfl, rfl⟩
          · rw [hev1]; exact ⟨rfl, rfl⟩
          · rw [hev2]; exact ⟨rfl, rfl⟩
          · rw [hev3]; exact ⟨rfl, rfl⟩
          · rw [hev4]; exact ⟨rfl, rfl⟩
          · rw [hev5]; exact ⟨rfl, rfl⟩
          · rw [hev6]; exact ⟨rfl, rfl⟩
          · rw [hev7]; exact ⟨rfl, rfl⟩
          · rw [hev8]; exact ⟨rfl, rfl⟩
          · rw [hev9]; exact ⟨rfl, rfl⟩
          · exact hr_evs ev hrest
      · -- Overflow in loop 1
        have hc_t : s6.pstate.c = true := by rw [hs6_c, decide_eq_true (by omega)]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (tailOvBase a.preset + 0)) := by
          rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.1, ite_eq_left hc_t, hs6_pc]; exact pc_l1_bhs_ov e.base a.preset
        have hs7_mem : s7.mem = e.state.mem := by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.1, hs6_mem]
        have hs7_run : s7.status = .Running := by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.1]; exact hs6_run
        have hs7_sp : s7.sp = e.state.sp := by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.2.1]; exact hs6_sp
        have hs7_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
          fun k hk3 hk6 => by rw [hs7]; dsimp only [iL1BhsOv]; rw [hst6.2.2.2.2.2, hs6_other _ hk3 hk6]
        obtain ⟨f, tailEvs, hwT, hf_pc, hf_sp, hf_mem, hf_x0, hf_sav, hf_18, hT_acc, hT_len, hT_evs⟩ :=
          tail_ov_eval e m a himg hmk hlod s7 hs7_run hs7_pc hs7_mem hs7_sp
            (fun k hk1 hk2 => by
              dsimp only [argReg] at hsaved ⊢
              rw [hs7_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
                (gpr_preserved_ne hk1 hk2 _ (by decide))]
              exact hsaved k hk1 hk2)
            (by dsimp only [argReg] at hx18 ⊢; rw [hs7_other _ (by decide) (by decide)]; exact hx18)
            (by dsimp only [argReg] at hx30 ⊢; rw [hs7_other _ (by decide) (by decide)]; exact hx30)
        have hw6 := dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 hwT
        have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw6
        have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
        have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
        have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
        have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
        have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
        simp only [withdrawalsLoopOutcome, hmatch, hstep, ↓reduceIte]
        refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, hf_x0, hf_mem⟩
        · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hT_acc]
          simp [loop1Accesses, hmatch, hstep]
        · simp only [List.length_cons, hT_len, loop1Steps, hmatch, hstep, ↓reduceIte]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · rw [hev0]; exact ⟨rfl, rfl⟩
          · rw [hev1]; exact ⟨rfl, rfl⟩
          · rw [hev2]; exact ⟨rfl, rfl⟩
          · rw [hev3]; exact ⟨rfl, rfl⟩
          · rw [hev4]; exact ⟨rfl, rfl⟩
          · rw [hev5]; exact ⟨rfl, rfl⟩
          · rw [hev6]; exact ⟨rfl, rfl⟩
          · exact hT_evs ev hrest
    · -- No match in loop 1
      have hz_f : s3.pstate.z = false := by rw [hs3_z]; simp [hmatch]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 7)) := by
        rw [hs4, hst3.1, hz_f]; simp only [Bool.not_false, ite_true, hs3_pc]
        exact pc_l1_bne_next e.base a.preset
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_other : ∀ k, k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs4, hst3.2.2.2.2.2, hs3_regs, hs2_other _ hk]
      -- 7: add x4, x4, #0x28
      have hf7 : e.prog.fetchMem s4.mem s4.pc = some iL1AddPtr := by
        rw [himg, hs4_mem, hs4_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 7) (by decide)
      have hst7 := step_add_imm e.prog s4 4#5 4#5 (by decide) 0x028#12
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iL1AddPtr s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 8)) := by
        rw [hs5, hst7.1, hs4_pc]; exact pc_step e.base (loop1Base a.preset + 7)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst7.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst7.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst7.2.2.2.1]; exact hs4_sp
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a (idx + 1)) := by
        rw [hs5, hst7.2.2.2.2.2.1, hs4_other 4#5 (by decide), hx4]
        change addr (withdrawalAddr m a idx) + BitVec.ofNat 64 withdrawalMemBytes = addr (withdrawalAddr m a (idx + 1))
        have hwn : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
          unfold withdrawalAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [← BitVec.ofNat_add, hwn]
      have hs5_other : ∀ k, k ≠ 4#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk4 hk6 => by rw [hs5, hst7.2.2.2.2.2.2 _ hk4, hs4_other _ hk6]
      -- 8: sub x5, x5, #1
      have hf8 : e.prog.fetchMem s5.mem s5.pc = some iL1SubCnt := by
        rw [himg, hs5_mem, hs5_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 8) (by decide)
      have hst8 := step_sub_imm1 e.prog s5 5#5 5#5 (by decide)
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iL1SubCnt s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 9)) := by
        rw [hs6, hst8.1, hs5_pc]; exact pc_step e.base (loop1Base a.preset + 8)
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst8.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst8.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst8.2.2.2.1]; exact hs5_sp
      have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
        rw [hs6, hst8.2.2.2.2.2.1, hs5_other 5#5 (by decide) (by decide), hx5]
        rw [BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have hs6_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk5 hk4 hk6 => by rw [hs6, hst8.2.2.2.2.2.2 _ hk5, hs5_other _ hk4 hk6]
      -- 9: b loop1Base
      have hf9 : e.prog.fetchMem s6.mem s6.pc = some iL1LoopB := by
        rw [himg, hs6_mem, hs6_pc]; simpa [loop1Instr] using fetch_loop1 hloadp (j := 9) (by decide)
      have hst9 := step_b e.prog s6 0xffffffffffffffdc#64
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iL1LoopB s6 := ⟨_, rfl⟩
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 0)) := by
        rw [hs7, hst9.1, hs6_pc]; exact pc_l1_back e.base a.preset
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst9.2.1, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7, hst9.2.2.1]; exact hs6_run
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst9.2.2.2.1]; exact hs6_sp
      have hs7_regs : ∀ k, s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := fun k => by rw [hs7, hst9.2.2.2.2.2]
      have hev7 : e.mkEvent iL1AddPtr s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev8 : e.mkEvent iL1SubCnt s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev9 : e.mkEvent iL1LoopB s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ :=
        ih (idx + 1) acc (by omega) hacc_lt (by omega)
          s7 hs7_run hs7_pc hs7_mem hs7_sp
          (by rw [hs7_regs, hs6_other _ (by decide) (by decide) (by decide), hx0])
          (by rw [hs7_regs, hs6_other _ (by decide) (by decide) (by decide), hx1])
          (by rw [hs7_regs, hs6_other _ (by decide) (by decide) (by decide), hx2])
          (by rw [hs7_regs, hs6_other _ (by decide) (by decide) (by decide), hx3])
          (by rw [hs7_regs, hs6, hst8.2.2.2.2.2.2 _ (by decide), hs5_x4])
          (by rw [hs7_regs, hs6_x5])
          (fun k hk1 hk2 => by
            dsimp only [argReg] at hsaved ⊢
            rw [hs7_regs, hs6_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))]
            exact hsaved k hk1 hk2)
          (by dsimp only [argReg] at hx18 ⊢; rw [hs7_regs, hs6_other _ (by decide) (by decide) (by decide)]; exact hx18)
          (by dsimp only [argReg] at hx30 ⊢; rw [hs7_regs, hs6_other _ (by decide) (by decide) (by decide)]; exact hx30)
      have hw6 := dwalk_step_nc_eq hs6_run hf9 rfl rfl hs7 hw_r
      have hw5 := dwalk_step_nc_eq hs5_run hf8 rfl rfl hs6 hw6
      have hw4 := dwalk_step_nc_eq hs4_run hf7 rfl rfl hs5 hw5
      have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
      have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
      have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
      have hw0 := dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
      simp only [withdrawalsLoopOutcome, hmatch, ↓reduceIte]
      refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by exact hr_out⟩
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev7, hev8, hev9, hr_acc]
        simp [loop1Accesses, hmatch]
      · simp only [List.length_cons, hr_len, loop1Steps, hmatch, ↓reduceIte]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · rw [hev0]; exact ⟨rfl, rfl⟩
        · rw [hev1]; exact ⟨rfl, rfl⟩
        · rw [hev2]; exact ⟨rfl, rfl⟩
        · rw [hev3]; exact ⟨rfl, rfl⟩
        · rw [hev7]; exact ⟨rfl, rfl⟩
        · rw [hev8]; exact ⟨rfl, rfl⟩
        · rw [hev9]; exact ⟨rfl, rfl⟩
        · exact hr_evs ev hrest

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
        (spec.readable m a) (spec.writable m a) e m)
    (hvm : VariantMatch e a.preset) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      Returned e f := by
  obtain ⟨v, hv, hpv, himg_v, htb_v, hmk_v, hv_entry⟩ := hvm
  have hvar_eq : variantWords v = presetWords a.preset := variantWords_eq_presetWords hv hpv
  have himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    rw [himg_v, hvar_eq]
  have htb : e.textBytes = 4 * (presetWords a.preset).size := by
    rw [htb_v, hvar_eq]
  have hmk : e.mkEvent = mkEv := hmk_v
  have hlod : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← himg]; exact hadm.loaded
  obtain ⟨_, hfit_st, _, _, hpart_fit, _, hfit_bi, _, hfit_out, _, _, _⟩ := hent
  have hm_all : ∀ p, e.state.mem.read8 p = m p := hadm.memory
  have hcanR_st : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inl hp)
  have hcanR_wdr : ∀ p, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p →
      e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inr (Or.inl hp))
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_within e.state.mem a.out (fun p hp => hadm.writePerm p hp) hfit_out
      (fun j hj => by rw [← addr_add_nat _ j (by unfold Fits at hfit_out; omega)]; exact within_of_add hfit_out hj)
  have hdataApart : ∀ p, spec.writable m a p → ¬image e p := fun p hp him =>
    hadm.dataApart p hp (by simpa [image, htb] using him)
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have hr := hadm.argRegs 0 (by dsimp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList]; decide)
    simpa [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, argReg] using hr
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    have hr := hadm.argRegs 1 (by dsimp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList]; decide)
    simpa [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, argReg] using hr
  have hx2_0 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have hr := hadm.argRegs 2 (by dsimp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList]; decide)
    simpa [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, argReg] using hr
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hv_entry]
  have hea_bi : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.builderIndex := by
    rw [hx1_0, BitVec.add_zero]
  have hcanR_bi : e.state.mem.canRead (addr a.builderIndex) 8 = true :=
    canRead8_of_within e.state.mem a.builderIndex 8 (fun p hp => hadm.readPerm p (Or.inr (Or.inr hp)))
      a.builderIndex hfit_bi (fun j hj => by rw [← addr_add_nat _ j (by unfold Fits at hfit_bi; omega)]; exact within_of_add hfit_bi hj)
  have hread_bi : e.state.mem.read64 (addr a.builderIndex) = BitVec.ofNat 64 (builderIndexVal m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
    unfold builderIndexVal; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
  have hfit_off : Fits (a.state + builderPendingWithdrawalsOffset a.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := state_off_fits a.preset; omega
  have hcanR_off : e.state.mem.canRead (addr (a.state + builderPendingWithdrawalsOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset)
      (fun p hp => hadm.readPerm p (Or.inl hp)) _ hfit_off
      (within_state_field a hfit_st _ (state_off_fits a.preset))
  have hread_off : e.state.mem.read64 (addr (a.state + builderPendingWithdrawalsOffset a.preset)) =
      BitVec.ofNat 64 (partOffset m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
    unfold partOffset; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
  have hfit_cnt : Fits (a.state + builderPendingWithdrawalsCountOffset a.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := state_cnt_fits a.preset; omega
  have hcanR_cnt : e.state.mem.canRead (addr (a.state + builderPendingWithdrawalsCountOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset)
      (fun p hp => hadm.readPerm p (Or.inl hp)) _ hfit_cnt
      (within_state_field a hfit_st _ (state_cnt_fits a.preset))
  have hread_cnt : e.state.mem.read64 (addr (a.state + builderPendingWithdrawalsCountOffset a.preset)) =
      BitVec.ofNat 64 (partCount m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hm_all _, BitVec.toNat_ofNat]
    unfold partCount; rw [Nat.mod_eq_of_lt (u64At_lt m _)]
  have hpc_lt : partCount m a < 2 ^ 64 := u64At_lt m _
  -- Helper lemmas for `writes` / `reads` guarantees
  have hreads_acc : ∀ accd ∈ expectedAccesses m a,
      (accd.write = true → ∀ p ∈ accd.addresses, spec.writable m a p) ∧
      (accd.write = false → ∀ p ∈ accd.addresses, spec.readable m a p) := by
    intro accd hmem
    dsimp only [expectedAccesses] at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hpre_l1 | htail
    · rw [List.mem_append] at hpre_l1
      rcases hpre_l1 with hpre | hl1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
        rcases hpre with rfl | rfl | rfl
        · refine ⟨fun hw => by simp at hw, fun _ p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (within_of_add hfit_bi hj))
        · refine ⟨fun hw => by simp at hw, fun _ p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' : Fits (a.state + builderPendingWithdrawalsOffset a.preset) 8 := by
            unfold Fits at hfit_st ⊢; have := state_off_fits a.preset; omega
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact Or.inl (within_state_field a hfit_st _ (state_off_fits a.preset) j hj)
        · refine ⟨fun hw => by simp at hw, fun _ p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          have hfit' : Fits (a.state + builderPendingWithdrawalsCountOffset a.preset) 8 := by
            unfold Fits at hfit_st ⊢; have := state_cnt_fits a.preset; omega
          rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
          exact Or.inl (within_state_field a hfit_st _ (state_cnt_fits a.preset) j hj)
      · refine ⟨fun hw => by have := loop1Accesses_writes_empty m a (partCount m a) 0 0 accd hl1; rw [this] at hw; simp at hw,
          fun _ p hp => Or.inr (Or.inl (loop1Accesses_reads_subset m a (partCount m a) 0 0 accd (Nat.zero_add _) hpart_fit hl1 p hp))⟩
    · cases hL1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
      | none => rw [hL1] at htail; simp at htail
      | some acc1 =>
        rw [hL1] at htail; dsimp only at htail
        rw [List.mem_append] at htail
        rcases htail with hl2 | hout
        · have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
          have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc
          refine ⟨fun hw => by have := loop2Accesses_writes_empty m a (paymentsCount a.preset - 1) acc1 0 accd hl2; rw [this] at hw; simp at hw,
            fun _ p hp => Or.inl (loop2Accesses_reads_subset m a (paymentsCount a.preset - 1) acc1 0 accd (by omega) hfit_st hl2 p hp)⟩
        · cases hL2 : paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
          | none => rw [hL2] at hout; simp at hout
          | some _ =>
            rw [hL2] at hout; simp only [List.mem_singleton] at hout
            subst hout
            refine ⟨fun _ p hp => ?_, fun hr => by simp at hr⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_of_add hfit_out hj
  have hmain_walk : ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      match twoPhaseOutcome m a with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = e.state.mem := by
    cases hp : a.preset
    · -- Mainnet prologue (9 instructions)
      have himg' : e.prog = Arm64.Program.ofWords e.base (presetWords .mainnet).toList := hp ▸ himg
      -- 0: ldr x1, [x1]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrBIdx := by
        rw [hpc0, fetch_at e .mainnet e.state.mem himg' hadm.loaded 0 (by decide)]; dsimp only [presetWords]; exact dec_m0
      have hst0 := step_ldr_off e.prog e.state 1#5 1#5 (by decide) 0#64 _ hea_bi hcanR_bi
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrBIdx e.state := ⟨_, rfl⟩
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1, hst0.1, hpc0]; exact pc_step e.base 0
      have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1]
      have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hadm.running
      have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]
      have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hs1, hst0.2.2.2.2.2.1, hread_bi]
      have hs1_other : ∀ k, k ≠ 1#5 → s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk => by
        rw [hs1, hst0.2.2.2.2.2.2 _ hk]
      -- 1: mov x3, #0
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some iMovZeroAcc := by
        rw [hs1_mem, hs1_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 1 (by decide)]; dsimp only [presetWords]; exact dec_m1
      have hst1 := step_movz e.prog s1 3#5 (by decide) 0#16
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iMovZeroAcc s1 := ⟨_, rfl⟩
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
      have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
      have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
      have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 := by rw [hs2, hst1.2.2.2.2.2.1]; rfl
      have hs2_other : ∀ k, k ≠ 3#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k hk => by
        rw [hs2, hst1.2.2.2.2.2.2 _ hk]
      -- 2: mov x16, #0xd710
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some imMovzOff := by
        rw [hs2_mem, hs2_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 2 (by decide)]; dsimp only [presetWords]; exact dec_m2
      have hst2 := step_movz e.prog s2 16#5 (by decide) 0xd710#16
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovzOff s2 := ⟨_, rfl⟩
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3, hst2.1, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_x16 : s3.readReg64 (.gpr 16#5) = (0xd710#16 : BitVec 16).setWidth 64 := by
        rw [hs3, hst2.2.2.2.2.2.1]
      have hs3_other : ∀ k, k ≠ 16#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk => by
        rw [hs3, hst2.2.2.2.2.2.2 _ hk]
      -- 3: movk x16, #0x29, lsl #16
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some imMovk29 := by
        rw [hs3_mem, hs3_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 3 (by decide)]; dsimp only [presetWords]; exact dec_m3
      have hst3 := step_movk16 e.prog s3 16#5 (by decide) 0x0029#16
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovk29 s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4, hst3.1, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_x16 : s4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (builderPendingWithdrawalsOffset .mainnet) := by
        rw [hs4, hst3.2.2.2.2.2.1, hs3_x16]; decide
      have hs4_other : ∀ k, k ≠ 16#5 → s4.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk => by
        rw [hs4, hst3.2.2.2.2.2.2 _ hk, hs3_other _ hk]
      -- 4: ldr x4, [x0, x16]
      have hea_off : s4.readReg64 (.gpr 0#5) + s4.readReg64 (.gpr 16#5) =
          addr (a.state + builderPendingWithdrawalsOffset .mainnet) := by
        rw [hs4_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0, hs4_x16]
        rw [← BitVec.ofNat_add]
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some imLdrOff := by
        rw [hs4_mem, hs4_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 4 (by decide)]; dsimp only [presetWords]; exact dec_m4
      have hst4 := step_ldr_reg e.prog s4 4#5 0#5 16#5 (by decide) _ hea_off (by rw [hs4_mem, ← hp]; exact hcanR_off)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imLdrOff s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5, hst4.1, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (partOffset m a) := by
        rw [hs5, hst4.2.2.2.2.2.1, hs4_mem, ← hp]; exact hread_off
      have hs5_other : ∀ k, k ≠ 4#5 → k ≠ 16#5 → s5.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk4 hk16 => by
        rw [hs5, hst4.2.2.2.2.2.2 _ hk4, hs4_other _ hk16]
      -- 5: mov x16, #0xd718
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovzCnt := by
        rw [hs5_mem, hs5_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 5 (by decide)]; dsimp only [presetWords]; exact dec_m5
      have hst5 := step_movz e.prog s5 16#5 (by decide) 0xd718#16
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovzCnt s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6, hst5.1, hs5_pc]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
      have hs6_x16 : s6.readReg64 (.gpr 16#5) = (0xd718#16 : BitVec 16).setWidth 64 := by
        rw [hs6, hst5.2.2.2.2.2.1]
      have hs6_other : ∀ k, k ≠ 16#5 → s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k hk => by
        rw [hs6, hst5.2.2.2.2.2.2 _ hk]
      -- 6: movk x16, #0x29, lsl #16
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some imMovk29 := by
        rw [hs6_mem, hs6_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 6 (by decide)]; dsimp only [presetWords]; exact dec_m6
      have hst6 := step_movk16 e.prog s6 16#5 (by decide) 0x0029#16
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imMovk29 s6 := ⟨_, rfl⟩
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7, hst6.1, hs6_pc]; exact pc_step e.base 6
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst6.2.1, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
      have hs7_x16 : s7.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset .mainnet) := by
        rw [hs7, hst6.2.2.2.2.2.1, hs6_x16]; decide
      have hs7_other : ∀ k, k ≠ 16#5 → s7.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k hk => by
        rw [hs7, hst6.2.2.2.2.2.2 _ hk, hs6_other _ hk]
      -- 7: ldr x5, [x0, x16]
      have hea_cnt : s7.readReg64 (.gpr 0#5) + s7.readReg64 (.gpr 16#5) =
          addr (a.state + builderPendingWithdrawalsCountOffset .mainnet) := by
        rw [hs7_other 0#5 (by decide), hs5_other 0#5 (by decide) (by decide), hs2_other 0#5 (by decide),
          hs1_other 0#5 (by decide), hx0_0, hs7_x16, ← BitVec.ofNat_add]
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some imLdrCnt := by
        rw [hs7_mem, hs7_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 7 (by decide)]; dsimp only [presetWords]; exact dec_m7
      have hst7 := step_ldr_reg e.prog s7 5#5 0#5 16#5 (by decide) _ hea_cnt (by rw [hs7_mem, ← hp]; exact hcanR_cnt)
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst imLdrCnt s7 := ⟨_, rfl⟩
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8, hst7.1, hs7_pc]; exact pc_step e.base 7
      have hs8_mem : s8.mem = e.state.mem := by rw [hs8, hst7.2.1, hs7_mem]
      have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
      have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (partCount m a) := by
        rw [hs8, hst7.2.2.2.2.2.1, hs7_mem, ← hp]; exact hread_cnt
      have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 16#5 → s8.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k hk5 hk16 => by
        rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk16]
      -- 8: add x4, x0, x4
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iAddWdrBase := by
        rw [hs8_mem, hs8_pc, fetch_at e .mainnet e.state.mem himg' hadm.loaded 8 (by decide)]; dsimp only [presetWords]; exact dec_m8
      have hst8 := step_add_shift e.prog s8 4#5 0#5 4#5 (by decide)
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iAddWdrBase s8 := ⟨_, rfl⟩
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 0)) := by
        rw [hs9, hst8.1, hs8_pc, hp]; exact pc_step e.base 8
      have hs9_mem : s9.mem = e.state.mem := by rw [hs9, hst8.2.1, hs8_mem]
      have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
      have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a 0) := by
        rw [hs9, hst8.2.2.2.2.2.1, hs8_other 0#5 (by decide) (by decide), hs5_other 0#5 (by decide) (by decide),
          hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0,
          hs8_other 4#5 (by decide) (by decide), hs5_x4]
        unfold withdrawalAddr; rw [Nat.mul_zero, Nat.add_zero, ← BitVec.ofNat_add]
      have hs9_other : ∀ k, k ≠ 4#5 → k ≠ 5#5 → k ≠ 16#5 → s9.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k hk4 hk5 hk16 => by
        rw [hs9, hst8.2.2.2.2.2.2 _ hk4, hs8_other _ hk5 hk16]
      have hev0 : e.mkEvent iLdrBIdx e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr a.builderIndex, 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [evalAddrMode, hea_bi]
      have hev1 : e.mkEvent iMovZeroAcc s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent imMovzOff s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
      have hev3 : e.mkEvent imMovk29 s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev4 : e.mkEvent imLdrOff s4 =
          ⟨s4.pc, e.state.sp, [⟨false, addr (a.state + builderPendingWithdrawalsOffset .mainnet), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs4_sp, BitVec.shiftLeft_zero, hea_off]
      have hev5 : e.mkEvent imMovzCnt s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent imMovk29 s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      have hev7 : e.mkEvent imLdrCnt s7 =
          ⟨s7.pc, e.state.sp, [⟨false, addr (a.state + builderPendingWithdrawalsCountOffset .mainnet), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs7_sp, BitVec.shiftLeft_zero, hea_cnt]
      have hev8 : e.mkEvent iAddWdrBase s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
      obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ :=
        eval_loop1 e m a himg htb hmk hfit_st hpart_fit hfit_out hdataApart hm_all hcanR_st hcanR_wdr hcanW_out hadm.loaded
          (partCount m a) 0 0 (Nat.zero_add _) (by decide) hpc_lt
          s9 hs9_run hs9_pc hs9_mem hs9_sp
          (by rw [hs9_other 0#5 (by decide) (by decide) (by decide), hs5_other 0#5 (by decide) (by decide),
            hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0])
          (by rw [hs9_other 1#5 (by decide) (by decide) (by decide), hs5_other 1#5 (by decide) (by decide),
            hs2_other 1#5 (by decide), hs1_x1])
          (by rw [hs9_other 2#5 (by decide) (by decide) (by decide), hs5_other 2#5 (by decide) (by decide),
            hs2_other 2#5 (by decide), hs1_other 2#5 (by decide), hx2_0])
          (by rw [hs9_other 3#5 (by decide) (by decide) (by decide), hs5_other 3#5 (by decide) (by decide), hs2_x3])
          hs9_x4
          (by rw [hs9, hst8.2.2.2.2.2.2 _ (by decide), hs8_x5])
          (fun k hk1 hk2 => by
            dsimp only [argReg]
            rw [hs9_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))]
            rw [hs5_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))]
            rw [hs2_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))]
            rw [hs1_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))])
          (by dsimp only [argReg]; rw [hs9_other _ (by decide) (by decide) (by decide), hs5_other _ (by decide) (by decide),
            hs2_other _ (by decide), hs1_other _ (by decide)])
          (by dsimp only [argReg]; rw [hs9_other _ (by decide) (by decide) (by decide), hs5_other _ (by decide) (by decide),
            hs2_other _ (by decide), hs1_other _ (by decide)])
      rw [hp] at hr_acc hr_len hr_out
      have hw8 := dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw_r
      have hw7 := dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 hw8
      have hw6 := dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 hw7
      have hw5 := dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw6
      have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw5
      have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
      have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
      have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
      have hw0 := dwalk_step_nc_eq hadm.running hf0 rfl rfl hs1 hw1
      refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by
        unfold twoPhaseOutcome; rw [hp]
        cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
        | none => rw [h1] at hr_out; exact hr_out
        | some acc1 =>
          rw [h1] at hr_out; dsimp only at hr_out ⊢
          cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount .mainnet) <;>
            rw [h2] at hr_out <;> exact hr_out⟩
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hr_acc]
        simp only [expectedAccesses, hp, List.cons_append, List.nil_append]
        first
        | done
        | (cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
           | none => rfl
           | some acc1 =>
             dsimp only
             cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount .mainnet) <;> rfl)
      · simp only [List.length_cons, hr_len, expectedSteps, hp, proSteps]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · rw [hev0]; exact ⟨rfl, rfl⟩
        · rw [hev1]; exact ⟨rfl, rfl⟩
        · rw [hev2]; exact ⟨rfl, rfl⟩
        · rw [hev3]; exact ⟨rfl, rfl⟩
        · rw [hev4]; exact ⟨rfl, rfl⟩
        · rw [hev5]; exact ⟨rfl, rfl⟩
        · rw [hev6]; exact ⟨rfl, rfl⟩
        · rw [hev7]; exact ⟨rfl, rfl⟩
        · rw [hev8]; exact ⟨rfl, rfl⟩
        · exact hr_evs ev hrest
    · -- Minimal prologue (5 instructions)
      have himg' : e.prog = Arm64.Program.ofWords e.base (presetWords .minimal).toList := hp ▸ himg
      -- 0: ldr x1, [x1]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrBIdx := by
        rw [hpc0, fetch_at e .minimal e.state.mem himg' hadm.loaded 0 (by decide)]; dsimp only [presetWords]; exact dec_n0
      have hst0 := step_ldr_off e.prog e.state 1#5 1#5 (by decide) 0#64 _ hea_bi hcanR_bi
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrBIdx e.state := ⟨_, rfl⟩
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1, hst0.1, hpc0]; exact pc_step e.base 0
      have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1]
      have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hadm.running
      have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]
      have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hs1, hst0.2.2.2.2.2.1, hread_bi]
      have hs1_other : ∀ k, k ≠ 1#5 → s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk => by
        rw [hs1, hst0.2.2.2.2.2.2 _ hk]
      -- 1: mov x3, #0
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some iMovZeroAcc := by
        rw [hs1_mem, hs1_pc, fetch_at e .minimal e.state.mem himg' hadm.loaded 1 (by decide)]; dsimp only [presetWords]; exact dec_n1
      have hst1 := step_movz e.prog s1 3#5 (by decide) 0#16
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iMovZeroAcc s1 := ⟨_, rfl⟩
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2, hst1.1, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
      have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
      have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
      have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 := by rw [hs2, hst1.2.2.2.2.2.1]; rfl
      have hs2_other : ∀ k, k ≠ 3#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k hk => by
        rw [hs2, hst1.2.2.2.2.2.2 _ hk]
      -- 2: ldr x4, [x0, #0x2d18]
      have hea_off : s2.readReg64 (.gpr 0#5) + 0x2d18#64 =
          addr (a.state + builderPendingWithdrawalsOffset .minimal) := by
        rw [hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0]
        unfold builderPendingWithdrawalsOffset; rw [← BitVec.ofNat_add]
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some inLdrOff := by
        rw [hs2_mem, hs2_pc, fetch_at e .minimal e.state.mem himg' hadm.loaded 2 (by decide)]; dsimp only [presetWords]; exact dec_n2
      have hst2 := step_ldr_off e.prog s2 4#5 0#5 (by decide) 0x2d18#64 _ hea_off (by rw [hs2_mem, ← hp]; exact hcanR_off)
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst inLdrOff s2 := ⟨_, rfl⟩
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3, hst2.1, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (partOffset m a) := by
        rw [hs3, hst2.2.2.2.2.2.1, hs2_mem, ← hp]; exact hread_off
      have hs3_other : ∀ k, k ≠ 4#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk => by
        rw [hs3, hst2.2.2.2.2.2.2 _ hk]
      -- 3: ldr x5, [x0, #0x2d20]
      have hea_cnt : s3.readReg64 (.gpr 0#5) + 0x2d20#64 =
          addr (a.state + builderPendingWithdrawalsCountOffset .minimal) := by
        rw [hs3_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0]
        unfold builderPendingWithdrawalsCountOffset builderPendingWithdrawalsOffset; rw [← BitVec.ofNat_add]
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some inLdrCnt := by
        rw [hs3_mem, hs3_pc, fetch_at e .minimal e.state.mem himg' hadm.loaded 3 (by decide)]; dsimp only [presetWords]; exact dec_n3
      have hst3 := step_ldr_off e.prog s3 5#5 0#5 (by decide) 0x2d20#64 _ hea_cnt (by rw [hs3_mem, ← hp]; exact hcanR_cnt)
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst inLdrCnt s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4, hst3.1, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (partCount m a) := by
        rw [hs4, hst3.2.2.2.2.2.1, hs3_mem, ← hp]; exact hread_cnt
      have hs4_other : ∀ k, k ≠ 5#5 → s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := fun k hk => by
        rw [hs4, hst3.2.2.2.2.2.2 _ hk]
      -- 4: add x4, x0, x4
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddWdrBase := by
        rw [hs4_mem, hs4_pc, fetch_at e .minimal e.state.mem himg' hadm.loaded 4 (by decide)]; dsimp only [presetWords]; exact dec_n4
      have hst4 := step_add_shift e.prog s4 4#5 0#5 4#5 (by decide)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddWdrBase s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loop1Base a.preset + 0)) := by
        rw [hs5, hst4.1, hs4_pc, hp]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (withdrawalAddr m a 0) := by
        rw [hs5, hst4.2.2.2.2.2.1, hs4_other 0#5 (by decide), hs3_other 0#5 (by decide),
          hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0,
          hs4_other 4#5 (by decide), hs3_x4]
        unfold withdrawalAddr; rw [Nat.mul_zero, Nat.add_zero, ← BitVec.ofNat_add]
      have hs5_other : ∀ k, k ≠ 4#5 → k ≠ 5#5 → s5.readReg64 (.gpr k) = s3.readReg64 (.gpr k) :=
        fun k hk4 hk5 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk4, hs4_other _ hk5]
      have hev0 : e.mkEvent iLdrBIdx e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr a.builderIndex, 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [evalAddrMode, hea_bi]
      have hev1 : e.mkEvent iMovZeroAcc s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent inLdrOff s2 =
          ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + builderPendingWithdrawalsOffset .minimal), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp, evalAddrMode, hea_off]
      have hev3 : e.mkEvent inLdrCnt s3 =
          ⟨s3.pc, e.state.sp, [⟨false, addr (a.state + builderPendingWithdrawalsCountOffset .minimal), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp, evalAddrMode, hea_cnt]
      have hev4 : e.mkEvent iAddWdrBase s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      obtain ⟨f, restEvs, hw_r, hf_pc, hf_sp, hf_sav, hf_18, hr_acc, hr_len, hr_evs, hr_out⟩ :=
        eval_loop1 e m a himg htb hmk hfit_st hpart_fit hfit_out hdataApart hm_all hcanR_st hcanR_wdr hcanW_out hadm.loaded
          (partCount m a) 0 0 (Nat.zero_add _) (by decide) hpc_lt
          s5 hs5_run hs5_pc hs5_mem hs5_sp
          (by rw [hs5_other 0#5 (by decide) (by decide), hs3_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0_0])
          (by rw [hs5_other 1#5 (by decide) (by decide), hs3_other 1#5 (by decide), hs2_other 1#5 (by decide), hs1_x1])
          (by rw [hs5_other 2#5 (by decide) (by decide), hs3_other 2#5 (by decide), hs2_other 2#5 (by decide), hs1_other 2#5 (by decide), hx2_0])
          (by rw [hs5_other 3#5 (by decide) (by decide), hs3_other 3#5 (by decide), hs2_x3])
          hs5_x4
          (by rw [hs5, hst4.2.2.2.2.2.2 _ (by decide), hs4_x5])
          (fun k hk1 hk2 => by
            dsimp only [argReg]
            rw [hs5_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))
              (gpr_preserved_ne hk1 hk2 _ (by decide))]
            rw [hs3_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))]
            rw [hs2_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))]
            rw [hs1_other _ (gpr_preserved_ne hk1 hk2 _ (by decide))])
          (by dsimp only [argReg]; rw [hs5_other _ (by decide) (by decide), hs3_other _ (by decide), hs2_other _ (by decide), hs1_other _ (by decide)])
          (by dsimp only [argReg]; rw [hs5_other _ (by decide) (by decide), hs3_other _ (by decide), hs2_other _ (by decide), hs1_other _ (by decide)])
      rw [hp] at hr_acc hr_len hr_out
      have hw4 := dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 hw_r
      have hw3 := dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw4
      have hw2 := dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw3
      have hw1 := dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
      have hw0 := dwalk_step_nc_eq hadm.running hf0 rfl rfl hs1 hw1
      refine ⟨f, _, hw0, hf_pc, hf_sp, hf_sav, hf_18, ?_, ?_, ?_, by
        unfold twoPhaseOutcome; rw [hp]
        cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
        | none => rw [h1] at hr_out; exact hr_out
        | some acc1 =>
          rw [h1] at hr_out; dsimp only at hr_out ⊢
          cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount .minimal) <;>
            rw [h2] at hr_out <;> exact hr_out⟩
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hr_acc]
        simp only [expectedAccesses, hp, List.cons_append, List.nil_append]
        first
        | done
        | (cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
           | none => rfl
           | some acc1 =>
             dsimp only
             cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount .minimal) <;> rfl)
      · simp only [List.length_cons, hr_len, expectedSteps, hp, proSteps]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hrest
        · rw [hev0]; exact ⟨rfl, rfl⟩
        · rw [hev1]; exact ⟨rfl, rfl⟩
        · rw [hev2]; exact ⟨rfl, rfl⟩
        · rw [hev3]; exact ⟨rfl, rfl⟩
        · rw [hev4]; exact ⟨rfl, rfl⟩
        · exact hr_evs ev hrest
  obtain ⟨f, evs, hwalk, hf_pc, hf_sp, hf_sav, hf_18, hevs_acc, hevs_len, hevs_all, hout⟩ := hmain_walk
  have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs fun ev hev => (hevs_all ev hev).2
  have hstack : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs fun ev hev => (hevs_all ev hev).1
  cases htwo : twoPhaseOutcome m a with
  | none =>
    rw [htwo] at hout; dsimp only at hout
    obtain ⟨hf_x0, hf_mem⟩ := hout
    have hst : (project e f evs).status = Status.INVALID_OVERFLOW := by
      simp only [project, Status.INVALID_OVERFLOW]; rw [hf_x0]; rfl
    have hres : spec.result m a (project e f evs).status (project e f evs).after := by
      change GetPendingBalanceToWithdrawForBuilder.result m a _ _
      rw [result_eq_twoPhaseOutcome, htwo]
      refine ⟨hst, fun j _ => ?_⟩
      change f.mem.read8 (addr (a.out + j)) = m (addr (a.out + j))
      rw [hf_mem, hm_all]
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hres
        writes := fun p hp => by
          simp only [project, dataBytes, hevs_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
          exact Or.inl ((hreads_acc da hda_mem).1 hda_w p hp_da)
        reads := fun p hp => by
          simp only [project, dataBytes, hevs_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
          have hf_w : da.write = false := by cases hdw : da.write <;> simp [hdw] at hda_w ⊢
          exact Or.inl ((hreads_acc da hda_mem).2 hf_w p hp_da)
        unchanged := fun p _ _ _ => by change f.mem.read8 p = m p; rw [hf_mem, hm_all p]
        rollback := fun _ p _ => by change f.mem.read8 p = m p; rw [hf_mem, hm_all p]
        noFailedEffects := fun _ => by simp [project]
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetPendingBalanceToWithdrawForBuilder.spec]
        stack := by simp [project, hstack, spec, GetPendingBalanceToWithdrawForBuilder.spec]
        steps := by rw [project_steps, hevs_len]; exact expectedSteps_bound m a }
    exact ⟨f, evs, hwalk, hguar, hevs_acc, hevs_len, hevs_all, hf_pc, hf_sp, hf_sav, hf_18⟩
  | some total =>
    rw [htwo] at hout; dsimp only at hout
    obtain ⟨htotal_lt, hf_x0, hf_mem⟩ := hout
    have hst : (project e f evs).status = Status.OK := by
      simp only [project, Status.OK]; rw [hf_x0]; rfl
    have hres : spec.result m a (project e f evs).status (project e f evs).after := by
      change GetPendingBalanceToWithdrawForBuilder.result m a _ _
      rw [result_eq_twoPhaseOutcome, htwo]
      refine ⟨hst, htotal_lt, ?_⟩
      change u64At (fun p => f.mem.read8 p) a.out = total
      rw [hf_mem, readLE_write64 e.state.mem a.out (BitVec.ofNat 64 total) hfit_out,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotal_lt]
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hres
        writes := fun p hp => by
          simp only [project, dataBytes, hevs_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
          exact Or.inl ((hreads_acc da hda_mem).1 hda_w p hp_da)
        reads := fun p hp => by
          simp only [project, dataBytes, hevs_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
          have hf_w : da.write = false := by cases hdw : da.write <;> simp [hdw] at hda_w ⊢
          exact Or.inl ((hreads_acc da hda_mem).2 hf_w p hp_da)
        unchanged := fun p hnw _ _ => by
          change f.mem.read8 p = m p
          rw [hf_mem, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hm_all p]
        rollback := fun hnz _ _ => absurd hst hnz
        noFailedEffects := fun hnz => absurd hst hnz
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetPendingBalanceToWithdrawForBuilder.spec]
        stack := by simp [project, hstack, spec, GetPendingBalanceToWithdrawForBuilder.spec]
        steps := by rw [project_steps, hevs_len]; exact expectedSteps_bound m a }
    exact ⟨f, evs, hwalk, hguar, hevs_acc, hevs_len, hevs_all, hf_pc, hf_sp, hf_sav, hf_18⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hwalk, hguar, _, _, _, hret⟩ := eval_fn e m a hent hadm hvm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

/-! ### PublicTrace & NonVacuity -/

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {base : Nat}
    (_hfit : Fits base 8) (h : ∀ j, j < 8 → m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    u64At m₁ base = u64At m₂ base := by
  have hrec : ∀ w off, off + w ≤ 8 → readLE m₁ (base + off) w = readLE m₂ (base + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw
      simp only [readLE]
      have h1 : m₁ (addr (base + off)) = m₂ (addr (base + off)) := h off (by omega)
      have hb : byteAt m₁ (base + off) = byteAt m₂ (base + off) := by simp [byteAt, h1]
      have ih' := ih (off + 1) (by omega)
      rw [← Nat.add_assoc] at ih'
      rw [hb, ih']
  simpa [u64At] using hrec 8 0 (by omega)

private theorem pub_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    builderIndexVal m₁ a = builderIndexVal m₂ a ∧
    partOffset m₁ a = partOffset m₂ a ∧
    partCount m₁ a = partCount m₂ a ∧
    (∀ i < partCount m₁ a,
      withdrawalBuilderIndex m₁ a i = withdrawalBuilderIndex m₂ a i ∧
      withdrawalAmount m₁ a i = withdrawalAmount m₂ a i) ∧
    (∀ i < paymentsCount a.preset,
      paymentBuilderIndex m₁ a i = paymentBuilderIndex m₂ a i ∧
      paymentAmount m₁ a i = paymentAmount m₂ a i) := by
  obtain ⟨_, hsfit, _, _, hpart_fit, _, hbidx_fit, _, _, _, _, _⟩ := hent1
  have hbi : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree hbidx_fit
    intro j hj
    have hadd := addr_add_nat a.builderIndex j (by unfold Fits at hbidx_fit; omega)
    exact hnonsec _ (Or.inr (Or.inr (by rw [← hadd]; exact within_of_add hbidx_fit hj))) (by dsimp [spec]; exact not_false)
  have hpo : partOffset m₁ a = partOffset m₂ a := by
    apply u64At_eq_of_agree (by unfold Fits at hsfit ⊢; have := state_off_fits a.preset; omega)
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field a hsfit _ (state_off_fits a.preset) j hj)) (by dsimp [spec]; exact not_false)
  have hpc : partCount m₁ a = partCount m₂ a := by
    apply u64At_eq_of_agree (by unfold Fits at hsfit ⊢; have := state_cnt_fits a.preset; omega)
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field a hsfit _ (state_cnt_fits a.preset) j hj)) (by dsimp [spec]; exact not_false)
  refine ⟨hbi, hpo, hpc, ?_, ?_⟩
  · intro i hi
    have haddr : withdrawalAddr m₁ a i = withdrawalAddr m₂ a i := by simp only [withdrawalAddr, hpo]
    refine ⟨?_, ?_⟩
    · rw [withdrawalBuilderIndex, withdrawalBuilderIndex, ← haddr]
      apply u64At_eq_of_agree (fits_withdrawal_field m₁ a hpart_fit hi (by decide))
      intro j hj
      exact hnonsec _ (Or.inr (Or.inl (within_withdrawal_field m₁ a hpart_fit hi _ (by decide) j hj)))
        (by dsimp [spec]; exact not_false)
    · rw [withdrawalAmount, withdrawalAmount, ← haddr]
      apply u64At_eq_of_agree (fits_withdrawal_field m₁ a hpart_fit hi (by decide))
      intro j hj
      exact hnonsec _ (Or.inr (Or.inl (within_withdrawal_field m₁ a hpart_fit hi _ (by decide) j hj)))
        (by dsimp [spec]; exact not_false)
  · intro i hi
    refine ⟨?_, ?_⟩
    · apply u64At_eq_of_agree (fits_payment_field a hsfit hi (by decide))
      intro j hj
      exact hnonsec _ (Or.inl (within_payment_field a hsfit hi _ (by decide) j hj)) (by dsimp [spec]; exact not_false)
    · apply u64At_eq_of_agree (fits_payment_field a hsfit hi (by decide))
      intro j hj
      exact hnonsec _ (Or.inl (within_payment_field a hsfit hi _ (by decide) j hj)) (by dsimp [spec]; exact not_false)

private theorem loop1_pub_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hvi : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hpo : partOffset m₁ a = partOffset m₂ a)
    (hitems : ∀ i < partCount m₁ a,
      withdrawalBuilderIndex m₁ a i = withdrawalBuilderIndex m₂ a i ∧
      withdrawalAmount m₁ a i = withdrawalAmount m₂ a i) :
    ∀ rem acc idx, idx + rem = partCount m₁ a →
      withdrawalsLoopOutcome m₁ a acc idx rem = withdrawalsLoopOutcome m₂ a acc idx rem ∧
      loop1Steps m₁ a acc idx rem = loop1Steps m₂ a acc idx rem ∧
      loop1Accesses m₁ a acc idx rem = loop1Accesses m₂ a acc idx rem
  | 0, acc, idx, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, acc, idx, hsum => by
    have hidx : idx < partCount m₁ a := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    have hwa : withdrawalAddr m₁ a idx = withdrawalAddr m₂ a idx := by simp only [withdrawalAddr, hpo]
    simp only [withdrawalsLoopOutcome, loop1Steps, loop1Accesses, hevi, hvi, heamt, hwa]
    by_cases hm : withdrawalBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hs : acc + withdrawalAmount m₂ a idx < 2 ^ 64
      · obtain ⟨ih1, ih2, ih3⟩ :=
          loop1_pub_eq hvi hpo hitems rem (acc + withdrawalAmount m₂ a idx) (idx + 1) (by omega)
        simp only [hs, ↓reduceIte, ih1, ih2, ih3, and_self]
      · simp [hs]
    · obtain ⟨ih1, ih2, ih3⟩ := loop1_pub_eq hvi hpo hitems rem acc (idx + 1) (by omega)
      simp only [hm, ↓reduceIte, ih1, ih2, ih3, and_self]

private theorem loop2_pub_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hvi : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hitems : ∀ i < paymentsCount a.preset,
      paymentBuilderIndex m₁ a i = paymentBuilderIndex m₂ a i ∧
      paymentAmount m₁ a i = paymentAmount m₂ a i) :
    ∀ rem' acc idx, idx + (rem' + 1) = paymentsCount a.preset →
      paymentsLoopOutcome m₁ a acc idx (rem' + 1) = paymentsLoopOutcome m₂ a acc idx (rem' + 1) ∧
      loop2Steps m₁ a acc idx rem' = loop2Steps m₂ a acc idx rem' ∧
      loop2Accesses m₁ a acc idx rem' = loop2Accesses m₂ a acc idx rem'
  | 0, acc, idx, hsum => by
    have hidx : idx < paymentsCount a.preset := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    rw [paymentsLoopOutcome_succ m₁, paymentsLoopOutcome_succ m₂]
    simp only [paymentsLoopOutcome, loop2Steps, loop2Accesses, hevi, hvi, heamt]
    exact ⟨trivial, trivial, trivial⟩
  | rem' + 1, acc, idx, hsum => by
    have hidx : idx < paymentsCount a.preset := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    rw [paymentsLoopOutcome_succ m₁, paymentsLoopOutcome_succ m₂]
    simp only [loop2Steps, loop2Accesses, hevi, hvi, heamt]
    by_cases hm : paymentBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hs : acc + paymentAmount m₂ a idx < 2 ^ 64
      · obtain ⟨ih1, ih2, ih3⟩ :=
          loop2_pub_eq hvi hitems rem' (acc + paymentAmount m₂ a idx) (idx + 1) (by omega)
        simp only [hs, ↓reduceIte, ih1, ih2, ih3, and_self]
      · simp [hs]
    · obtain ⟨ih1, ih2, ih3⟩ := loop2_pub_eq hvi hitems rem' acc (idx + 1) (by omega)
      simp only [hm, ↓reduceIte, ih1, ih2, ih3, and_self]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨_hfix1, hadm1⟩, hvm1⟩ ⟨⟨_hfix2, hadm2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f1', evs1', hw1', _, hacc1, hlen1, hevs1, _⟩ := eval_fn e₁ m₁ a hent1 hadm1 hvm1
  obtain ⟨f2', evs2', hw2', _, hacc2, hlen2, hevs2, _⟩ := eval_fn e₂ m₂ a hent2 hadm2 hvm2
  rcases hex1 with ⟨evs₁, hwalk₁, hproj₁⟩
  rcases hex2 with ⟨evs₂, hwalk₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1' hwalk₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2' hwalk₂
  obtain ⟨hvi, hpo, hpc, hwitems, hpitems⟩ := pub_readable_eq hent1 hnonsec
  obtain ⟨hlo1, hls1, hla1⟩ := loop1_pub_eq hvi hpo hwitems (partCount m₁ a) 0 0 (Nat.zero_add _)
  have hpc_ge : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc_ge
  have hacc_eq : expectedAccesses m₁ a = expectedAccesses m₂ a := by
    dsimp only [expectedAccesses]
    rw [hpc] at hlo1 hla1 ⊢
    rw [hlo1, hla1]
    cases hres1 : withdrawalsLoopOutcome m₂ a 0 0 (partCount m₂ a) with
    | none => rfl
    | some acc1 =>
      dsimp only
      obtain ⟨hlo2, _, hla2⟩ := loop2_pub_eq hvi hpitems (paymentsCount a.preset - 1) acc1 0 (by omega)
      rw [hpc_eq] at hlo2
      rw [hlo2, hla2]
  have hlen_eq : expectedSteps m₁ a = expectedSteps m₂ a := by
    dsimp only [expectedSteps]
    rw [hpc] at hlo1 hls1 ⊢
    rw [hlo1, hls1]
    cases hres1 : withdrawalsLoopOutcome m₂ a 0 0 (partCount m₂ a) with
    | none => rfl
    | some acc1 =>
      dsimp only
      obtain ⟨hlo2, hls2, _⟩ := loop2_pub_eq hvi hpitems (paymentsCount a.preset - 1) acc1 0 (by omega)
      rw [hpc_eq] at hlo2
      rw [hlo2, hls2]
  have hr1_eq : r₁ = project e₁ f1' evs1' := hproj₁
  have hr2_eq : r₂ = project e₂ f2' evs2' := hproj₂
  have hacc12 : evs1'.flatMap Event.accesses = evs2'.flatMap Event.accesses := by
    rw [hacc1, hacc2, hacc_eq]
  have hlen12 : evs1'.length = evs2'.length := by
    rw [hlen1, hlen2, hlen_eq]
  have hdata_eq : ∀ (e1 e2 : Env), SamePublic e1 e2 → ∀ write, dataBytes e1 write evs1' = dataBytes e2 write evs2' :=
    fun e1 e2 hpub' write => by
      classical
      obtain ⟨hb', ht', _, hsb', _, hsp', _⟩ := hpub'
      have hpred : (fun p => !decide (Lantern.Proofs.ARM64.Contract.stack e1 p) && !decide (image e1 p)) =
          (fun p => !decide (Lantern.Proofs.ARM64.Contract.stack e2 p) && !decide (image e2 p)) := by
        funext p
        simp only [Lantern.Proofs.ARM64.Contract.stack, image, hb', ht', hsp', hsb']
      change List.filter (fun p => !decide (Lantern.Proofs.ARM64.Contract.stack e1 p) && !decide (image e1 p))
          ((evs1'.flatMap Event.accesses).filter (fun a => a.write == write) |>.flatMap DataAccess.addresses) =
        List.filter (fun p => !decide (Lantern.Proofs.ARM64.Contract.stack e2 p) && !decide (image e2 p))
          ((evs2'.flatMap Event.accesses).filter (fun a => a.write == write) |>.flatMap DataAccess.addresses)
      rw [hacc12, hpred]
  rw [hr1_eq, hr2_eq]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; exact hdata_eq e₁ e₂ hpub false
  · dsimp only [project]; exact hdata_eq e₁ e₂ hpub true
  · dsimp only [project]
    rw [calls_eq_nil_of_all e₁ evs1' (fun ev hev => (hevs1 ev hev).2),
      calls_eq_nil_of_all e₂ evs2' (fun ev hev => (hevs2 ev hev).2)]
  · dsimp only [project]; exact hlen12

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x104000) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem1 : Arm64.Memory :=
  nvBaseMem.write64 (addr 0x200000) 1#64

private def nvMem : Arm64.Memory :=
  nvMem1.write64 (addr (0x100000 + builderPendingWithdrawalsOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    (((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.builderIndex)).write 2#5 (addr a.out)
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      mem := nvMem
      status := .Running }
  let e : Env :=
    { state := s
      prog := nvProg
      base := base
      textBytes := 4 * (presetWords .minimal).size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded 0x400000#64 (presetWords .minimal) (by decide) (by decide)
  have hLoaded : nvProg.CodeLoaded nvMem := by
    have hbase : nvProg.CodeLoaded nvBaseMem := by
      unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
      obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
      refine ⟨hal, hfit, fun i hi => ?_⟩
      have hlen : nvProg.code.length = 128 := by
        dsimp only [nvProg]; rw [ofWords_code_length, Array.length_toList]; decide
      have hi128 : i < 128 := by rw [hlen] at hi; exact hi
      have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
        change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
      have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x104000) ∨
          (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008) ∨
          (0x300000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x300008)) := by
        rw [haddr]; omega
      obtain ⟨hr, hp, hl⟩ := hbytes i hi
      refine ⟨?_, ?_, ?_⟩
      · simp only [Arm64.Memory.read8, nvBaseMem, hnot, ite_false]; exact hr
      · simp only [Arm64.Memory.perm, nvBaseMem, hnot, ite_false]; exact hp
      · simp only [Arm64.Memory.isLazyFree, nvBaseMem, hnot, ite_false]; exact hl
    have hLoaded1 : nvProg.CodeLoaded nvMem1 := by
      apply codeLoaded_write64_outside hbase rfl
        (by dsimp only [nvProg]; rw [ofWords_code_length, Array.length_toList]; decide : nvProg.code.length = 128)
        0x200000 1#64 (by unfold Fits; decide)
      intro p hp hw; unfold Within at hp hw
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hp
      change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400080 at hw
      omega
    apply codeLoaded_write64_outside hLoaded1 rfl
      (by dsimp only [nvProg]; rw [ofWords_code_length, Array.length_toList]; decide : nvProg.code.length = 128)
      (0x100000 + builderPendingWithdrawalsOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
      (by unfold Fits builderPendingWithdrawalsOffset; decide)
    intro p hp hw; unfold Within at hp hw
    have hoff : builderPendingWithdrawalsOffset .minimal = 0x2d18 := by decide
    rw [hoff] at hp
    change 0x100000 + 0x2d18 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x2d18 + 8 at hp
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400080 at hw
    omega
  have hpart_val : partOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    dsimp only [partOffset, nvMem, a]
    exact (readLE_write64 nvMem1 (0x100000 + builderPendingWithdrawalsOffset .minimal)
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) (by unfold Fits builderPendingWithdrawalsOffset; decide)).trans (by decide)
  have hcnt_val : partCount (fun p => nvMem.read8 p) a = 0 := by
    have hdisj2 : ∀ j < 8, ¬Within (0x100000 + builderPendingWithdrawalsOffset .minimal) 8
        (addr (0x100000 + builderPendingWithdrawalsCountOffset .minimal + j)) := by
      intro j hj hw; unfold Within at hw
      have h1 : builderPendingWithdrawalsOffset .minimal = 0x2d18 := by decide
      have h2 : builderPendingWithdrawalsCountOffset .minimal = 0x2d20 := by decide
      rw [h1, h2] at hw
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw; omega
    have hdisj1 : ∀ j < 8, ¬Within 0x200000 8
        (addr (0x100000 + builderPendingWithdrawalsCountOffset .minimal + j)) := by
      intro j hj hw; unfold Within at hw
      have h2 : builderPendingWithdrawalsCountOffset .minimal = 0x2d20 := by decide
      rw [h2] at hw
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw; omega
    have heq : u64At (fun p => nvMem.read8 p) (0x100000 + builderPendingWithdrawalsCountOffset .minimal) =
        u64At (fun p => nvBaseMem.read8 p) (0x100000 + builderPendingWithdrawalsCountOffset .minimal) := by
      apply u64At_eq_of_agree (by unfold Fits builderPendingWithdrawalsCountOffset; decide)
      intro j hj
      dsimp only [nvMem, nvMem1]
      rw [read8_write64_outside _ _ (by unfold Fits builderPendingWithdrawalsOffset; decide) _ _ (hdisj2 j hj),
        read8_write64_outside _ _ (by unfold Fits; decide) _ _ (hdisj1 j hj)]
    have hbase0 : u64At (fun p => nvBaseMem.read8 p) (0x100000 + builderPendingWithdrawalsCountOffset .minimal) = 0 := by
      have hb : ∀ j < 8, nvBaseMem.read8 (addr (0x100000 + builderPendingWithdrawalsCountOffset .minimal + j)) = 0#8 := by
        intro j hj
        have hcnt_off : builderPendingWithdrawalsCountOffset .minimal = 0x2d20 := by decide
        have hm : 0x100000 ≤ (addr (0x100000 + builderPendingWithdrawalsCountOffset .minimal + j)).toNat ∧
            (addr (0x100000 + builderPendingWithdrawalsCountOffset .minimal + j)).toNat < 0x104000 := by
          dsimp only [addr]; rw [hcnt_off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hcell : nvBaseMem.cells (addr (0x100000 + builderPendingWithdrawalsCountOffset .minimal + j)) =
            some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; rw [ite_eq_left (Or.inl hm)]
        simp [Arm64.Memory.read8, hcell]
      change readLE (fun p => nvBaseMem.read8 p) (0x100000 + builderPendingWithdrawalsCountOffset .minimal) 8 = 0
      simp only [readLE, byteAt]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      have hb1 := hb 1 (by omega)
      have hb2 := hb 2 (by omega)
      have hb3 := hb 3 (by omega)
      have hb4 := hb 4 (by omega)
      have hb5 := hb 5 (by omega)
      have hb6 := hb 6 (by omega)
      have hb7 := hb 7 (by omega)
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; decide
    change u64At (fun p => nvMem.read8 p) (0x100000 + builderPendingWithdrawalsCountOffset .minimal) = 0
    rw [heq, hbase0]
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_, ⟨_, hv, rfl, himg⟩⟩
  · change entry (fun p => nvMem.read8 p) a
    unfold entry
    refine ⟨by decide, by unfold Fits beaconStateMinBytes; decide, ?_, ?_, ?_,
      by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      Or.inr (by unfold beaconStateMinBytes; decide), ?_, by unfold Apart; decide⟩
    · rw [hpart_val]; unfold beaconStateMinBytes; decide
    · rw [hpart_val]; unfold beaconStateMinBytes; decide
    · rw [hpart_val, hcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hpart_val, hcnt_val]; right; dsimp only [a]; decide
  · refine ⟨⟨_, hv, himg⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 128 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetPendingBalanceToWithdrawForBuilder.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400080 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x104000) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by
            rcases hp with h1 | h2 | h3
            · left
              unfold Within at h1
              have hmin : beaconStateMinBytes .minimal ≤ 0x4000 := by decide
              change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal at h1
              omega
            · left; unfold Within at h2; rw [hpart_val, hcnt_val] at h2; omega
            · right; left; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at h3; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          have hp_perm : nvMem.perm p = some Perm.rw := by
            dsimp only [nvMem, nvMem1]
            rw [perm_write64, perm_write64]
            simp [Arm64.Memory.perm, hcell]; rfl
          have hp_lf : nvMem.isLazyFree p = false := by
            dsimp only [nvMem, nvMem1]
            exact isLazyFree_write64_false _ _ _ _
              (isLazyFree_write64_false _ _ _ _ (by simp [Arm64.Memory.isLazyFree, hcell]; rfl))
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            e, s, hp_perm, hp_lf]
          decide
        writePerm := fun p hp => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hp
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x104000) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := Or.inr (Or.inr hp)
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          have hp_perm : nvMem.perm p = some Perm.rw := by
            dsimp only [nvMem, nvMem1]
            rw [perm_write64, perm_write64]
            simp [Arm64.Memory.perm, hcell]; rfl
          have hp_lf : nvMem.isLazyFree p = false := by
            dsimp only [nvMem, nvMem1]
            exact isLazyFree_write64_false _ _ _ _
              (isLazyFree_write64_false _ _ _ _ (by simp [Arm64.Memory.isLazyFree, hcell]; rfl))
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, e, s, hp_perm, hp_lf]
          decide }

end Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder

namespace Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound

theorem equal : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.equal

theorem publicTrace : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.nonVacuity

end Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder
