import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Fetch

/-! Short circuits from the linked scan decisions and the SSZ extra-data count. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires retireLi retireLoad)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

def atMain (p : Preset) (n : Nat) : Nat := n - (if p = .minimal then 2 else 0)

inductive Gate | packed | words | shared deriving DecidableEq

def gateAt (p : Preset) (g : Gate) : Nat :=
  atMain p (match g with | .packed => 0x44 | .words => 0x5e | .shared => 0x82)

def gateImm : Gate → BitVec 8
  | .packed => 31#8
  | .words => 18#8
  | .shared => 13#8

def gateWord : Gate → BitVec 16
  | .packed => 0xcd1d#16
  | .words => 0xc115#16
  | .shared => 0xcd09#16

abbrev gateInstr (g : Gate) : instruction :=
  .Make_instruction_C (.C_BEQZ (gateImm g, .Cregidx 2#3))

theorem gateDecoded (m : SailMachine) (hb : ScalarBoard m) (g : Gate) :
    (ext_decode_compressed (gateWord g)).run m = .ok (gateInstr g) m := by
  change (encdec_compressed_backwards _).run m = _
  cases g <;> unfold gateWord gateInstr gateImm encdec_compressed_backwards <;>
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
      bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m hb.bare]

theorem gateWords (p : Preset) (g : Gate) :
    halfAt p (gateAt p g) = gateWord g ∧ (gateAt p g)%2 = 0 ∧ gateAt p g+2 ≤ (linkedBytes p).size ∧
      isRVC (gateWord g) = true ∧ ((gateImm g +++ 0#1).signExtend 64).toNat % 2 = 0 := by
  cases p <;> cases g <;> decide

abbrev branch (op : bop) (imm : BitVec 13) (x y : Reg) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, op))

def gateTarget (p : Preset) (g : Gate) : Nat :=
  atMain p (match g with | .packed | .words => 0x82 | .shared => 0x9c)

theorem gateRun {base p sail s} (h : Active base p sail s) (g : Gate)
    (hp : s.pc = base + addr (gateAt p g)) :
    ∃ u f, stepScalar.run sail = .ok (some (gateInstr g)) u ∧ Active base p u f ∧ f.mem = s.mem ∧
      (∀ r, f.reg r = s.reg r) ∧
      f.pc = base + addr (if s.reg 10#5 = 0#64 then gateTarget p g else gateAt p g+2) ∧ SystemRegistersAgree sail u := by
  obtain ⟨hw, hal, hsize, hcompressed, hi⟩ := gateWords p g
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC sail pc
  let imm := (gateImm g +++ 0#1).signExtend 13
  let expanded := branch .BEQ imm 10#5 0#5
  let dst := s.pc + imm.signExtend 64
  let taken := decide (s.reg 10#5 = 0#64)
  have hiv : imm.signExtend 64 = (gateImm g +++ 0#1).signExtend 64 := by cases g <;> decide
  have hx : (executeSupported (gateInstr g)).run next = .ok (.ExecuteAs expanded) next := by
    cases g <;> rfl
  have he : (executeSupported expanded).run next = .ok (.Retire_Success ())
      (if taken then setNextPC next dst else next) := by
    simpa only [expanded, branch, taken, dst, decide_eq_true_eq, show s.reg 0#5 = 0#64 from rfl] using
      run_BTYPE_BEQ next s (h.view.regs.next pc)
        (h.board.of_system (SystemRegistersAgree.setNextPC sail pc)) 10#5 0#5 imm
        (hiv.symm ▸ hi) (h.pcEven hp (by omega) hal)
  obtain ⟨u, hr, hb, hv⟩ := retire_branch_expanded sail s h.view h.board 2 (gateInstr g) expanded taken dst hx he
  have hnr : (if taken then setNextPC next dst else next).regs.get? .nextPC =
      some (if taken then dst else pc) := by cases taken <;> simp [next, lookup_setNextPC]
  have hmid : SystemRegistersAgree sail (if taken then setNextPC next dst else next) := by
    cases taken
    · exact SystemRegistersAgree.setNextPC sail pc
    · exact (SystemRegistersAgree.setNextPC sail pc).trans (SystemRegistersAgree.setNextPC next dst)
  have hsys := lantern_can_builder_cover_bid.retireExpandedKeepsSystem h.view hx he hnr hr hmid
  let f := { s with pc := if taken then dst else pc }
  refine ⟨u, f, step16At h.window h.aligned h.board h.view h.loaded (gateAt p g) hsize hal hp
    _ _ hw hcompressed (gateDecoded sail h.board g) hr, ⟨h.window, h.aligned, hb, hv, h.loaded⟩, rfl, fun _ => rfl, ?_, hsys⟩
  have hDst : addr (gateAt p g) + imm.signExtend 64 = addr (gateTarget p g) := by cases p <;> cases g <;> decide
  by_cases hz : s.reg 10#5 = 0#64
  · change (if taken then dst else pc) = _
    simp only [taken, hz, decide_true, Bool.true_eq, ite_true, dst, hp, BitVec.add_assoc, hDst]
  · change (if taken then dst else pc) = _
    simp only [taken, hz, decide_false, Bool.false_eq_true, ite_false, pc, cpuAdvance_pc, hp]
    exact pcAdvance base _ _

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
