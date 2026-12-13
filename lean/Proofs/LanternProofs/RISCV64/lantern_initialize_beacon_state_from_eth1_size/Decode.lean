import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Execution

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

def decoderResult (m : SailMachine) (r : Decoded) : Prop :=
  if r.width = 2 then
    (ext_decode_compressed (BitVec.ofNat 16 r.encoding)).run m = .ok r.ins m
  else
    (ext_decode (BitVec.ofNat 32 r.encoding)).run m = .ok r.ins m

local macro "decodeWord" m:ident b:ident hne:ident : tactic =>
  `(tactic|
    (first
      | unfold ext_decode_compressed encdec_compressed_backwards
        simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
          zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
          BitVec.extractLsb, encdec_creg_backwards, run_zca_ok $m ($b).bare, ($hne)] <;> rfl
      | unfold ext_decode encdec_backwards
        simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
          run_pause_ok, run_zicfilp_off $m ($b).bare, bne_regidx, zreg,
          Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
          encdec_iop_backwards, encdec_mul_op_backwards, runM $m $b] <;> rfl))

theorem decodeProgram (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    ∀ r ∈ program p, decoderResult m r := by
  have hne : (regidx.Regidx 22#5 != sp) = true := by simp [sp, bne_regidx]; decide
  cases p <;>
    simp only [program, prologue, constantLoad, core, suffix, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      decoderResult, compressed, standard, Nat.reduceEqDiff, ite_true, ite_false, and_true]
  all_goals repeat' apply And.intro
  all_goals first | exact fun _ => True.intro | decodeWord m b hne

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
