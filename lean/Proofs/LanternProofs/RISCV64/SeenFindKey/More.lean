import LanternProofs.RISCV64.lantern_node_aggregate.Retire
import LanternProofs.RISCV64.SeenFindKey.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}
private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]


theorem retire0 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i0 := by
  exact retireGpr h b 4 _ 5 _ (exec_UTYPE_LUI _ 0x9e378 5)

theorem retire10 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i10 := by
  exact retireGpr h b 4 _ 15 _ (exec_MUL _ s (h.regs.next _) 5 15 15 mulOp)

theorem retire18 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i18 := by
  exact retireGpr h b 4 _ 15 _ (exec_MUL _ s (h.regs.next _) 5 15 15 mulOp)

theorem retire26 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i26 := by
  exact retireGpr h b 4 _ 15 _ (exec_MUL _ s (h.regs.next _) 5 15 15 mulOp)

theorem retire38 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i38 := by
  exact retireGpr h b 4 _ 15 _ (exec_RTYPE _ s (h.regs.next _) 6 15 15 .XOR)

theorem retire58 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i58 := by
  exact retireGpr h b 4 _ 15 _ (exec_RTYPE _ s (h.regs.next _) 6 15 15 .AND)

theorem retire132 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 i132 := by
  exact retire_jump_expanded_system m s h b 2 i132 (.Make_instruction_J (.JAL (-74#21,.Regidx 0)))
    (s.pc + (-74#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-74#21) _ (lookup_setNextPC m _) (by decide) hp)

theorem retire136 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 i136 := by
  exact retire_jump_expanded_system m s h b 2 i136 (.Make_instruction_J (.JAL (4#21,.Regidx 0)))
    (s.pc + (4#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (4#21) _ (lookup_setNextPC m _) (by decide) hp)

theorem retire72 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i72 := by
  apply retireBranchAux h b _ (decide (s.reg 5 = s.reg 0)) (s.pc + 62)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 5 0 62 (by decide) hp
    by_cases hc : s.reg 5#5 = s.reg 0#5 <;> simpa [hc,i72,br] using he
  · by_cases hc : s.reg 5#5 = s.reg 0#5 <;> simp [i72,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire90 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i90 := by
  apply retireBranchAux h b _ (decide (s.reg 5 ≠ s.reg 16)) (s.pc + 40)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 5 16 40 (by decide) hp
    by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simpa [hc,i90,br] using he
  · by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simp [i90,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire102 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i102 := by
  apply retireBranchAux h b _ (decide (s.reg 5 ≠ s.reg 16)) (s.pc + 28)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 5 16 28 (by decide) hp
    by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simpa [hc,i102,br] using he
  · by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simp [i102,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire114 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i114 := by
  apply retireBranchAux h b _ (decide (s.reg 5 ≠ s.reg 16)) (s.pc + 16)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 5 16 16 (by decide) hp
    by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simpa [hc,i114,br] using he
  · by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simp [i114,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire126 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i126 := by
  apply retireBranchAux h b _ (decide (s.reg 5 = s.reg 16)) (s.pc + 12)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 5 16 12 (by decide) hp
    by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simpa [hc,i126,br] using he
  · by_cases hc : s.reg 5#5 = s.reg 16#5 <;> simp [i126,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

end Lantern.Proofs.RISCV64.SeenFindKey
