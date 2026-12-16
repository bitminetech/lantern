import LanternProofs.RISCV64.lantern_node_aggregate.Retire
import LanternProofs.RISCV64.SeenAddKey.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddKey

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

theorem retire52 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i52 := by
  exact retireGpr h b 4 _ 15 _ (exec_RTYPE _ s (h.regs.next _) 6 15 15 .AND)

theorem retire72 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 i72 := by
  exact retire_jump_expanded_system m s h b 2 i72 (.Make_instruction_J (.JAL (-20#21,.Regidx 0)))
    (s.pc + (-20#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-20#21) _ (lookup_setNextPC m _) (by decide) hp)

theorem retire66 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i66 := by
  apply retireBranchAux h b _ (decide (s.reg 5 = s.reg 0)) (s.pc + 8)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 5 0 8 (by decide) hp
    by_cases hc : s.reg 5#5 = s.reg 0#5 <;> simpa [hc,i66,br] using he
  · by_cases hc : s.reg 5#5 = s.reg 0#5 <;> simp [i66,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

end Lantern.Proofs.RISCV64.SeenAddKey
