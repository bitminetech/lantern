import LanternProofs.RISCV64.lantern_node_aggregate.Retire
import LanternProofs.RISCV64.SeenSuperset.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}
theorem retire126 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i126 := by
  exact retireGpr h b 4 _ 29 _ (exec_RTYPE _ s (h.regs.next _) 28 5 29 .ADD)

theorem retire134 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i134 := by
  exact retireGpr h b 4 _ 30 _ (exec_RTYPE _ s (h.regs.next _) 28 13 30 .ADD)

theorem retire146 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i146 := by
  exact retireGpr h b 4 _ 31 _ (exec_RTYPE _ s (h.regs.next _) 30 31 31 .AND)

theorem retire156 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 i156 := by
  exact retire_jump_expanded_system m s h b 2 i156 (.Make_instruction_J (.JAL (-34#21,.Regidx 0)))
    (s.pc + (-34#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-34#21) _ (lookup_setNextPC m _) (by decide) hp)

theorem retire164 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 i164 := by
  exact retire_jump_expanded_system m s h b 2 i164 (.Make_instruction_J (.JAL (-154#21,.Regidx 0)))
    (s.pc + (-154#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-154#21) _ (lookup_setNextPC m _) (by decide) hp)

theorem retire10 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i10 := by
  apply retireBranchAux h b _ (decide (s.reg 6 = s.reg 0)) (s.pc + 156)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 6 0 156 (by decide) hp
    by_cases hc : s.reg 6#5 = s.reg 0#5 <;> simpa [hc,i10,br] using he
  · by_cases hc : s.reg 6#5 = s.reg 0#5 <;> simp [i10,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire22 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i22 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 136)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 136 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i22,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i22,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire34 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i34 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 124)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 124 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i34,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i34,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire46 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i46 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 112)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 112 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i46,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i46,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire58 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i58 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 100)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 100 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i58,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i58,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire70 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i70 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 88)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 88 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i70,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i70,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire82 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i82 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 76)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 76 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i82,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i82,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire94 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i94 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 64)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 64 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i94,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i94,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire106 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i106 := by
  apply retireBranchAux h b _ (decide (s.reg 28 ≠ s.reg 29)) (s.pc + 52)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 28 29 52 (by decide) hp
    by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simpa [hc,i106,br] using he
  · by_cases hc : s.reg 28#5 = s.reg 29#5 <;> simp [i106,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire150 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i150 := by
  apply retireBranchAux h b _ (decide (s.reg 31 ≠ s.reg 0)) (s.pc + 8)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 31 0 8 (by decide) hp
    by_cases hc : s.reg 31#5 = s.reg 0#5 <;> simpa [hc,i150,br] using he
  · by_cases hc : s.reg 31#5 = s.reg 0#5 <;> simp [i150,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]

end Lantern.Proofs.RISCV64.SeenSuperset
