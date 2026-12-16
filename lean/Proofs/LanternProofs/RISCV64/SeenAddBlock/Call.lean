import LanternProofs.RISCV64.DbFind.Program
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.SeenAddBlock.Steps

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2_local hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x d : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let link := (cpuAdvance s bytes).pc
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s d link with pc := target } ∧ SystemRegistersAgree m m' := by
  intro link target
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x d link hlink hx2
  let written := writeGpr (setNextPC next target) d link
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]; exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Helpers.RegistersAgree.writeGpr (hregsNext.next target) d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢; simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]; rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · change RAMAgrees canRead (cpuPut s d link).mem (setPC written target)
    rw [cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]; simp only [setPC, setNextPC, writeGpr]; split <;> rfl
    exact agree.ram.of_mem_eq hmem

  · exact (((SystemRegistersAgree.setNextPC m link).trans (SystemRegistersAgree.setNextPC next target)).trans
      (SystemRegistersAgree.writeGpr _ d link)).trans (SystemRegistersAgree.setPC written target)

theorem retireUpper (h : Active e l u s) (hi : BitVec 20) : Retires e 4 (iAuipc hi) u s :=
  retire_gpr u s h.view h.board 4 _ 1#5 _ (run_UTYPE_AUIPC _ s (h.view.regs.next _) 1#5 hi)

theorem retireLower (h : Active e l u s) (lo : BitVec 12)
    (even : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) : Retires e 4 (iJalr lo) u s := by
  obtain ⟨v,run,b,av,_⟩ := retire_jalr u s h.view h.board 4 lo 1#5 1#5 even
  refine ⟨v,run,b,?_⟩
  change StateAgrees e.canRead v { cpuPut s 1#5 (cpuAdvance s 4).pc with
    pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 }
  rw [sail_update_even _ even]
  exact av

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

theorem retire_027282b3 (h : Active e l u s) :
    Retires e 4 op027282b3 u s := by
  have he := exec_MUL_run (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 7#5 5#5 5#5
    {result_part := .Low,signed_rs1 := .Signed,signed_rs2 := .Signed}
  simp only [lantern_initialize_beacon_state_from_eth1_size.mulLowExact] at he
  exact retire_gpr u s h.view h.board 4 op027282b3 5#5 _ he

theorem retire_03c303b3 (h : Active e l u s) :
    Retires e 4 op03c303b3 u s := by
  have he := exec_MUL_run (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 28#5 6#5 7#5
    {result_part := .Low,signed_rs1 := .Signed,signed_rs2 := .Signed}
  simp only [lantern_initialize_beacon_state_from_eth1_size.mulLowExact] at he
  exact retire_gpr u s h.view h.board 4 op03c303b3 7#5 _ he


theorem retire_03c3d3b3 (h : Active e l u s) (nz : s.reg 28#5 ≠ 0#64) :
    Retires e 4 op03c3d3b3 u s := by
  have he := exec_DIVU (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 28#5 7#5 7#5 nz
  have eq : cpuStep s op03c3d3b3 = cpuPut (cpuAdvance s 4) 7#5
      (BitVec.ofNat 64 ((s.reg 7#5).toNat / (s.reg 28#5).toNat)) := by
    change cpuPut (cpuAdvance s 4) 7#5 (if s.reg 28#5 = 0#64 then -1 else s.reg 7#5 / s.reg 28#5) = _
    rw [ite_eq_right nz]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg 7#5).isLt)]
  unfold Retires;rw [eq]
  exact retire_gpr u s h.view h.board 4 op03c3d3b3 7#5 _ he

theorem retire_e939 (h : Active e l u s) (hp : s.pc.toNat % 2 = 0) :
    Retires e 2 ope939 u s := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC u pc
  let i := instruction.Make_instruction_B (.BTYPE (86#13,.Regidx 0#5,.Regidx 10#5,.BNE))
  have hexpand : (executeSupported ope939).run next = .ok (.ExecuteAs i) next := by rfl
  obtain ⟨v,hr,b,ag⟩ := retire_branch_expanded u s h.view h.board 2 ope939 i
    (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 86#64) hexpand (by
      have bn := h.board.of_system (SystemRegistersAgree.setNextPC u pc)
      simpa only [decide_eq_true_eq,i,next,pc,show (86#13 : BitVec 13).signExtend 64 = 86#64 by decide,show s.reg 0#5 = 0#64 from rfl] using!
        run_BTYPE_BNE next s (h.view.regs.next pc) bn 10#5 0#5 86#13 (by decide) hp)
  refine ⟨v,hr,b,?_⟩
  simp only [decide_eq_true_eq] at ag
  change StateAgrees e.canRead v (if s.reg 10#5 ≠ 0#64 then {s with pc := s.pc + 86#64} else cpuAdvance s 2)
  split <;> rename_i heq <;> simp only [heq,↓reduceIte,ne_eq,not_true_eq_false] at ag <;> exact ag

theorem retire_8082 (h : Active e l u s) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    Retires e 2 op8082 u s := by
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported op8082).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (h.view.regs.next pc')
    (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 1#5 0#5 pc' (lookup_setNextPC u pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded u s h.view h.board 2 op8082 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s op8082 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩

theorem retire_00728863 (h : Active e l u s) (hp : s.pc.toNat % 2 = 0) :
    Retires e 4 op00728863 u s := by
  obtain ⟨v,rt,b,ag⟩ := DbFind.retireBeq u s h.view h.board 5#5 7#5 16#13 (by decide) hp
  refine ⟨v,rt,b,?_⟩
  simpa [DbFind.cpuStep,lantern_store_size.cpuStep,cpuStep,op00728863] using! ag.1

theorem retire_04737163 (h : Active e l u s) (hp : s.pc.toNat % 2 = 0) :
    Retires e 4 op04737163 u s := by
  obtain ⟨v,rt,b,ag⟩ := DbFind.retireBgeu u s h.view h.board 6#5 7#5 66#13 (by decide) hp
  refine ⟨v,rt,b,?_⟩
  simpa [DbFind.cpuStep,lantern_store_size.cpuStep,cpuStep,op04737163] using! ag.1

end Lantern.Proofs.RISCV64.SeenAddBlock
