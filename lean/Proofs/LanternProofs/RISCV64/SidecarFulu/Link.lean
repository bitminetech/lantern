import LanternProofs.RISCV64.SidecarFulu.Dispatch
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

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

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

open Lantern.RISCV64.lantern_get_total_active_balance (iAuipc iJalr dec_auipc dec_jalr auipcWord jalrWord)
open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (sail_update_even access0_of_mod2_local signExtend_auipc_shift)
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

private theorem combineBytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with hc | hc | hc | hc
  · simp [show i < 8 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]


theorem linked70 (g : Bool) (l : Site) :
    wordAt (linkedByte g l.hi l.lo) 70 = auipcWord l.hi ∧
    isRVC (halfAt (linkedByte g l.hi l.lo) 70) = false := by
  refine ⟨combineBytes _,?_⟩
  change (((( (auipcWord l.hi).extractLsb' 8 8).append ((auipcWord l.hi).extractLsb' 0 8)).extractLsb' 0 2) != 3#2) = false
  have h : (((auipcWord l.hi).extractLsb' 8 8).append ((auipcWord l.hi).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.getLsbD_bvAppend]
    have q : k = 0 ∨ k = 1 := by omega
    rcases q with rfl|rfl <;>
      simp [auipcWord,BitVec.getLsbD_shiftLeft]
  rw [h]; decide

theorem linked74 (g : Bool) (l : Site) :
    wordAt (linkedByte g l.hi l.lo) 74 = jalrWord l.lo ∧
    isRVC (halfAt (linkedByte g l.hi l.lo) 74) = false := by
  refine ⟨combineBytes _,?_⟩
  change (((( (jalrWord l.lo).extractLsb' 8 8).append ((jalrWord l.lo).extractLsb' 0 8)).extractLsb' 0 2) != 3#2) = false
  have h : (((jalrWord l.lo).extractLsb' 8 8).append ((jalrWord l.lo).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.getLsbD_bvAppend]
    have q : k = 0 ∨ k = 1 := by omega
    rcases q with rfl|rfl <;>
      simp [jalrWord,BitVec.getLsbD_shiftLeft]
  rw [h]; decide

theorem upperStep (p : Ready g e m a l u s 70) :
    DoneStep g e.base l u s (iAuipc l.hi) := by
  have h := p.act
  have r : Retires 4 (iAuipc l.hi) u s :=
    SeenAddBits.retireGpr h.view h.board 4 _ 1#5 _
      (run_UTYPE_AUIPC _ s (h.view.regs.next _) 1#5 l.hi)
  obtain ⟨w,st,hw,sys⟩ := h.step32 p.pc (by change 74 ≤ 138;decide) (by decide)
    (linked70 g l).2 (by rw [(linked70 g l).1];exact dec_auipc _ u h.board) r h.loaded
  exact ⟨w,hw,Segment.one st hw sys rfl rfl⟩

theorem lowerStep (p : Ready g e m a l u s 74)
    (even : (s.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0) :
    ∃ w, stepScalar.run u = .ok (some (iJalr l.lo)) w ∧
      Active g e.base l w (cpuStep s (iJalr l.lo)) ∧ SystemRegistersAgree u w := by
  have h := p.act
  have r : Retires 4 (iJalr l.lo) u s := by
    obtain ⟨v,run,b,av,sys⟩ := retire_jalr u s h.view h.board 4 l.lo 1#5 1#5 even
    refine ⟨v,run,b,?_,sys⟩
    change StateAgrees ramWindowPred v { cpuPut s 1#5 (cpuAdvance s 4).pc with
      pc := Sail.BitVec.update (s.reg 1#5 + l.lo.signExtend 64) 0 0#1 }
    rw [sail_update_even _ even]
    exact av
  exact h.step32 p.pc (by change 78 ≤ 138;decide) (by decide)
    (linked74 g l).2 (by rw [(linked74 g l).1];exact dec_jalr _ u h.board) r h.loaded

end Lantern.Proofs.RISCV64.SidecarFulu
