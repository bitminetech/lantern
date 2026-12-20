import LanternProofs.BlockRoom.Backend
import LanternProofs.RISCV64.BlockRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockBid (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).bid s →
    ∃ t, (if a.bidSize ≤ a.space 104 then (backend e m a).payload t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBid a .riscv64) := by
  intro s hb hs
  let s632 := s.cpu
  let u632 := s.sail
  obtain ⟨h632,arg0,arg1,arg2,mem⟩ := hs
  have vb := he.parent hb
  obtain ⟨u636,s636,h636,p632,v632,k632,m632⟩ := loadInput ha he h632 (by decide) (by decide) 5 15 120 (by decide) (tailWide (by decide) (by decide)) (decode632 _ _ h632.ready.board)
    (he.tableWord 120 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 120) (a.field 120) (he.layout 120 (by decide) (by decide))
  obtain ⟨u640,s640,h640,p636,v636,k636,m636⟩ := writeReg h636 (by decide) (by decide) (alu 5 5 11 .ADD) (tailWide (by decide) (by decide)) (decode636 _ _ h636.ready.board)
    (lantern_store_size.retireAdd _ _ h636.ready.agree h636.ready.board _ _ _) rfl 5 (by decide) (addr (a.body+a.field 120)) (by change cpuPut (cpuAdvance s636 4) 5 (s636.reg 5 + s636.reg 11) = _;rw [v632,((k632 11 (by decide)).trans arg1),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u644,s644,h644,p640,v640,k640,m640⟩ := loadInput ha he h640 (by decide) (by decide) 5 5 0 (by decide) (tailWide (by decide) (by decide)) (decode640 _ _ h640.ready.board)
    (he.bodyWord (p:=a.body+a.field 120) (by omega) (by have := vb.field;omega) (by have := he.bodyAligned;have := vb.aligned;omega)) (by rw [v636];exact BitVec.add_zero _) (a.bidOffset) (vb.offset)
  obtain ⟨u648,s648,h648,p644,v644,k644,m644⟩ := writeReg h644 (by decide) (by decide) (alu 5 5 11 .ADD) (tailWide (by decide) (by decide)) (decode644 _ _ h644.ready.board)
    (lantern_store_size.retireAdd _ _ h644.ready.agree h644.ready.board _ _ _) rfl 5 (by decide) (addr (a.signed)) (by change cpuPut (cpuAdvance s644 4) 5 (s644.reg 5 + s644.reg 11) = _;rw [v640,((k640 11 (by decide)).trans ((k636 11 (by decide)).trans ((k632 11 (by decide)).trans arg1))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u652,s652,h652,p648,v648,k648,m648⟩ := loadInput ha he h648 (by decide) (by decide) 6 5 8 (by decide) (tailWide (by decide) (by decide)) (decode648 _ _ h648.ready.board)
    (he.bodyWord (p:=a.signed+8) (by unfold Args.signed;omega) (by have := vb.signedFit;unfold Args.signed;omega) (by have := he.bodyAligned;have := vb.signedAligned;unfold Args.signed;omega)) (by rw [v644];exact addrPlus _ 8) (a.messageOffset) (vb.message)
  obtain ⟨u656,s656,h656,p652,v652,k652,m652⟩ := writeReg h652 (by decide) (by decide) (alu 5 5 6 .ADD) (tailWide (by decide) (by decide)) (decode652 _ _ h652.ready.board)
    (lantern_store_size.retireAdd _ _ h652.ready.agree h652.ready.board _ _ _) rfl 5 (by decide) (addr (a.message)) (by change cpuPut (cpuAdvance s652 4) 5 (s652.reg 5 + s652.reg 6) = _;rw [((k648 5 (by decide)).trans v644),v648,addrPlus] <;> rfl) rfl
  obtain ⟨u660,s660,h660,p656,v656,k656,m656⟩ := loadInput ha he h656 (by decide) (by decide) 5 5 0 (by decide) (tailWide (by decide) (by decide)) (decode656 _ _ h656.ready.board)
    (he.bodyWord (p:=a.message) (by unfold Args.message Args.signed;omega) (by have := vb.messageFit;unfold Args.message Args.signed;omega) (by have := he.bodyAligned;have := vb.signedAligned;have := vb.messageAligned;unfold Args.message Args.signed;omega)) (by rw [v652];exact BitVec.add_zero _) (a.bidSize) (vb.size)
  obtain ⟨u664,s664,h664,p660,v660,k660,m660⟩ := loadInput ha he h660 (by decide) (by decide) 6 15 104 (by decide) (tailWide (by decide) (by decide)) (decode660 _ _ h660.ready.board)
    (he.tableWord 104 (by decide) (by decide)) (by rw [((k656 15 (by decide)).trans ((k652 15 (by decide)).trans ((k648 15 (by decide)).trans ((k644 15 (by decide)).trans ((k640 15 (by decide)).trans ((k636 15 (by decide)).trans ((k632 15 (by decide)).trans arg2)))))))];exact addrPlus _ 104) (a.field 104) (he.layout 104 (by decide) (by decide))
  obtain ⟨u668,s668,h668,p664,v664,k664,m664⟩ := writeReg h664 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode664 _ _ h664.ready.board)
    (lantern_store_size.retireAdd _ _ h664.ready.agree h664.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 104)) (by change cpuPut (cpuAdvance s664 4) 6 (s664.reg 6 + s664.reg 10) = _;rw [v660,((k660 10 (by decide)).trans ((k656 10 (by decide)).trans ((k652 10 (by decide)).trans ((k648 10 (by decide)).trans ((k644 10 (by decide)).trans ((k640 10 (by decide)).trans ((k636 10 (by decide)).trans ((k632 10 (by decide)).trans arg0)))))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u672,s672,h672,p668,v668,k668,m668⟩ := loadInput ha he h668 (by decide) (by decide) 7 15 112 (by decide) (tailWide (by decide) (by decide)) (decode668 _ _ h668.ready.board)
    (he.tableWord 112 (by decide) (by decide)) (by rw [((k664 15 (by decide)).trans ((k660 15 (by decide)).trans ((k656 15 (by decide)).trans ((k652 15 (by decide)).trans ((k648 15 (by decide)).trans ((k644 15 (by decide)).trans ((k640 15 (by decide)).trans ((k636 15 (by decide)).trans ((k632 15 (by decide)).trans arg2)))))))))];exact addrPlus _ 112) (a.field 112) (he.layout 112 (by decide) (by decide))
  obtain ⟨u676,s676,h676,p672,v672,k672,m672⟩ := writeReg h672 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode672 _ _ h672.ready.board)
    (lantern_store_size.retireAdd _ _ h672.ready.agree h672.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 112)) (by change cpuPut (cpuAdvance s672 4) 7 (s672.reg 7 + s672.reg 10) = _;rw [v668,((k668 10 (by decide)).trans ((k664 10 (by decide)).trans ((k660 10 (by decide)).trans ((k656 10 (by decide)).trans ((k652 10 (by decide)).trans ((k648 10 (by decide)).trans ((k644 10 (by decide)).trans ((k640 10 (by decide)).trans ((k636 10 (by decide)).trans ((k632 10 (by decide)).trans arg0)))))))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u680,s680,h680,p676,v676,k676,m676⟩ := loadInput ha he h676 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode676 _ _ h676.ready.board)
    (vb.last.word he) (by rw [v672];exact BitVec.add_zero _) (a.first 112) (vb.last.value)
  obtain ⟨u684,s684,h684,p680,v680,k680,m680⟩ := loadInput ha he h680 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode680 _ _ h680.ready.board)
    (vb.payments.stop.word he) (by rw [((k676 6 (by decide)).trans ((k672 6 (by decide)).trans ((k668 6 (by decide)).trans v664)))];exact BitVec.add_zero _) (a.first 104) (vb.payments.stop.value)
  obtain ⟨u688,s688,h688,p684,v684,k684,m684⟩ := writeReg h684 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode684 _ _ h684.ready.board)
    (lantern_validator_room.retireSub _ _ h684.ready.agree h684.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 104)) (by change cpuPut (cpuAdvance s684 4) 7 (s684.reg 7 - s684.reg 28) = _;rw [((k680 7 (by decide)).trans v676),v680,addrMinus (vb.ordered)] <;> rfl) rfl
  by_cases ok : a.bidSize ≤ a.space 104
  · simp only [ite_eq_left ok]
    obtain ⟨u692,s692,h692,p688,k688,m688⟩ := jumpStep h688 (by decide) (by decide) (br 7 5 176 .BLTU) (tailWide (by decide) (by decide)) (decode688 _ _ h688.ready.board)
      (lantern_store_size.retireBltu _ _ h688.ready.agree h688.ready.board 7 5 (176) (by apply access0_of_mod2; change (s688.pc + addr 176).toNat%2 = 0;rw [h688.ready.pc,BitVec.add_assoc,addrPlus,pcNat h688.ready.code (by decide)];have := h688.ready.code.aligned;omega)) 692 rfl (by
        change (if decide ((s688.reg 7).toNat < (s688.reg 5).toNat) then ({s688 with pc := s688.pc + (176 : Addr)} : CPU) else cpuAdvance s688 4) = _
        simp only [decide_eq_false (show ¬(s688.reg 7).toNat < (s688.reg 5).toNat by rw [v684,((k684 5 (by decide)).trans ((k680 5 (by decide)).trans ((k676 5 (by decide)).trans ((k672 5 (by decide)).trans ((k668 5 (by decide)).trans ((k664 5 (by decide)).trans ((k660 5 (by decide)).trans v656))))))),addrNat (show a.space 104 < cap from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt vb.last.inside he.extentLt)),addrNat (show a.bidSize < cap by rw [← vb.size];exact SaturatingSub.u64At_lt _ _)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s688.pc + 4#64 = e.base + addr 692 := advanceAt h688.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u692,s692⟩,⟨h692,
        ((k688 10).trans ((k684 10 (by decide)).trans ((k680 10 (by decide)).trans ((k676 10 (by decide)).trans ((k672 10 (by decide)).trans ((k668 10 (by decide)).trans ((k664 10 (by decide)).trans ((k660 10 (by decide)).trans ((k656 10 (by decide)).trans ((k652 10 (by decide)).trans ((k648 10 (by decide)).trans ((k644 10 (by decide)).trans ((k640 10 (by decide)).trans ((k636 10 (by decide)).trans ((k632 10 (by decide)).trans arg0))))))))))))))),
        ((k688 15).trans ((k684 15 (by decide)).trans ((k680 15 (by decide)).trans ((k676 15 (by decide)).trans ((k672 15 (by decide)).trans ((k668 15 (by decide)).trans ((k664 15 (by decide)).trans ((k660 15 (by decide)).trans ((k656 15 (by decide)).trans ((k652 15 (by decide)).trans ((k648 15 (by decide)).trans ((k644 15 (by decide)).trans ((k640 15 (by decide)).trans ((k636 15 (by decide)).trans ((k632 15 (by decide)).trans arg2))))))))))))))),
        ((m688.trans (m684.trans (m680.trans (m676.trans (m672.trans (m668.trans (m664.trans (m660.trans (m656.trans (m652.trans (m648.trans (m644.trans (m640.trans (m636.trans m632))))))))))))))).trans mem⟩,
      (p632.join (p636.join (p640.join (p644.join (p648.join (p652.join (p656.join (p660.join (p664.join (p668.join (p672.join (p676.join (p680.join (p684.join p688))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p688,k688,m688⟩ := jumpStep h688 (by decide) (by decide) (br 7 5 176 .BLTU) (tailWide (by decide) (by decide)) (decode688 _ _ h688.ready.board)
      (lantern_store_size.retireBltu _ _ h688.ready.agree h688.ready.board 7 5 (176) (by apply access0_of_mod2; change (s688.pc + addr 176).toNat%2 = 0;rw [h688.ready.pc,BitVec.add_assoc,addrPlus,pcNat h688.ready.code (by decide)];have := h688.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s688.reg 7).toNat < (s688.reg 5).toNat) then ({s688 with pc := s688.pc + (176 : Addr)} : CPU) else cpuAdvance s688 4) = _
        simp only [decide_eq_true (show (s688.reg 7).toNat < (s688.reg 5).toNat by rw [v684,((k684 5 (by decide)).trans ((k680 5 (by decide)).trans ((k676 5 (by decide)).trans ((k672 5 (by decide)).trans ((k668 5 (by decide)).trans ((k664 5 (by decide)).trans ((k660 5 (by decide)).trans v656))))))),addrNat (show a.space 104 < cap from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt vb.last.inside he.extentLt)),addrNat (show a.bidSize < cap by rw [← vb.size];exact SaturatingSub.u64At_lt _ _)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h688.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m688.trans (m684.trans (m680.trans (m676.trans (m672.trans (m668.trans (m664.trans (m660.trans (m656.trans (m652.trans (m648.trans (m644.trans (m640.trans (m636.trans m632))))))))))))))).trans mem⟩,
      (p632.join (p636.join (p640.join (p644.join (p648.join (p652.join (p656.join (p660.join (p664.join (p668.join (p672.join (p676.join (p680.join (p684.join p688))))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
