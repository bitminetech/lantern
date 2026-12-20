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

theorem blockPayments (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).payments s →
    ∃ t, (if a.room 96 40 1 then (backend e m a).bid t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPayments a .riscv64) := by
  intro s hb hs
  let s576 := s.cpu
  let u576 := s.sail
  obtain ⟨h576,arg0,arg1,arg2,mem⟩ := hs
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.payments
  have capacity : a.room 96 40 1 ↔ (a.count 96+1)*5 ≤ a.space 96 / 8 := (wordCapacity a 96 5 1).symm
  simp only [capacity]
  obtain ⟨u580,s580,h580,p576,v576,k576,m576⟩ := writeReg h576 (by decide) (by decide) (addi 5 0 1) (tailWide (by decide) (by decide)) (decode576 _ _ h576.ready.board)
    (lantern_store_size.retireAddi _ _ h576.ready.agree h576.ready.board _ _ _) rfl 5 (by decide) (addr 1) (rfl) rfl
  obtain ⟨u584,s584,h584,p580,v580,k580,m580⟩ := loadInput ha he h580 (by decide) (by decide) 6 15 96 (by decide) (tailWide (by decide) (by decide)) (decode580 _ _ h580.ready.board)
    (he.tableWord 96 (by decide) (by decide)) (by rw [((k576 15 (by decide)).trans arg2)];exact addrPlus _ 96) (a.field 96) (he.layout 96 (by decide) (by decide))
  obtain ⟨u588,s588,h588,p584,v584,k584,m584⟩ := writeReg h584 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode584 _ _ h584.ready.board)
    (lantern_store_size.retireAdd _ _ h584.ready.agree h584.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 96)) (by change cpuPut (cpuAdvance s584 4) 6 (s584.reg 6 + s584.reg 10) = _;rw [v580,((k580 10 (by decide)).trans ((k576 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u592,s592,h592,p588,v588,k588,m588⟩ := loadInput ha he h588 (by decide) (by decide) 7 15 104 (by decide) (tailWide (by decide) (by decide)) (decode588 _ _ h588.ready.board)
    (he.tableWord 104 (by decide) (by decide)) (by rw [((k584 15 (by decide)).trans ((k580 15 (by decide)).trans ((k576 15 (by decide)).trans arg2)))];exact addrPlus _ 104) (a.field 104) (he.layout 104 (by decide) (by decide))
  obtain ⟨u596,s596,h596,p592,v592,k592,m592⟩ := writeReg h592 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode592 _ _ h592.ready.board)
    (lantern_store_size.retireAdd _ _ h592.ready.agree h592.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 104)) (by change cpuPut (cpuAdvance s592 4) 7 (s592.reg 7 + s592.reg 10) = _;rw [v588,((k588 10 (by decide)).trans ((k584 10 (by decide)).trans ((k580 10 (by decide)).trans ((k576 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u600,s600,h600,p596,v596,k596,m596⟩ := loadInput ha he h596 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode596 _ _ h596.ready.board)
    (vp.stop.word he) (by rw [v592];exact BitVec.add_zero _) (a.first 104) (vp.stop.value)
  obtain ⟨u604,s604,h604,p600,v600,k600,m600⟩ := loadInput ha he h600 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode600 _ _ h600.ready.board)
    (vp.start.word he) (by rw [((k596 6 (by decide)).trans ((k592 6 (by decide)).trans ((k588 6 (by decide)).trans v584)))];exact BitVec.add_zero _) (a.first 96) (vp.start.value)
  obtain ⟨u608,s608,h608,p604,v604,k604,m604⟩ := writeReg h604 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode604 _ _ h604.ready.board)
    (lantern_validator_room.retireSub _ _ h604.ready.agree h604.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 96)) (by change cpuPut (cpuAdvance s604 4) 7 (s604.reg 7 - s604.reg 28) = _;rw [((k600 7 (by decide)).trans v596),v600,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u612,s612,h612,p608,v608,k608,m608⟩ := loadInput ha he h608 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode608 _ _ h608.ready.board)
    (vp.word he) (by rw [((k604 6 (by decide)).trans ((k600 6 (by decide)).trans ((k596 6 (by decide)).trans ((k592 6 (by decide)).trans ((k588 6 (by decide)).trans v584)))))];exact addrPlus _ 8) (a.count 96) (vp.count)
  obtain ⟨u616,s616,h616,p612,v612,k612,m612⟩ := writeReg h612 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode612 _ _ h612.ready.board)
    (lantern_store_size.retireAdd _ _ h612.ready.agree h612.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 96+1)) (by change cpuPut (cpuAdvance s612 4) 28 (s612.reg 28 + s612.reg 5) = _;rw [v608,((k608 5 (by decide)).trans ((k604 5 (by decide)).trans ((k600 5 (by decide)).trans ((k596 5 (by decide)).trans ((k592 5 (by decide)).trans ((k588 5 (by decide)).trans ((k584 5 (by decide)).trans ((k580 5 (by decide)).trans v576)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u620,s620,h620,p616,v616,k616,m616⟩ := writeReg h616 (by decide) (by decide) (shift 7 7 3 .SRLI) (tailWide (by decide) (by decide)) (decode616 _ _ h616.ready.board)
    (lantern_store_size.retireSrl _ _ h616.ready.agree h616.ready.board 7 7 3) rfl 7 (by decide) (addr (a.space 96 / 8)) (by change cpuPut (cpuAdvance s616 4) 7 (s616.reg 7 >>> 3) = _;rw [((k612 7 (by decide)).trans ((k608 7 (by decide)).trans v604)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) rfl
  obtain ⟨u624,s624,h624,p620,v620,k620,m620⟩ := writeReg h620 (by decide) (by decide) (addi 6 0 5) (tailWide (by decide) (by decide)) (decode620 _ _ h620.ready.board)
    (lantern_store_size.retireAddi _ _ h620.ready.agree h620.ready.board _ _ _) rfl 6 (by decide) (addr 5) (rfl) rfl
  obtain ⟨u628,s628,h628,p624,v624,k624,m624⟩ := writeReg h624 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode624 _ _ h624.ready.board)
    (retireTimes h624.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 96+1)*5)) (by change cpuPut (cpuAdvance s624 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s624.reg 28) (s624.reg 6) .Low) = _;rw [((k620 28 (by decide)).trans ((k616 28 (by decide)).trans v612)),v620,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 96+1)*5 ≤ a.space 96 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨u632,s632,h632,p628,k628,m628⟩ := jumpStep h628 (by decide) (by decide) (br 7 28 236 .BLTU) (tailWide (by decide) (by decide)) (decode628 _ _ h628.ready.board)
      (lantern_store_size.retireBltu _ _ h628.ready.agree h628.ready.board 7 28 (236) (by apply access0_of_mod2; change (s628.pc + addr 236).toNat%2 = 0;rw [h628.ready.pc,BitVec.add_assoc,addrPlus,pcNat h628.ready.code (by decide)];have := h628.ready.code.aligned;omega)) 632 rfl (by
        change (if decide ((s628.reg 7).toNat < (s628.reg 28).toNat) then ({s628 with pc := s628.pc + (236 : Addr)} : CPU) else cpuAdvance s628 4) = _
        simp only [decide_eq_false (show ¬(s628.reg 7).toNat < (s628.reg 28).toNat by rw [((k624 7 (by decide)).trans ((k620 7 (by decide)).trans v616)),v624,addrNat (vp.wordsLt he),addrNat (need96 he vp)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s628.pc + 4#64 = e.base + addr 632 := advanceAt h628.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u632,s632⟩,⟨h632,
        ((k628 10).trans ((k624 10 (by decide)).trans ((k620 10 (by decide)).trans ((k616 10 (by decide)).trans ((k612 10 (by decide)).trans ((k608 10 (by decide)).trans ((k604 10 (by decide)).trans ((k600 10 (by decide)).trans ((k596 10 (by decide)).trans ((k592 10 (by decide)).trans ((k588 10 (by decide)).trans ((k584 10 (by decide)).trans ((k580 10 (by decide)).trans ((k576 10 (by decide)).trans arg0)))))))))))))),
        ((k628 11).trans ((k624 11 (by decide)).trans ((k620 11 (by decide)).trans ((k616 11 (by decide)).trans ((k612 11 (by decide)).trans ((k608 11 (by decide)).trans ((k604 11 (by decide)).trans ((k600 11 (by decide)).trans ((k596 11 (by decide)).trans ((k592 11 (by decide)).trans ((k588 11 (by decide)).trans ((k584 11 (by decide)).trans ((k580 11 (by decide)).trans ((k576 11 (by decide)).trans arg1)))))))))))))),
        ((k628 15).trans ((k624 15 (by decide)).trans ((k620 15 (by decide)).trans ((k616 15 (by decide)).trans ((k612 15 (by decide)).trans ((k608 15 (by decide)).trans ((k604 15 (by decide)).trans ((k600 15 (by decide)).trans ((k596 15 (by decide)).trans ((k592 15 (by decide)).trans ((k588 15 (by decide)).trans ((k584 15 (by decide)).trans ((k580 15 (by decide)).trans ((k576 15 (by decide)).trans arg2)))))))))))))),
        ((m628.trans (m624.trans (m620.trans (m616.trans (m612.trans (m608.trans (m604.trans (m600.trans (m596.trans (m592.trans (m588.trans (m584.trans (m580.trans m576)))))))))))))).trans mem⟩,
      (p576.join (p580.join (p584.join (p588.join (p592.join (p596.join (p600.join (p604.join (p608.join (p612.join (p616.join (p620.join (p624.join p628)))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p628,k628,m628⟩ := jumpStep h628 (by decide) (by decide) (br 7 28 236 .BLTU) (tailWide (by decide) (by decide)) (decode628 _ _ h628.ready.board)
      (lantern_store_size.retireBltu _ _ h628.ready.agree h628.ready.board 7 28 (236) (by apply access0_of_mod2; change (s628.pc + addr 236).toNat%2 = 0;rw [h628.ready.pc,BitVec.add_assoc,addrPlus,pcNat h628.ready.code (by decide)];have := h628.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s628.reg 7).toNat < (s628.reg 28).toNat) then ({s628 with pc := s628.pc + (236 : Addr)} : CPU) else cpuAdvance s628 4) = _
        simp only [decide_eq_true (show (s628.reg 7).toNat < (s628.reg 28).toNat by rw [((k624 7 (by decide)).trans ((k620 7 (by decide)).trans v616)),v624,addrNat (vp.wordsLt he),addrNat (need96 he vp)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h628.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m628.trans (m624.trans (m620.trans (m616.trans (m612.trans (m608.trans (m604.trans (m600.trans (m596.trans (m592.trans (m588.trans (m584.trans (m580.trans m576)))))))))))))).trans mem⟩,
      (p576.join (p580.join (p584.join (p588.join (p592.join (p596.join (p600.join (p604.join (p608.join (p612.join (p616.join (p620.join (p624.join p628)))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
