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

theorem blockWithdrawals (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).withdrawals s →
    ∃ t, (if a.room 72 24 a.growth.withdrawals then (backend e m a).consolidations t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksWithdrawals a .riscv64) := by
  intro s hq hs
  let s400 := s.cpu
  let u400 := s.sail
  obtain ⟨h400,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.withdrawals
  have capacity : a.room 72 24 a.growth.withdrawals ↔ (a.count 72+a.growth.withdrawals)*3 ≤ a.space 72 / 8 := (wordCapacity a 72 3 a.growth.withdrawals).symm
  simp only [capacity]
  obtain ⟨u404,s404,h404,p400,v400,k400,m400⟩ := loadInput ha he h400 (by decide) (by decide) 5 12 32 (by decide) (tailWide (by decide) (by decide)) (decode400 _ _ h400.ready.board)
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [arg3];exact addrPlus _ 32) (a.growth.withdrawals) (vq.withdraw)
  obtain ⟨u408,s408,h408,p404,v404,k404,m404⟩ := loadInput ha he h404 (by decide) (by decide) 6 15 72 (by decide) (tailWide (by decide) (by decide)) (decode404 _ _ h404.ready.board)
    (he.tableWord 72 (by decide) (by decide)) (by rw [((k400 15 (by decide)).trans arg2)];exact addrPlus _ 72) (a.field 72) (he.layout 72 (by decide) (by decide))
  obtain ⟨u412,s412,h412,p408,v408,k408,m408⟩ := writeReg h408 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode408 _ _ h408.ready.board)
    (lantern_store_size.retireAdd _ _ h408.ready.agree h408.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 72)) (by change cpuPut (cpuAdvance s408 4) 6 (s408.reg 6 + s408.reg 10) = _;rw [v404,((k404 10 (by decide)).trans ((k400 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u416,s416,h416,p412,v412,k412,m412⟩ := loadInput ha he h412 (by decide) (by decide) 7 15 80 (by decide) (tailWide (by decide) (by decide)) (decode412 _ _ h412.ready.board)
    (he.tableWord 80 (by decide) (by decide)) (by rw [((k408 15 (by decide)).trans ((k404 15 (by decide)).trans ((k400 15 (by decide)).trans arg2)))];exact addrPlus _ 80) (a.field 80) (he.layout 80 (by decide) (by decide))
  obtain ⟨u420,s420,h420,p416,v416,k416,m416⟩ := writeReg h416 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode416 _ _ h416.ready.board)
    (lantern_store_size.retireAdd _ _ h416.ready.agree h416.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 80)) (by change cpuPut (cpuAdvance s416 4) 7 (s416.reg 7 + s416.reg 10) = _;rw [v412,((k412 10 (by decide)).trans ((k408 10 (by decide)).trans ((k404 10 (by decide)).trans ((k400 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u424,s424,h424,p420,v420,k420,m420⟩ := loadInput ha he h420 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode420 _ _ h420.ready.board)
    (vp.stop.word he) (by rw [v416];exact BitVec.add_zero _) (a.first 80) (vp.stop.value)
  obtain ⟨u428,s428,h428,p424,v424,k424,m424⟩ := loadInput ha he h424 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode424 _ _ h424.ready.board)
    (vp.start.word he) (by rw [((k420 6 (by decide)).trans ((k416 6 (by decide)).trans ((k412 6 (by decide)).trans v408)))];exact BitVec.add_zero _) (a.first 72) (vp.start.value)
  obtain ⟨u432,s432,h432,p428,v428,k428,m428⟩ := writeReg h428 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode428 _ _ h428.ready.board)
    (lantern_validator_room.retireSub _ _ h428.ready.agree h428.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 72)) (by change cpuPut (cpuAdvance s428 4) 7 (s428.reg 7 - s428.reg 28) = _;rw [((k424 7 (by decide)).trans v420),v424,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u436,s436,h436,p432,v432,k432,m432⟩ := loadInput ha he h432 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode432 _ _ h432.ready.board)
    (vp.word he) (by rw [((k428 6 (by decide)).trans ((k424 6 (by decide)).trans ((k420 6 (by decide)).trans ((k416 6 (by decide)).trans ((k412 6 (by decide)).trans v408)))))];exact addrPlus _ 8) (a.count 72) (vp.count)
  obtain ⟨u440,s440,h440,p436,v436,k436,m436⟩ := writeReg h436 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode436 _ _ h436.ready.board)
    (lantern_store_size.retireAdd _ _ h436.ready.agree h436.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 72+a.growth.withdrawals)) (by change cpuPut (cpuAdvance s436 4) 28 (s436.reg 28 + s436.reg 5) = _;rw [v432,((k432 5 (by decide)).trans ((k428 5 (by decide)).trans ((k424 5 (by decide)).trans ((k420 5 (by decide)).trans ((k416 5 (by decide)).trans ((k412 5 (by decide)).trans ((k408 5 (by decide)).trans ((k404 5 (by decide)).trans v400)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u444,s444,h444,p440,v440,k440,m440⟩ := writeReg h440 (by decide) (by decide) (shift 7 7 3 .SRLI) (tailWide (by decide) (by decide)) (decode440 _ _ h440.ready.board)
    (lantern_store_size.retireSrl _ _ h440.ready.agree h440.ready.board 7 7 3) rfl 7 (by decide) (addr (a.space 72 / 8)) (by change cpuPut (cpuAdvance s440 4) 7 (s440.reg 7 >>> 3) = _;rw [((k436 7 (by decide)).trans ((k432 7 (by decide)).trans v428)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) rfl
  obtain ⟨u448,s448,h448,p444,v444,k444,m444⟩ := writeReg h444 (by decide) (by decide) (addi 6 0 3) (tailWide (by decide) (by decide)) (decode444 _ _ h444.ready.board)
    (lantern_store_size.retireAddi _ _ h444.ready.agree h444.ready.board _ _ _) rfl 6 (by decide) (addr 3) (rfl) rfl
  obtain ⟨u452,s452,h452,p448,v448,k448,m448⟩ := writeReg h448 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode448 _ _ h448.ready.board)
    (retireTimes h448.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 72+a.growth.withdrawals)*3)) (by change cpuPut (cpuAdvance s448 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s448.reg 28) (s448.reg 6) .Low) = _;rw [((k444 28 (by decide)).trans ((k440 28 (by decide)).trans v436)),v444,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 72+a.growth.withdrawals)*3 ≤ a.space 72 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨u456,s456,h456,p452,k452,m452⟩ := jumpStep h452 (by decide) (by decide) (br 7 28 412 .BLTU) (tailWide (by decide) (by decide)) (decode452 _ _ h452.ready.board)
      (lantern_store_size.retireBltu _ _ h452.ready.agree h452.ready.board 7 28 (412) (by apply access0_of_mod2; change (s452.pc + addr 412).toNat%2 = 0;rw [h452.ready.pc,BitVec.add_assoc,addrPlus,pcNat h452.ready.code (by decide)];have := h452.ready.code.aligned;omega)) 456 rfl (by
        change (if decide ((s452.reg 7).toNat < (s452.reg 28).toNat) then ({s452 with pc := s452.pc + (412 : Addr)} : CPU) else cpuAdvance s452 4) = _
        simp only [decide_eq_false (show ¬(s452.reg 7).toNat < (s452.reg 28).toNat by rw [((k448 7 (by decide)).trans ((k444 7 (by decide)).trans v440)),v448,addrNat (vp.wordsLt he),addrNat (need72 he vp vq.sizes.2)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s452.pc + 4#64 = e.base + addr 456 := advanceAt h452.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u456,s456⟩,⟨h456,
        ((k452 10).trans ((k448 10 (by decide)).trans ((k444 10 (by decide)).trans ((k440 10 (by decide)).trans ((k436 10 (by decide)).trans ((k432 10 (by decide)).trans ((k428 10 (by decide)).trans ((k424 10 (by decide)).trans ((k420 10 (by decide)).trans ((k416 10 (by decide)).trans ((k412 10 (by decide)).trans ((k408 10 (by decide)).trans ((k404 10 (by decide)).trans ((k400 10 (by decide)).trans arg0)))))))))))))),
        ((k452 11).trans ((k448 11 (by decide)).trans ((k444 11 (by decide)).trans ((k440 11 (by decide)).trans ((k436 11 (by decide)).trans ((k432 11 (by decide)).trans ((k428 11 (by decide)).trans ((k424 11 (by decide)).trans ((k420 11 (by decide)).trans ((k416 11 (by decide)).trans ((k412 11 (by decide)).trans ((k408 11 (by decide)).trans ((k404 11 (by decide)).trans ((k400 11 (by decide)).trans arg1)))))))))))))),
        ((k452 15).trans ((k448 15 (by decide)).trans ((k444 15 (by decide)).trans ((k440 15 (by decide)).trans ((k436 15 (by decide)).trans ((k432 15 (by decide)).trans ((k428 15 (by decide)).trans ((k424 15 (by decide)).trans ((k420 15 (by decide)).trans ((k416 15 (by decide)).trans ((k412 15 (by decide)).trans ((k408 15 (by decide)).trans ((k404 15 (by decide)).trans ((k400 15 (by decide)).trans arg2)))))))))))))),
        ((k452 12).trans ((k448 12 (by decide)).trans ((k444 12 (by decide)).trans ((k440 12 (by decide)).trans ((k436 12 (by decide)).trans ((k432 12 (by decide)).trans ((k428 12 (by decide)).trans ((k424 12 (by decide)).trans ((k420 12 (by decide)).trans ((k416 12 (by decide)).trans ((k412 12 (by decide)).trans ((k408 12 (by decide)).trans ((k404 12 (by decide)).trans ((k400 12 (by decide)).trans arg3)))))))))))))),
        ((m452.trans (m448.trans (m444.trans (m440.trans (m436.trans (m432.trans (m428.trans (m424.trans (m420.trans (m416.trans (m412.trans (m408.trans (m404.trans m400)))))))))))))).trans mem⟩,
      (p400.join (p404.join (p408.join (p412.join (p416.join (p420.join (p424.join (p428.join (p432.join (p436.join (p440.join (p444.join (p448.join p452)))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p452,k452,m452⟩ := jumpStep h452 (by decide) (by decide) (br 7 28 412 .BLTU) (tailWide (by decide) (by decide)) (decode452 _ _ h452.ready.board)
      (lantern_store_size.retireBltu _ _ h452.ready.agree h452.ready.board 7 28 (412) (by apply access0_of_mod2; change (s452.pc + addr 412).toNat%2 = 0;rw [h452.ready.pc,BitVec.add_assoc,addrPlus,pcNat h452.ready.code (by decide)];have := h452.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s452.reg 7).toNat < (s452.reg 28).toNat) then ({s452 with pc := s452.pc + (412 : Addr)} : CPU) else cpuAdvance s452 4) = _
        simp only [decide_eq_true (show (s452.reg 7).toNat < (s452.reg 28).toNat by rw [((k448 7 (by decide)).trans ((k444 7 (by decide)).trans v440)),v448,addrNat (vp.wordsLt he),addrNat (need72 he vp vq.sizes.2)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h452.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m452.trans (m448.trans (m444.trans (m440.trans (m436.trans (m432.trans (m428.trans (m424.trans (m420.trans (m416.trans (m412.trans (m408.trans (m404.trans m400)))))))))))))).trans mem⟩,
      (p400.join (p404.join (p408.join (p412.join (p416.join (p420.join (p424.join (p428.join (p432.join (p436.join (p440.join (p444.join (p448.join p452)))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
