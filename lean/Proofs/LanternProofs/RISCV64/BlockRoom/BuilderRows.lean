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

theorem blockBuilderRows (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).builderRows s →
    ∃ t, (if a.room 88 96 a.growth.builders then (backend e m a).payments t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBuilderRows a .riscv64) := by
  intro s hb hs
  let s520 := s.cpu
  let u520 := s.sail
  obtain ⟨h520,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.builders
  have capacity : a.room 88 96 a.growth.builders ↔ (a.count 88+a.growth.builders)*12 ≤ a.space 88 / 8 := (wordCapacity a 88 12 a.growth.builders).symm
  simp only [capacity]
  obtain ⟨u524,s524,h524,p520,v520,k520,m520⟩ := loadInput ha he h520 (by decide) (by decide) 5 12 64 (by decide) (tailWide (by decide) (by decide)) (decode520 _ _ h520.ready.board)
    (he.bodyWord (by unfold Args.query;omega) (by have := vb.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [arg3];exact addrPlus _ 64) (a.growth.builders) (vb.buildersEq)
  obtain ⟨u528,s528,h528,p524,v524,k524,m524⟩ := loadInput ha he h524 (by decide) (by decide) 6 15 88 (by decide) (tailWide (by decide) (by decide)) (decode524 _ _ h524.ready.board)
    (he.tableWord 88 (by decide) (by decide)) (by rw [((k520 15 (by decide)).trans arg2)];exact addrPlus _ 88) (a.field 88) (he.layout 88 (by decide) (by decide))
  obtain ⟨u532,s532,h532,p528,v528,k528,m528⟩ := writeReg h528 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode528 _ _ h528.ready.board)
    (lantern_store_size.retireAdd _ _ h528.ready.agree h528.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 88)) (by change cpuPut (cpuAdvance s528 4) 6 (s528.reg 6 + s528.reg 10) = _;rw [v524,((k524 10 (by decide)).trans ((k520 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u536,s536,h536,p532,v532,k532,m532⟩ := loadInput ha he h532 (by decide) (by decide) 7 15 96 (by decide) (tailWide (by decide) (by decide)) (decode532 _ _ h532.ready.board)
    (he.tableWord 96 (by decide) (by decide)) (by rw [((k528 15 (by decide)).trans ((k524 15 (by decide)).trans ((k520 15 (by decide)).trans arg2)))];exact addrPlus _ 96) (a.field 96) (he.layout 96 (by decide) (by decide))
  obtain ⟨u540,s540,h540,p536,v536,k536,m536⟩ := writeReg h536 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode536 _ _ h536.ready.board)
    (lantern_store_size.retireAdd _ _ h536.ready.agree h536.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 96)) (by change cpuPut (cpuAdvance s536 4) 7 (s536.reg 7 + s536.reg 10) = _;rw [v532,((k532 10 (by decide)).trans ((k528 10 (by decide)).trans ((k524 10 (by decide)).trans ((k520 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u544,s544,h544,p540,v540,k540,m540⟩ := loadInput ha he h540 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode540 _ _ h540.ready.board)
    (vp.stop.word he) (by rw [v536];exact BitVec.add_zero _) (a.first 96) (vp.stop.value)
  obtain ⟨u548,s548,h548,p544,v544,k544,m544⟩ := loadInput ha he h544 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode544 _ _ h544.ready.board)
    (vp.start.word he) (by rw [((k540 6 (by decide)).trans ((k536 6 (by decide)).trans ((k532 6 (by decide)).trans v528)))];exact BitVec.add_zero _) (a.first 88) (vp.start.value)
  obtain ⟨u552,s552,h552,p548,v548,k548,m548⟩ := writeReg h548 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode548 _ _ h548.ready.board)
    (lantern_validator_room.retireSub _ _ h548.ready.agree h548.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 88)) (by change cpuPut (cpuAdvance s548 4) 7 (s548.reg 7 - s548.reg 28) = _;rw [((k544 7 (by decide)).trans v540),v544,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u556,s556,h556,p552,v552,k552,m552⟩ := loadInput ha he h552 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode552 _ _ h552.ready.board)
    (vp.word he) (by rw [((k548 6 (by decide)).trans ((k544 6 (by decide)).trans ((k540 6 (by decide)).trans ((k536 6 (by decide)).trans ((k532 6 (by decide)).trans v528)))))];exact addrPlus _ 8) (a.count 88) (vp.count)
  obtain ⟨u560,s560,h560,p556,v556,k556,m556⟩ := writeReg h556 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode556 _ _ h556.ready.board)
    (lantern_store_size.retireAdd _ _ h556.ready.agree h556.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 88+a.growth.builders)) (by change cpuPut (cpuAdvance s556 4) 28 (s556.reg 28 + s556.reg 5) = _;rw [v552,((k552 5 (by decide)).trans ((k548 5 (by decide)).trans ((k544 5 (by decide)).trans ((k540 5 (by decide)).trans ((k536 5 (by decide)).trans ((k532 5 (by decide)).trans ((k528 5 (by decide)).trans ((k524 5 (by decide)).trans v520)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u564,s564,h564,p560,v560,k560,m560⟩ := writeReg h560 (by decide) (by decide) (shift 7 7 3 .SRLI) (tailWide (by decide) (by decide)) (decode560 _ _ h560.ready.board)
    (lantern_store_size.retireSrl _ _ h560.ready.agree h560.ready.board 7 7 3) rfl 7 (by decide) (addr (a.space 88 / 8)) (by change cpuPut (cpuAdvance s560 4) 7 (s560.reg 7 >>> 3) = _;rw [((k556 7 (by decide)).trans ((k552 7 (by decide)).trans v548)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) rfl
  obtain ⟨u568,s568,h568,p564,v564,k564,m564⟩ := writeReg h564 (by decide) (by decide) (addi 6 0 12) (tailWide (by decide) (by decide)) (decode564 _ _ h564.ready.board)
    (lantern_store_size.retireAddi _ _ h564.ready.agree h564.ready.board _ _ _) rfl 6 (by decide) (addr 12) (rfl) rfl
  obtain ⟨u572,s572,h572,p568,v568,k568,m568⟩ := writeReg h568 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode568 _ _ h568.ready.board)
    (retireTimes h568.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 88+a.growth.builders)*12)) (by change cpuPut (cpuAdvance s568 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s568.reg 28) (s568.reg 6) .Low) = _;rw [((k564 28 (by decide)).trans ((k560 28 (by decide)).trans v556)),v564,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 88+a.growth.builders)*12 ≤ a.space 88 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨u576,s576,h576,p572,k572,m572⟩ := jumpStep h572 (by decide) (by decide) (br 7 28 292 .BLTU) (tailWide (by decide) (by decide)) (decode572 _ _ h572.ready.board)
      (lantern_store_size.retireBltu _ _ h572.ready.agree h572.ready.board 7 28 (292) (by apply access0_of_mod2; change (s572.pc + addr 292).toNat%2 = 0;rw [h572.ready.pc,BitVec.add_assoc,addrPlus,pcNat h572.ready.code (by decide)];have := h572.ready.code.aligned;omega)) 576 rfl (by
        change (if decide ((s572.reg 7).toNat < (s572.reg 28).toNat) then ({s572 with pc := s572.pc + (292 : Addr)} : CPU) else cpuAdvance s572 4) = _
        simp only [decide_eq_false (show ¬(s572.reg 7).toNat < (s572.reg 28).toNat by rw [((k568 7 (by decide)).trans ((k564 7 (by decide)).trans v560)),v568,addrNat (vp.wordsLt he),addrNat (need88 he vp vb.bound)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s572.pc + 4#64 = e.base + addr 576 := advanceAt h572.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u576,s576⟩,⟨h576,
        ((k572 10).trans ((k568 10 (by decide)).trans ((k564 10 (by decide)).trans ((k560 10 (by decide)).trans ((k556 10 (by decide)).trans ((k552 10 (by decide)).trans ((k548 10 (by decide)).trans ((k544 10 (by decide)).trans ((k540 10 (by decide)).trans ((k536 10 (by decide)).trans ((k532 10 (by decide)).trans ((k528 10 (by decide)).trans ((k524 10 (by decide)).trans ((k520 10 (by decide)).trans arg0)))))))))))))),
        ((k572 11).trans ((k568 11 (by decide)).trans ((k564 11 (by decide)).trans ((k560 11 (by decide)).trans ((k556 11 (by decide)).trans ((k552 11 (by decide)).trans ((k548 11 (by decide)).trans ((k544 11 (by decide)).trans ((k540 11 (by decide)).trans ((k536 11 (by decide)).trans ((k532 11 (by decide)).trans ((k528 11 (by decide)).trans ((k524 11 (by decide)).trans ((k520 11 (by decide)).trans arg1)))))))))))))),
        ((k572 15).trans ((k568 15 (by decide)).trans ((k564 15 (by decide)).trans ((k560 15 (by decide)).trans ((k556 15 (by decide)).trans ((k552 15 (by decide)).trans ((k548 15 (by decide)).trans ((k544 15 (by decide)).trans ((k540 15 (by decide)).trans ((k536 15 (by decide)).trans ((k532 15 (by decide)).trans ((k528 15 (by decide)).trans ((k524 15 (by decide)).trans ((k520 15 (by decide)).trans arg2)))))))))))))),
        ((m572.trans (m568.trans (m564.trans (m560.trans (m556.trans (m552.trans (m548.trans (m544.trans (m540.trans (m536.trans (m532.trans (m528.trans (m524.trans m520)))))))))))))).trans mem⟩,
      (p520.join (p524.join (p528.join (p532.join (p536.join (p540.join (p544.join (p548.join (p552.join (p556.join (p560.join (p564.join (p568.join p572)))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p572,k572,m572⟩ := jumpStep h572 (by decide) (by decide) (br 7 28 292 .BLTU) (tailWide (by decide) (by decide)) (decode572 _ _ h572.ready.board)
      (lantern_store_size.retireBltu _ _ h572.ready.agree h572.ready.board 7 28 (292) (by apply access0_of_mod2; change (s572.pc + addr 292).toNat%2 = 0;rw [h572.ready.pc,BitVec.add_assoc,addrPlus,pcNat h572.ready.code (by decide)];have := h572.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s572.reg 7).toNat < (s572.reg 28).toNat) then ({s572 with pc := s572.pc + (292 : Addr)} : CPU) else cpuAdvance s572 4) = _
        simp only [decide_eq_true (show (s572.reg 7).toNat < (s572.reg 28).toNat by rw [((k568 7 (by decide)).trans ((k564 7 (by decide)).trans v560)),v568,addrNat (vp.wordsLt he),addrNat (need88 he vp vb.bound)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h572.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m572.trans (m568.trans (m564.trans (m560.trans (m556.trans (m552.trans (m548.trans (m544.trans (m540.trans (m536.trans (m532.trans (m528.trans (m524.trans m520)))))))))))))).trans mem⟩,
      (p520.join (p524.join (p528.join (p532.join (p536.join (p540.join (p544.join (p548.join (p552.join (p556.join (p560.join (p564.join (p568.join p572)))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
