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

theorem blockDeposits (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).deposits s →
    ∃ t, (if a.room 64 192 a.pending then (backend e m a).withdrawals t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksDeposits a .riscv64) := by
  intro s hq hs
  let s320 := s.cpu
  let u320 := s.sail
  obtain ⟨h320,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.deposits
  have capacity : a.room 64 192 a.pending ↔ (a.count 64+a.pending)*24 ≤ a.space 64 / 8 := (wordCapacity a 64 24 a.pending).symm
  simp only [capacity]
  obtain ⟨u324,s324,h324,p320,v320,k320,m320⟩ := writeReg h320 (by decide) (by decide) (alu 12 12 11 .ADD) (tailWide (by decide) (by decide)) (decode320 _ _ h320.ready.board)
    (lantern_store_size.retireAdd _ _ h320.ready.agree h320.ready.board _ _ _) rfl 12 (by decide) (addr (a.body+a.field 56)) (by change cpuPut (cpuAdvance s320 4) 12 (s320.reg 12 + s320.reg 11) = _;rw [arg4,arg1,BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u328,s328,h328,p324,v324,k324,m324⟩ := loadInput ha he h324 (by decide) (by decide) 12 12 0 (by decide) (tailWide (by decide) (by decide)) (decode324 _ _ h324.ready.board)
    (he.bodyWord (by omega) (by have := vq.field;omega) (by have := he.bodyAligned;have := vq.aligned;omega)) (by rw [v320];exact BitVec.add_zero _) (a.requestOffset) (vq.offset)
  obtain ⟨u332,s332,h332,p328,v328,k328,m328⟩ := writeReg h328 (by decide) (by decide) (alu 12 12 11 .ADD) (tailWide (by decide) (by decide)) (decode328 _ _ h328.ready.board)
    (lantern_store_size.retireAdd _ _ h328.ready.agree h328.ready.board _ _ _) rfl 12 (by decide) (addr (a.query)) (by change cpuPut (cpuAdvance s328 4) 12 (s328.reg 12 + s328.reg 11) = _;rw [v324,((k324 11 (by decide)).trans ((k320 11 (by decide)).trans arg1)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u336,s336,h336,p332,v332,k332,m332⟩ := loadInput ha he h332 (by decide) (by decide) 6 12 16 (by decide) (tailWide (by decide) (by decide)) (decode332 _ _ h332.ready.board)
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [v328];exact addrPlus _ 16) (a.growth.requests) (vq.dep)
  obtain ⟨u340,s340,h340,p336,v336,k336,m336⟩ := writeReg h336 (by decide) (by decide) (alu 5 5 6 .ADD) (tailWide (by decide) (by decide)) (decode336 _ _ h336.ready.board)
    (lantern_store_size.retireAdd _ _ h336.ready.agree h336.ready.board _ _ _) rfl 5 (by decide) (addr (a.extra+a.growth.requests)) (by change cpuPut (cpuAdvance s336 4) 5 (s336.reg 5 + s336.reg 6) = _;rw [((k332 5 (by decide)).trans ((k328 5 (by decide)).trans ((k324 5 (by decide)).trans ((k320 5 (by decide)).trans arg3)))),v332,addrPlus] <;> rfl) rfl
  obtain ⟨u344,s344,h344,p340,v340,k340,m340⟩ := loadInput ha he h340 (by decide) (by decide) 6 12 48 (by decide) (tailWide (by decide) (by decide)) (decode340 _ _ h340.ready.board)
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [((k336 12 (by decide)).trans ((k332 12 (by decide)).trans v328))];exact addrPlus _ 48) (a.growth.consolidations) (vq.cons)
  obtain ⟨u348,s348,h348,p344,v344,k344,m344⟩ := writeReg h344 (by decide) (by decide) (alu 5 5 6 .ADD) (tailWide (by decide) (by decide)) (decode344 _ _ h344.ready.board)
    (lantern_store_size.retireAdd _ _ h344.ready.agree h344.ready.board _ _ _) rfl 5 (by decide) (addr (a.pending)) (by change cpuPut (cpuAdvance s344 4) 5 (s344.reg 5 + s344.reg 6) = _;rw [((k340 5 (by decide)).trans v336),v340,addrPlus] <;> rfl) rfl
  obtain ⟨u352,s352,h352,p348,v348,k348,m348⟩ := loadInput ha he h348 (by decide) (by decide) 6 15 64 (by decide) (tailWide (by decide) (by decide)) (decode348 _ _ h348.ready.board)
    (he.tableWord 64 (by decide) (by decide)) (by rw [((k344 15 (by decide)).trans ((k340 15 (by decide)).trans ((k336 15 (by decide)).trans ((k332 15 (by decide)).trans ((k328 15 (by decide)).trans ((k324 15 (by decide)).trans ((k320 15 (by decide)).trans arg2)))))))];exact addrPlus _ 64) (a.field 64) (he.layout 64 (by decide) (by decide))
  obtain ⟨u356,s356,h356,p352,v352,k352,m352⟩ := writeReg h352 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode352 _ _ h352.ready.board)
    (lantern_store_size.retireAdd _ _ h352.ready.agree h352.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 64)) (by change cpuPut (cpuAdvance s352 4) 6 (s352.reg 6 + s352.reg 10) = _;rw [v348,((k348 10 (by decide)).trans ((k344 10 (by decide)).trans ((k340 10 (by decide)).trans ((k336 10 (by decide)).trans ((k332 10 (by decide)).trans ((k328 10 (by decide)).trans ((k324 10 (by decide)).trans ((k320 10 (by decide)).trans arg0)))))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u360,s360,h360,p356,v356,k356,m356⟩ := loadInput ha he h356 (by decide) (by decide) 7 15 72 (by decide) (tailWide (by decide) (by decide)) (decode356 _ _ h356.ready.board)
    (he.tableWord 72 (by decide) (by decide)) (by rw [((k352 15 (by decide)).trans ((k348 15 (by decide)).trans ((k344 15 (by decide)).trans ((k340 15 (by decide)).trans ((k336 15 (by decide)).trans ((k332 15 (by decide)).trans ((k328 15 (by decide)).trans ((k324 15 (by decide)).trans ((k320 15 (by decide)).trans arg2)))))))))];exact addrPlus _ 72) (a.field 72) (he.layout 72 (by decide) (by decide))
  obtain ⟨u364,s364,h364,p360,v360,k360,m360⟩ := writeReg h360 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode360 _ _ h360.ready.board)
    (lantern_store_size.retireAdd _ _ h360.ready.agree h360.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 72)) (by change cpuPut (cpuAdvance s360 4) 7 (s360.reg 7 + s360.reg 10) = _;rw [v356,((k356 10 (by decide)).trans ((k352 10 (by decide)).trans ((k348 10 (by decide)).trans ((k344 10 (by decide)).trans ((k340 10 (by decide)).trans ((k336 10 (by decide)).trans ((k332 10 (by decide)).trans ((k328 10 (by decide)).trans ((k324 10 (by decide)).trans ((k320 10 (by decide)).trans arg0)))))))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u368,s368,h368,p364,v364,k364,m364⟩ := loadInput ha he h364 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode364 _ _ h364.ready.board)
    (vp.stop.word he) (by rw [v360];exact BitVec.add_zero _) (a.first 72) (vp.stop.value)
  obtain ⟨u372,s372,h372,p368,v368,k368,m368⟩ := loadInput ha he h368 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode368 _ _ h368.ready.board)
    (vp.start.word he) (by rw [((k364 6 (by decide)).trans ((k360 6 (by decide)).trans ((k356 6 (by decide)).trans v352)))];exact BitVec.add_zero _) (a.first 64) (vp.start.value)
  obtain ⟨u376,s376,h376,p372,v372,k372,m372⟩ := writeReg h372 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode372 _ _ h372.ready.board)
    (lantern_validator_room.retireSub _ _ h372.ready.agree h372.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 64)) (by change cpuPut (cpuAdvance s372 4) 7 (s372.reg 7 - s372.reg 28) = _;rw [((k368 7 (by decide)).trans v364),v368,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u380,s380,h380,p376,v376,k376,m376⟩ := loadInput ha he h376 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode376 _ _ h376.ready.board)
    (vp.word he) (by rw [((k372 6 (by decide)).trans ((k368 6 (by decide)).trans ((k364 6 (by decide)).trans ((k360 6 (by decide)).trans ((k356 6 (by decide)).trans v352)))))];exact addrPlus _ 8) (a.count 64) (vp.count)
  obtain ⟨u384,s384,h384,p380,v380,k380,m380⟩ := writeReg h380 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode380 _ _ h380.ready.board)
    (lantern_store_size.retireAdd _ _ h380.ready.agree h380.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 64+a.pending)) (by change cpuPut (cpuAdvance s380 4) 28 (s380.reg 28 + s380.reg 5) = _;rw [v376,((k376 5 (by decide)).trans ((k372 5 (by decide)).trans ((k368 5 (by decide)).trans ((k364 5 (by decide)).trans ((k360 5 (by decide)).trans ((k356 5 (by decide)).trans ((k352 5 (by decide)).trans ((k348 5 (by decide)).trans v344)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u388,s388,h388,p384,v384,k384,m384⟩ := writeReg h384 (by decide) (by decide) (shift 7 7 3 .SRLI) (tailWide (by decide) (by decide)) (decode384 _ _ h384.ready.board)
    (lantern_store_size.retireSrl _ _ h384.ready.agree h384.ready.board 7 7 3) rfl 7 (by decide) (addr (a.space 64 / 8)) (by change cpuPut (cpuAdvance s384 4) 7 (s384.reg 7 >>> 3) = _;rw [((k380 7 (by decide)).trans ((k376 7 (by decide)).trans v372)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) rfl
  obtain ⟨u392,s392,h392,p388,v388,k388,m388⟩ := writeReg h388 (by decide) (by decide) (addi 6 0 24) (tailWide (by decide) (by decide)) (decode388 _ _ h388.ready.board)
    (lantern_store_size.retireAddi _ _ h388.ready.agree h388.ready.board _ _ _) rfl 6 (by decide) (addr 24) (rfl) rfl
  obtain ⟨u396,s396,h396,p392,v392,k392,m392⟩ := writeReg h392 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode392 _ _ h392.ready.board)
    (retireTimes h392.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 64+a.pending)*24)) (by change cpuPut (cpuAdvance s392 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s392.reg 28) (s392.reg 6) .Low) = _;rw [((k388 28 (by decide)).trans ((k384 28 (by decide)).trans v380)),v388,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 64+a.pending)*24 ≤ a.space 64 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨u400,s400,h400,p396,k396,m396⟩ := jumpStep h396 (by decide) (by decide) (br 7 28 468 .BLTU) (tailWide (by decide) (by decide)) (decode396 _ _ h396.ready.board)
      (lantern_store_size.retireBltu _ _ h396.ready.agree h396.ready.board 7 28 (468) (by apply access0_of_mod2; change (s396.pc + addr 468).toNat%2 = 0;rw [h396.ready.pc,BitVec.add_assoc,addrPlus,pcNat h396.ready.code (by decide)];have := h396.ready.code.aligned;omega)) 400 rfl (by
        change (if decide ((s396.reg 7).toNat < (s396.reg 28).toNat) then ({s396 with pc := s396.pc + (468 : Addr)} : CPU) else cpuAdvance s396 4) = _
        simp only [decide_eq_false (show ¬(s396.reg 7).toNat < (s396.reg 28).toNat by rw [((k392 7 (by decide)).trans ((k388 7 (by decide)).trans v384)),v392,addrNat (vp.wordsLt he),addrNat (need64 he vp vq.sizes.1)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s396.pc + 4#64 = e.base + addr 400 := advanceAt h396.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u400,s400⟩,⟨h400,
        ((k396 10).trans ((k392 10 (by decide)).trans ((k388 10 (by decide)).trans ((k384 10 (by decide)).trans ((k380 10 (by decide)).trans ((k376 10 (by decide)).trans ((k372 10 (by decide)).trans ((k368 10 (by decide)).trans ((k364 10 (by decide)).trans ((k360 10 (by decide)).trans ((k356 10 (by decide)).trans ((k352 10 (by decide)).trans ((k348 10 (by decide)).trans ((k344 10 (by decide)).trans ((k340 10 (by decide)).trans ((k336 10 (by decide)).trans ((k332 10 (by decide)).trans ((k328 10 (by decide)).trans ((k324 10 (by decide)).trans ((k320 10 (by decide)).trans arg0)))))))))))))))))))),
        ((k396 11).trans ((k392 11 (by decide)).trans ((k388 11 (by decide)).trans ((k384 11 (by decide)).trans ((k380 11 (by decide)).trans ((k376 11 (by decide)).trans ((k372 11 (by decide)).trans ((k368 11 (by decide)).trans ((k364 11 (by decide)).trans ((k360 11 (by decide)).trans ((k356 11 (by decide)).trans ((k352 11 (by decide)).trans ((k348 11 (by decide)).trans ((k344 11 (by decide)).trans ((k340 11 (by decide)).trans ((k336 11 (by decide)).trans ((k332 11 (by decide)).trans ((k328 11 (by decide)).trans ((k324 11 (by decide)).trans ((k320 11 (by decide)).trans arg1)))))))))))))))))))),
        ((k396 15).trans ((k392 15 (by decide)).trans ((k388 15 (by decide)).trans ((k384 15 (by decide)).trans ((k380 15 (by decide)).trans ((k376 15 (by decide)).trans ((k372 15 (by decide)).trans ((k368 15 (by decide)).trans ((k364 15 (by decide)).trans ((k360 15 (by decide)).trans ((k356 15 (by decide)).trans ((k352 15 (by decide)).trans ((k348 15 (by decide)).trans ((k344 15 (by decide)).trans ((k340 15 (by decide)).trans ((k336 15 (by decide)).trans ((k332 15 (by decide)).trans ((k328 15 (by decide)).trans ((k324 15 (by decide)).trans ((k320 15 (by decide)).trans arg2)))))))))))))))))))),
        ((k396 12).trans ((k392 12 (by decide)).trans ((k388 12 (by decide)).trans ((k384 12 (by decide)).trans ((k380 12 (by decide)).trans ((k376 12 (by decide)).trans ((k372 12 (by decide)).trans ((k368 12 (by decide)).trans ((k364 12 (by decide)).trans ((k360 12 (by decide)).trans ((k356 12 (by decide)).trans ((k352 12 (by decide)).trans ((k348 12 (by decide)).trans ((k344 12 (by decide)).trans ((k340 12 (by decide)).trans ((k336 12 (by decide)).trans ((k332 12 (by decide)).trans v328))))))))))))))))),
        ((m396.trans (m392.trans (m388.trans (m384.trans (m380.trans (m376.trans (m372.trans (m368.trans (m364.trans (m360.trans (m356.trans (m352.trans (m348.trans (m344.trans (m340.trans (m336.trans (m332.trans (m328.trans (m324.trans m320)))))))))))))))))))).trans mem⟩,
      (p320.join (p324.join (p328.join (p332.join (p336.join (p340.join (p344.join (p348.join (p352.join (p356.join (p360.join (p364.join (p368.join (p372.join (p376.join (p380.join (p384.join (p388.join (p392.join p396)))))))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p396,k396,m396⟩ := jumpStep h396 (by decide) (by decide) (br 7 28 468 .BLTU) (tailWide (by decide) (by decide)) (decode396 _ _ h396.ready.board)
      (lantern_store_size.retireBltu _ _ h396.ready.agree h396.ready.board 7 28 (468) (by apply access0_of_mod2; change (s396.pc + addr 468).toNat%2 = 0;rw [h396.ready.pc,BitVec.add_assoc,addrPlus,pcNat h396.ready.code (by decide)];have := h396.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s396.reg 7).toNat < (s396.reg 28).toNat) then ({s396 with pc := s396.pc + (468 : Addr)} : CPU) else cpuAdvance s396 4) = _
        simp only [decide_eq_true (show (s396.reg 7).toNat < (s396.reg 28).toNat by rw [((k392 7 (by decide)).trans ((k388 7 (by decide)).trans v384)),v392,addrNat (vp.wordsLt he),addrNat (need64 he vp vq.sizes.1)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h396.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m396.trans (m392.trans (m388.trans (m384.trans (m380.trans (m376.trans (m372.trans (m368.trans (m364.trans (m360.trans (m356.trans (m352.trans (m348.trans (m344.trans (m340.trans (m336.trans (m332.trans (m328.trans (m324.trans m320)))))))))))))))))))).trans mem⟩,
      (p320.join (p324.join (p328.join (p332.join (p336.join (p340.join (p344.join (p348.join (p352.join (p356.join (p360.join (p364.join (p368.join (p372.join (p376.join (p380.join (p384.join (p388.join (p392.join p396)))))))))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
