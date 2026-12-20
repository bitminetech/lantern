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

theorem blockConsolidations (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).consolidations s →
    ∃ t, (if a.room 80 16 a.growth.consolidations then (backend e m a).builders t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksConsolidations a .riscv64) := by
  intro s hq hs
  let s456 := s.cpu
  let u456 := s.sail
  obtain ⟨h456,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.consolidations
  have capacity : a.room 80 16 a.growth.consolidations ↔ (a.count 80+a.growth.consolidations)*2 ≤ a.space 80 / 8 := (wordCapacity a 80 2 a.growth.consolidations).symm
  simp only [capacity]
  obtain ⟨u460,s460,h460,p456,v456,k456,m456⟩ := loadInput ha he h456 (by decide) (by decide) 5 12 48 (by decide) (tailWide (by decide) (by decide)) (decode456 _ _ h456.ready.board)
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [arg3];exact addrPlus _ 48) (a.growth.consolidations) (vq.cons)
  obtain ⟨u464,s464,h464,p460,v460,k460,m460⟩ := loadInput ha he h460 (by decide) (by decide) 6 15 80 (by decide) (tailWide (by decide) (by decide)) (decode460 _ _ h460.ready.board)
    (he.tableWord 80 (by decide) (by decide)) (by rw [((k456 15 (by decide)).trans arg2)];exact addrPlus _ 80) (a.field 80) (he.layout 80 (by decide) (by decide))
  obtain ⟨u468,s468,h468,p464,v464,k464,m464⟩ := writeReg h464 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode464 _ _ h464.ready.board)
    (lantern_store_size.retireAdd _ _ h464.ready.agree h464.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 80)) (by change cpuPut (cpuAdvance s464 4) 6 (s464.reg 6 + s464.reg 10) = _;rw [v460,((k460 10 (by decide)).trans ((k456 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u472,s472,h472,p468,v468,k468,m468⟩ := loadInput ha he h468 (by decide) (by decide) 7 15 88 (by decide) (tailWide (by decide) (by decide)) (decode468 _ _ h468.ready.board)
    (he.tableWord 88 (by decide) (by decide)) (by rw [((k464 15 (by decide)).trans ((k460 15 (by decide)).trans ((k456 15 (by decide)).trans arg2)))];exact addrPlus _ 88) (a.field 88) (he.layout 88 (by decide) (by decide))
  obtain ⟨u476,s476,h476,p472,v472,k472,m472⟩ := writeReg h472 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode472 _ _ h472.ready.board)
    (lantern_store_size.retireAdd _ _ h472.ready.agree h472.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 88)) (by change cpuPut (cpuAdvance s472 4) 7 (s472.reg 7 + s472.reg 10) = _;rw [v468,((k468 10 (by decide)).trans ((k464 10 (by decide)).trans ((k460 10 (by decide)).trans ((k456 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u480,s480,h480,p476,v476,k476,m476⟩ := loadInput ha he h476 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode476 _ _ h476.ready.board)
    (vp.stop.word he) (by rw [v472];exact BitVec.add_zero _) (a.first 88) (vp.stop.value)
  obtain ⟨u484,s484,h484,p480,v480,k480,m480⟩ := loadInput ha he h480 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode480 _ _ h480.ready.board)
    (vp.start.word he) (by rw [((k476 6 (by decide)).trans ((k472 6 (by decide)).trans ((k468 6 (by decide)).trans v464)))];exact BitVec.add_zero _) (a.first 80) (vp.start.value)
  obtain ⟨u488,s488,h488,p484,v484,k484,m484⟩ := writeReg h484 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode484 _ _ h484.ready.board)
    (lantern_validator_room.retireSub _ _ h484.ready.agree h484.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 80)) (by change cpuPut (cpuAdvance s484 4) 7 (s484.reg 7 - s484.reg 28) = _;rw [((k480 7 (by decide)).trans v476),v480,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u492,s492,h492,p488,v488,k488,m488⟩ := loadInput ha he h488 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode488 _ _ h488.ready.board)
    (vp.word he) (by rw [((k484 6 (by decide)).trans ((k480 6 (by decide)).trans ((k476 6 (by decide)).trans ((k472 6 (by decide)).trans ((k468 6 (by decide)).trans v464)))))];exact addrPlus _ 8) (a.count 80) (vp.count)
  obtain ⟨u496,s496,h496,p492,v492,k492,m492⟩ := writeReg h492 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode492 _ _ h492.ready.board)
    (lantern_store_size.retireAdd _ _ h492.ready.agree h492.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 80+a.growth.consolidations)) (by change cpuPut (cpuAdvance s492 4) 28 (s492.reg 28 + s492.reg 5) = _;rw [v488,((k488 5 (by decide)).trans ((k484 5 (by decide)).trans ((k480 5 (by decide)).trans ((k476 5 (by decide)).trans ((k472 5 (by decide)).trans ((k468 5 (by decide)).trans ((k464 5 (by decide)).trans ((k460 5 (by decide)).trans v456)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u500,s500,h500,p496,v496,k496,m496⟩ := writeReg h496 (by decide) (by decide) (shift 7 7 3 .SRLI) (tailWide (by decide) (by decide)) (decode496 _ _ h496.ready.board)
    (lantern_store_size.retireSrl _ _ h496.ready.agree h496.ready.board 7 7 3) rfl 7 (by decide) (addr (a.space 80 / 8)) (by change cpuPut (cpuAdvance s496 4) 7 (s496.reg 7 >>> 3) = _;rw [((k492 7 (by decide)).trans ((k488 7 (by decide)).trans v484)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) rfl
  obtain ⟨u504,s504,h504,p500,v500,k500,m500⟩ := writeReg h500 (by decide) (by decide) (addi 6 0 2) (tailWide (by decide) (by decide)) (decode500 _ _ h500.ready.board)
    (lantern_store_size.retireAddi _ _ h500.ready.agree h500.ready.board _ _ _) rfl 6 (by decide) (addr 2) (rfl) rfl
  obtain ⟨u508,s508,h508,p504,v504,k504,m504⟩ := writeReg h504 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode504 _ _ h504.ready.board)
    (retireTimes h504.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 80+a.growth.consolidations)*2)) (by change cpuPut (cpuAdvance s504 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s504.reg 28) (s504.reg 6) .Low) = _;rw [((k500 28 (by decide)).trans ((k496 28 (by decide)).trans v492)),v500,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 80+a.growth.consolidations)*2 ≤ a.space 80 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨u512,s512,h512,p508,k508,m508⟩ := jumpStep h508 (by decide) (by decide) (br 7 28 356 .BLTU) (tailWide (by decide) (by decide)) (decode508 _ _ h508.ready.board)
      (lantern_store_size.retireBltu _ _ h508.ready.agree h508.ready.board 7 28 (356) (by apply access0_of_mod2; change (s508.pc + addr 356).toNat%2 = 0;rw [h508.ready.pc,BitVec.add_assoc,addrPlus,pcNat h508.ready.code (by decide)];have := h508.ready.code.aligned;omega)) 512 rfl (by
        change (if decide ((s508.reg 7).toNat < (s508.reg 28).toNat) then ({s508 with pc := s508.pc + (356 : Addr)} : CPU) else cpuAdvance s508 4) = _
        simp only [decide_eq_false (show ¬(s508.reg 7).toNat < (s508.reg 28).toNat by rw [((k504 7 (by decide)).trans ((k500 7 (by decide)).trans v496)),v504,addrNat (vp.wordsLt he),addrNat (need80 he vp (by have := vq.sizes.1;unfold Args.pending at this;omega))];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s508.pc + 4#64 = e.base + addr 512 := advanceAt h508.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u512,s512⟩,⟨h512,
        ((k508 10).trans ((k504 10 (by decide)).trans ((k500 10 (by decide)).trans ((k496 10 (by decide)).trans ((k492 10 (by decide)).trans ((k488 10 (by decide)).trans ((k484 10 (by decide)).trans ((k480 10 (by decide)).trans ((k476 10 (by decide)).trans ((k472 10 (by decide)).trans ((k468 10 (by decide)).trans ((k464 10 (by decide)).trans ((k460 10 (by decide)).trans ((k456 10 (by decide)).trans arg0)))))))))))))),
        ((k508 11).trans ((k504 11 (by decide)).trans ((k500 11 (by decide)).trans ((k496 11 (by decide)).trans ((k492 11 (by decide)).trans ((k488 11 (by decide)).trans ((k484 11 (by decide)).trans ((k480 11 (by decide)).trans ((k476 11 (by decide)).trans ((k472 11 (by decide)).trans ((k468 11 (by decide)).trans ((k464 11 (by decide)).trans ((k460 11 (by decide)).trans ((k456 11 (by decide)).trans arg1)))))))))))))),
        ((k508 15).trans ((k504 15 (by decide)).trans ((k500 15 (by decide)).trans ((k496 15 (by decide)).trans ((k492 15 (by decide)).trans ((k488 15 (by decide)).trans ((k484 15 (by decide)).trans ((k480 15 (by decide)).trans ((k476 15 (by decide)).trans ((k472 15 (by decide)).trans ((k468 15 (by decide)).trans ((k464 15 (by decide)).trans ((k460 15 (by decide)).trans ((k456 15 (by decide)).trans arg2)))))))))))))),
        ((k508 12).trans ((k504 12 (by decide)).trans ((k500 12 (by decide)).trans ((k496 12 (by decide)).trans ((k492 12 (by decide)).trans ((k488 12 (by decide)).trans ((k484 12 (by decide)).trans ((k480 12 (by decide)).trans ((k476 12 (by decide)).trans ((k472 12 (by decide)).trans ((k468 12 (by decide)).trans ((k464 12 (by decide)).trans ((k460 12 (by decide)).trans ((k456 12 (by decide)).trans arg3)))))))))))))),
        ((m508.trans (m504.trans (m500.trans (m496.trans (m492.trans (m488.trans (m484.trans (m480.trans (m476.trans (m472.trans (m468.trans (m464.trans (m460.trans m456)))))))))))))).trans mem⟩,
      (p456.join (p460.join (p464.join (p468.join (p472.join (p476.join (p480.join (p484.join (p488.join (p492.join (p496.join (p500.join (p504.join p508)))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p508,k508,m508⟩ := jumpStep h508 (by decide) (by decide) (br 7 28 356 .BLTU) (tailWide (by decide) (by decide)) (decode508 _ _ h508.ready.board)
      (lantern_store_size.retireBltu _ _ h508.ready.agree h508.ready.board 7 28 (356) (by apply access0_of_mod2; change (s508.pc + addr 356).toNat%2 = 0;rw [h508.ready.pc,BitVec.add_assoc,addrPlus,pcNat h508.ready.code (by decide)];have := h508.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s508.reg 7).toNat < (s508.reg 28).toNat) then ({s508 with pc := s508.pc + (356 : Addr)} : CPU) else cpuAdvance s508 4) = _
        simp only [decide_eq_true (show (s508.reg 7).toNat < (s508.reg 28).toNat by rw [((k504 7 (by decide)).trans ((k500 7 (by decide)).trans v496)),v504,addrNat (vp.wordsLt he),addrNat (need80 he vp (by have := vq.sizes.1;unfold Args.pending at this;omega))];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h508.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m508.trans (m504.trans (m500.trans (m496.trans (m492.trans (m488.trans (m484.trans (m480.trans (m476.trans (m472.trans (m468.trans (m464.trans (m460.trans m456)))))))))))))).trans mem⟩,
      (p456.join (p460.join (p464.join (p468.join (p472.join (p476.join (p480.join (p484.join (p488.join (p492.join (p496.join (p500.join (p504.join p508)))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
