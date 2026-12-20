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

theorem blockInactivity (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).inactivity s →
    ∃ t, (if a.room 40 8 a.extra then (backend e m a).execution t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksInactivity a .riscv64) := by
  intro s hl hp hs
  let s264 := s.cpu
  let u264 := s.sail
  obtain ⟨h264,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.inactivity hp)
  have capacity : a.room 40 8 a.extra ↔ (a.count 40+a.extra)*8 ≤ a.space 40 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨u268,s268,h268,p264,v264,k264,m264⟩ := loadInput ha he h264 (by decide) (by decide) 6 15 40 (by decide) (tailWide (by decide) (by decide)) (decode264 _ _ h264.ready.board)
    (he.tableWord 40 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 40) (a.field 40) (he.layout 40 (by decide) (by decide))
  obtain ⟨u272,s272,h272,p268,v268,k268,m268⟩ := writeReg h268 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode268 _ _ h268.ready.board)
    (lantern_store_size.retireAdd _ _ h268.ready.agree h268.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 40)) (by change cpuPut (cpuAdvance s268 4) 6 (s268.reg 6 + s268.reg 10) = _;rw [v264,((k264 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u276,s276,h276,p272,v272,k272,m272⟩ := loadInput ha he h272 (by decide) (by decide) 7 15 48 (by decide) (tailWide (by decide) (by decide)) (decode272 _ _ h272.ready.board)
    (he.tableWord 48 (by decide) (by decide)) (by rw [((k268 15 (by decide)).trans ((k264 15 (by decide)).trans arg2))];exact addrPlus _ 48) (a.field 48) (he.layout 48 (by decide) (by decide))
  obtain ⟨u280,s280,h280,p276,v276,k276,m276⟩ := writeReg h276 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode276 _ _ h276.ready.board)
    (lantern_store_size.retireAdd _ _ h276.ready.agree h276.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 48)) (by change cpuPut (cpuAdvance s276 4) 7 (s276.reg 7 + s276.reg 10) = _;rw [v272,((k272 10 (by decide)).trans ((k268 10 (by decide)).trans ((k264 10 (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u284,s284,h284,p280,v280,k280,m280⟩ := loadInput ha he h280 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode280 _ _ h280.ready.board)
    (vp.stop.word he) (by rw [v276];exact BitVec.add_zero _) (a.first 48) (vp.stop.value)
  obtain ⟨u288,s288,h288,p284,v284,k284,m284⟩ := loadInput ha he h284 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode284 _ _ h284.ready.board)
    (vp.start.word he) (by rw [((k280 6 (by decide)).trans ((k276 6 (by decide)).trans ((k272 6 (by decide)).trans v268)))];exact BitVec.add_zero _) (a.first 40) (vp.start.value)
  obtain ⟨u292,s292,h292,p288,v288,k288,m288⟩ := writeReg h288 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode288 _ _ h288.ready.board)
    (lantern_validator_room.retireSub _ _ h288.ready.agree h288.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 40)) (by change cpuPut (cpuAdvance s288 4) 7 (s288.reg 7 - s288.reg 28) = _;rw [((k284 7 (by decide)).trans v280),v284,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u296,s296,h296,p292,v292,k292,m292⟩ := loadInput ha he h292 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode292 _ _ h292.ready.board)
    (vp.word he) (by rw [((k288 6 (by decide)).trans ((k284 6 (by decide)).trans ((k280 6 (by decide)).trans ((k276 6 (by decide)).trans ((k272 6 (by decide)).trans v268)))))];exact addrPlus _ 8) (a.count 40) (vp.count)
  obtain ⟨u300,s300,h300,p296,v296,k296,m296⟩ := writeReg h296 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode296 _ _ h296.ready.board)
    (lantern_store_size.retireAdd _ _ h296.ready.agree h296.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 40+a.extra)) (by change cpuPut (cpuAdvance s296 4) 28 (s296.reg 28 + s296.reg 5) = _;rw [v292,((k292 5 (by decide)).trans ((k288 5 (by decide)).trans ((k284 5 (by decide)).trans ((k280 5 (by decide)).trans ((k276 5 (by decide)).trans ((k272 5 (by decide)).trans ((k268 5 (by decide)).trans ((k264 5 (by decide)).trans arg3)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u304,s304,h304,p300,v300,k300,m300⟩ := writeReg h300 (by decide) (by decide) (addi 6 0 8) (tailWide (by decide) (by decide)) (decode300 _ _ h300.ready.board)
    (lantern_store_size.retireAddi _ _ h300.ready.agree h300.ready.board _ _ _) rfl 6 (by decide) (addr 8) (rfl) rfl
  obtain ⟨u308,s308,h308,p304,v304,k304,m304⟩ := writeReg h304 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode304 _ _ h304.ready.board)
    (retireTimes h304.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 40+a.extra)*8)) (by change cpuPut (cpuAdvance s304 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s304.reg 28) (s304.reg 6) .Low) = _;rw [((k300 28 (by decide)).trans v296),v300,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 40+a.extra)*8 ≤ a.space 40
  · simp only [ite_eq_left ok]
    obtain ⟨u312,s312,h312,p308,k308,m308⟩ := jumpStep h308 (by decide) (by decide) (br 7 28 556 .BLTU) (tailWide (by decide) (by decide)) (decode308 _ _ h308.ready.board)
      (lantern_store_size.retireBltu _ _ h308.ready.agree h308.ready.board 7 28 (556) (by apply access0_of_mod2; change (s308.pc + addr 556).toNat%2 = 0;rw [h308.ready.pc,BitVec.add_assoc,addrPlus,pcNat h308.ready.code (by decide)];have := h308.ready.code.aligned;omega)) 312 rfl (by
        change (if decide ((s308.reg 7).toNat < (s308.reg 28).toNat) then ({s308 with pc := s308.pc + (556 : Addr)} : CPU) else cpuAdvance s308 4) = _
        simp only [decide_eq_false (show ¬(s308.reg 7).toNat < (s308.reg 28).toNat by rw [((k304 7 (by decide)).trans ((k300 7 (by decide)).trans ((k296 7 (by decide)).trans ((k292 7 (by decide)).trans v288)))),v304,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=40) (n:=8) (by decide) (Or.inr hp) (by decide))];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s308.pc + 4#64 = e.base + addr 312 := advanceAt h308.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u312,s312⟩,⟨h312,
        ((k308 10).trans ((k304 10 (by decide)).trans ((k300 10 (by decide)).trans ((k296 10 (by decide)).trans ((k292 10 (by decide)).trans ((k288 10 (by decide)).trans ((k284 10 (by decide)).trans ((k280 10 (by decide)).trans ((k276 10 (by decide)).trans ((k272 10 (by decide)).trans ((k268 10 (by decide)).trans ((k264 10 (by decide)).trans arg0)))))))))))),
        ((k308 11).trans ((k304 11 (by decide)).trans ((k300 11 (by decide)).trans ((k296 11 (by decide)).trans ((k292 11 (by decide)).trans ((k288 11 (by decide)).trans ((k284 11 (by decide)).trans ((k280 11 (by decide)).trans ((k276 11 (by decide)).trans ((k272 11 (by decide)).trans ((k268 11 (by decide)).trans ((k264 11 (by decide)).trans arg1)))))))))))),
        ((k308 15).trans ((k304 15 (by decide)).trans ((k300 15 (by decide)).trans ((k296 15 (by decide)).trans ((k292 15 (by decide)).trans ((k288 15 (by decide)).trans ((k284 15 (by decide)).trans ((k280 15 (by decide)).trans ((k276 15 (by decide)).trans ((k272 15 (by decide)).trans ((k268 15 (by decide)).trans ((k264 15 (by decide)).trans arg2)))))))))))),
        ((k308 5).trans ((k304 5 (by decide)).trans ((k300 5 (by decide)).trans ((k296 5 (by decide)).trans ((k292 5 (by decide)).trans ((k288 5 (by decide)).trans ((k284 5 (by decide)).trans ((k280 5 (by decide)).trans ((k276 5 (by decide)).trans ((k272 5 (by decide)).trans ((k268 5 (by decide)).trans ((k264 5 (by decide)).trans arg3)))))))))))),
        ((m308.trans (m304.trans (m300.trans (m296.trans (m292.trans (m288.trans (m284.trans (m280.trans (m276.trans (m272.trans (m268.trans m264)))))))))))).trans mem⟩,
      (p264.join (p268.join (p272.join (p276.join (p280.join (p284.join (p288.join (p292.join (p296.join (p300.join (p304.join p308)))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p308,k308,m308⟩ := jumpStep h308 (by decide) (by decide) (br 7 28 556 .BLTU) (tailWide (by decide) (by decide)) (decode308 _ _ h308.ready.board)
      (lantern_store_size.retireBltu _ _ h308.ready.agree h308.ready.board 7 28 (556) (by apply access0_of_mod2; change (s308.pc + addr 556).toNat%2 = 0;rw [h308.ready.pc,BitVec.add_assoc,addrPlus,pcNat h308.ready.code (by decide)];have := h308.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s308.reg 7).toNat < (s308.reg 28).toNat) then ({s308 with pc := s308.pc + (556 : Addr)} : CPU) else cpuAdvance s308 4) = _
        simp only [decide_eq_true (show (s308.reg 7).toNat < (s308.reg 28).toNat by rw [((k304 7 (by decide)).trans ((k300 7 (by decide)).trans ((k296 7 (by decide)).trans ((k292 7 (by decide)).trans v288)))),v304,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=40) (n:=8) (by decide) (Or.inr hp) (by decide))];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h308.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m308.trans (m304.trans (m300.trans (m296.trans (m292.trans (m288.trans (m284.trans (m280.trans (m276.trans (m272.trans (m268.trans m264)))))))))))).trans mem⟩,
      (p264.join (p268.join (p272.join (p276.join (p280.join (p284.join (p288.join (p292.join (p296.join (p300.join (p304.join p308)))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
