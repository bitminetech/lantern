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

theorem blockRegistry (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).registry s →
    ∃ t, (if a.room 8 128 a.extra then (backend e m a).balances t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksRegistry a .riscv64) := by
  intro s hl hs
  let s76 := s.cpu
  let u76 := s.sail
  obtain ⟨h76,arg0,arg1,arg2,mem⟩ := hs
  have vr := he.registry hl
  have vp := vr.validators
  have capacity : a.room 8 128 a.extra ↔ (a.count 8+a.extra)*128 ≤ a.space 8 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨u80,s80,h80,p76,v76,k76,m76⟩ := loadInput ha he h76 (by decide) (by decide) 5 11 264 (by decide) (tailWide (by decide) (by decide)) (decode76 _ _ h76.ready.board)
    (he.bodyWord (p:=a.body+264) (by omega) (by have := he.bodyHeader;omega) (by have := he.bodyAligned;omega)) (by rw [arg1];exact addrPlus _ 264) (a.extra) (show u64At m (a.body+264) = a.extra from (by rw [Args.extra,ite_eq_left hl];exact vr.deposits))
  obtain ⟨u84,s84,h84,p80,v80,k80,m80⟩ := loadInput ha he h80 (by decide) (by decide) 6 15 8 (by decide) (tailWide (by decide) (by decide)) (decode80 _ _ h80.ready.board)
    (he.tableWord 8 (by decide) (by decide)) (by rw [((k76 15 (by decide)).trans arg2)];exact addrPlus _ 8) (a.field 8) (he.layout 8 (by decide) (by decide))
  obtain ⟨u88,s88,h88,p84,v84,k84,m84⟩ := writeReg h84 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode84 _ _ h84.ready.board)
    (lantern_store_size.retireAdd _ _ h84.ready.agree h84.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 8)) (by change cpuPut (cpuAdvance s84 4) 6 (s84.reg 6 + s84.reg 10) = _;rw [v80,((k80 10 (by decide)).trans ((k76 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u92,s92,h92,p88,v88,k88,m88⟩ := loadInput ha he h88 (by decide) (by decide) 7 15 16 (by decide) (tailWide (by decide) (by decide)) (decode88 _ _ h88.ready.board)
    (he.tableWord 16 (by decide) (by decide)) (by rw [((k84 15 (by decide)).trans ((k80 15 (by decide)).trans ((k76 15 (by decide)).trans arg2)))];exact addrPlus _ 16) (a.field 16) (he.layout 16 (by decide) (by decide))
  obtain ⟨u96,s96,h96,p92,v92,k92,m92⟩ := writeReg h92 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode92 _ _ h92.ready.board)
    (lantern_store_size.retireAdd _ _ h92.ready.agree h92.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 16)) (by change cpuPut (cpuAdvance s92 4) 7 (s92.reg 7 + s92.reg 10) = _;rw [v88,((k88 10 (by decide)).trans ((k84 10 (by decide)).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u100,s100,h100,p96,v96,k96,m96⟩ := loadInput ha he h96 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode96 _ _ h96.ready.board)
    (vp.stop.word he) (by rw [v92];exact BitVec.add_zero _) (a.first 16) (vp.stop.value)
  obtain ⟨u104,s104,h104,p100,v100,k100,m100⟩ := loadInput ha he h100 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode100 _ _ h100.ready.board)
    (vp.start.word he) (by rw [((k96 6 (by decide)).trans ((k92 6 (by decide)).trans ((k88 6 (by decide)).trans v84)))];exact BitVec.add_zero _) (a.first 8) (vp.start.value)
  obtain ⟨u108,s108,h108,p104,v104,k104,m104⟩ := writeReg h104 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode104 _ _ h104.ready.board)
    (lantern_validator_room.retireSub _ _ h104.ready.agree h104.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 8)) (by change cpuPut (cpuAdvance s104 4) 7 (s104.reg 7 - s104.reg 28) = _;rw [((k100 7 (by decide)).trans v96),v100,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u112,s112,h112,p108,v108,k108,m108⟩ := loadInput ha he h108 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode108 _ _ h108.ready.board)
    (vp.word he) (by rw [((k104 6 (by decide)).trans ((k100 6 (by decide)).trans ((k96 6 (by decide)).trans ((k92 6 (by decide)).trans ((k88 6 (by decide)).trans v84)))))];exact addrPlus _ 8) (a.count 8) (vp.count)
  obtain ⟨u116,s116,h116,p112,v112,k112,m112⟩ := writeReg h112 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode112 _ _ h112.ready.board)
    (lantern_store_size.retireAdd _ _ h112.ready.agree h112.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 8+a.extra)) (by change cpuPut (cpuAdvance s112 4) 28 (s112.reg 28 + s112.reg 5) = _;rw [v108,((k108 5 (by decide)).trans ((k104 5 (by decide)).trans ((k100 5 (by decide)).trans ((k96 5 (by decide)).trans ((k92 5 (by decide)).trans ((k88 5 (by decide)).trans ((k84 5 (by decide)).trans ((k80 5 (by decide)).trans v76)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u120,s120,h120,p116,v116,k116,m116⟩ := writeReg h116 (by decide) (by decide) (addi 6 0 128) (tailWide (by decide) (by decide)) (decode116 _ _ h116.ready.board)
    (lantern_store_size.retireAddi _ _ h116.ready.agree h116.ready.board _ _ _) rfl 6 (by decide) (addr 128) (rfl) rfl
  obtain ⟨u124,s124,h124,p120,v120,k120,m120⟩ := writeReg h120 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode120 _ _ h120.ready.board)
    (retireTimes h120.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 8+a.extra)*128)) (by change cpuPut (cpuAdvance s120 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s120.reg 28) (s120.reg 6) .Low) = _;rw [((k116 28 (by decide)).trans v112),v116,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 8+a.extra)*128 ≤ a.space 8
  · simp only [ite_eq_left ok]
    obtain ⟨u128,s128,h128,p124,k124,m124⟩ := jumpStep h124 (by decide) (by decide) (br 7 28 740 .BLTU) (tailWide (by decide) (by decide)) (decode124 _ _ h124.ready.board)
      (lantern_store_size.retireBltu _ _ h124.ready.agree h124.ready.board 7 28 (740) (by apply access0_of_mod2; change (s124.pc + addr 740).toNat%2 = 0;rw [h124.ready.pc,BitVec.add_assoc,addrPlus,pcNat h124.ready.code (by decide)];have := h124.ready.code.aligned;omega)) 128 rfl (by
        change (if decide ((s124.reg 7).toNat < (s124.reg 28).toNat) then ({s124 with pc := s124.pc + (740 : Addr)} : CPU) else cpuAdvance s124 4) = _
        simp only [decide_eq_false (show ¬(s124.reg 7).toNat < (s124.reg 28).toNat by rw [((k120 7 (by decide)).trans ((k116 7 (by decide)).trans ((k112 7 (by decide)).trans ((k108 7 (by decide)).trans v104)))),v120,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=8) (n:=128) (by decide) (Or.inl (by decide)) (by decide))];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s124.pc + 4#64 = e.base + addr 128 := advanceAt h124.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u128,s128⟩,⟨h128,
        ((k124 10).trans ((k120 10 (by decide)).trans ((k116 10 (by decide)).trans ((k112 10 (by decide)).trans ((k108 10 (by decide)).trans ((k104 10 (by decide)).trans ((k100 10 (by decide)).trans ((k96 10 (by decide)).trans ((k92 10 (by decide)).trans ((k88 10 (by decide)).trans ((k84 10 (by decide)).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans arg0))))))))))))),
        ((k124 11).trans ((k120 11 (by decide)).trans ((k116 11 (by decide)).trans ((k112 11 (by decide)).trans ((k108 11 (by decide)).trans ((k104 11 (by decide)).trans ((k100 11 (by decide)).trans ((k96 11 (by decide)).trans ((k92 11 (by decide)).trans ((k88 11 (by decide)).trans ((k84 11 (by decide)).trans ((k80 11 (by decide)).trans ((k76 11 (by decide)).trans arg1))))))))))))),
        ((k124 15).trans ((k120 15 (by decide)).trans ((k116 15 (by decide)).trans ((k112 15 (by decide)).trans ((k108 15 (by decide)).trans ((k104 15 (by decide)).trans ((k100 15 (by decide)).trans ((k96 15 (by decide)).trans ((k92 15 (by decide)).trans ((k88 15 (by decide)).trans ((k84 15 (by decide)).trans ((k80 15 (by decide)).trans ((k76 15 (by decide)).trans arg2))))))))))))),
        ((k124 5).trans ((k120 5 (by decide)).trans ((k116 5 (by decide)).trans ((k112 5 (by decide)).trans ((k108 5 (by decide)).trans ((k104 5 (by decide)).trans ((k100 5 (by decide)).trans ((k96 5 (by decide)).trans ((k92 5 (by decide)).trans ((k88 5 (by decide)).trans ((k84 5 (by decide)).trans ((k80 5 (by decide)).trans v76)))))))))))),
        ((m124.trans (m120.trans (m116.trans (m112.trans (m108.trans (m104.trans (m100.trans (m96.trans (m92.trans (m88.trans (m84.trans (m80.trans m76))))))))))))).trans mem⟩,
      (p76.join (p80.join (p84.join (p88.join (p92.join (p96.join (p100.join (p104.join (p108.join (p112.join (p116.join (p120.join p124))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p124,k124,m124⟩ := jumpStep h124 (by decide) (by decide) (br 7 28 740 .BLTU) (tailWide (by decide) (by decide)) (decode124 _ _ h124.ready.board)
      (lantern_store_size.retireBltu _ _ h124.ready.agree h124.ready.board 7 28 (740) (by apply access0_of_mod2; change (s124.pc + addr 740).toNat%2 = 0;rw [h124.ready.pc,BitVec.add_assoc,addrPlus,pcNat h124.ready.code (by decide)];have := h124.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s124.reg 7).toNat < (s124.reg 28).toNat) then ({s124 with pc := s124.pc + (740 : Addr)} : CPU) else cpuAdvance s124 4) = _
        simp only [decide_eq_true (show (s124.reg 7).toNat < (s124.reg 28).toNat by rw [((k120 7 (by decide)).trans ((k116 7 (by decide)).trans ((k112 7 (by decide)).trans ((k108 7 (by decide)).trans v104)))),v120,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=8) (n:=128) (by decide) (Or.inl (by decide)) (by decide))];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h124.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m124.trans (m120.trans (m116.trans (m112.trans (m108.trans (m104.trans (m100.trans (m96.trans (m92.trans (m88.trans (m84.trans (m80.trans m76))))))))))))).trans mem⟩,
      (p76.join (p80.join (p84.join (p88.join (p92.join (p96.join (p100.join (p104.join (p108.join (p112.join (p116.join (p120.join p124))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
