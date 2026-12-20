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

theorem blockCurrentFlags (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).currentFlags s →
    ∃ t, (if a.room 32 1 a.extra then (backend e m a).inactivity t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksCurrentFlags a .riscv64) := by
  intro s hl hp hs
  let s224 := s.cpu
  let u224 := s.sail
  obtain ⟨h224,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.currentFlags hp)
  have capacity : a.room 32 1 a.extra ↔ a.count 32+a.extra ≤ a.space 32 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨u228,s228,h228,p224,v224,k224,m224⟩ := loadInput ha he h224 (by decide) (by decide) 6 15 32 (by decide) (tailWide (by decide) (by decide)) (decode224 _ _ h224.ready.board)
    (he.tableWord 32 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨u232,s232,h232,p228,v228,k228,m228⟩ := writeReg h228 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode228 _ _ h228.ready.board)
    (lantern_store_size.retireAdd _ _ h228.ready.agree h228.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 32)) (by change cpuPut (cpuAdvance s228 4) 6 (s228.reg 6 + s228.reg 10) = _;rw [v224,((k224 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u236,s236,h236,p232,v232,k232,m232⟩ := loadInput ha he h232 (by decide) (by decide) 7 15 40 (by decide) (tailWide (by decide) (by decide)) (decode232 _ _ h232.ready.board)
    (he.tableWord 40 (by decide) (by decide)) (by rw [((k228 15 (by decide)).trans ((k224 15 (by decide)).trans arg2))];exact addrPlus _ 40) (a.field 40) (he.layout 40 (by decide) (by decide))
  obtain ⟨u240,s240,h240,p236,v236,k236,m236⟩ := writeReg h236 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode236 _ _ h236.ready.board)
    (lantern_store_size.retireAdd _ _ h236.ready.agree h236.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 40)) (by change cpuPut (cpuAdvance s236 4) 7 (s236.reg 7 + s236.reg 10) = _;rw [v232,((k232 10 (by decide)).trans ((k228 10 (by decide)).trans ((k224 10 (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u244,s244,h244,p240,v240,k240,m240⟩ := loadInput ha he h240 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode240 _ _ h240.ready.board)
    (vp.stop.word he) (by rw [v236];exact BitVec.add_zero _) (a.first 40) (vp.stop.value)
  obtain ⟨u248,s248,h248,p244,v244,k244,m244⟩ := loadInput ha he h244 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode244 _ _ h244.ready.board)
    (vp.start.word he) (by rw [((k240 6 (by decide)).trans ((k236 6 (by decide)).trans ((k232 6 (by decide)).trans v228)))];exact BitVec.add_zero _) (a.first 32) (vp.start.value)
  obtain ⟨u252,s252,h252,p248,v248,k248,m248⟩ := writeReg h248 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode248 _ _ h248.ready.board)
    (lantern_validator_room.retireSub _ _ h248.ready.agree h248.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 32)) (by change cpuPut (cpuAdvance s248 4) 7 (s248.reg 7 - s248.reg 28) = _;rw [((k244 7 (by decide)).trans v240),v244,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u256,s256,h256,p252,v252,k252,m252⟩ := loadInput ha he h252 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode252 _ _ h252.ready.board)
    (vp.word he) (by rw [((k248 6 (by decide)).trans ((k244 6 (by decide)).trans ((k240 6 (by decide)).trans ((k236 6 (by decide)).trans ((k232 6 (by decide)).trans v228)))))];exact addrPlus _ 8) (a.count 32) (vp.count)
  obtain ⟨u260,s260,h260,p256,v256,k256,m256⟩ := writeReg h256 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode256 _ _ h256.ready.board)
    (lantern_store_size.retireAdd _ _ h256.ready.agree h256.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 32+a.extra)) (by change cpuPut (cpuAdvance s256 4) 28 (s256.reg 28 + s256.reg 5) = _;rw [v252,((k252 5 (by decide)).trans ((k248 5 (by decide)).trans ((k244 5 (by decide)).trans ((k240 5 (by decide)).trans ((k236 5 (by decide)).trans ((k232 5 (by decide)).trans ((k228 5 (by decide)).trans ((k224 5 (by decide)).trans arg3)))))))),addrPlus] <;> rfl) rfl
  by_cases ok : a.count 32+a.extra ≤ a.space 32
  · simp only [ite_eq_left ok]
    obtain ⟨u264,s264,h264,p260,k260,m260⟩ := jumpStep h260 (by decide) (by decide) (br 7 28 604 .BLTU) (tailWide (by decide) (by decide)) (decode260 _ _ h260.ready.board)
      (lantern_store_size.retireBltu _ _ h260.ready.agree h260.ready.board 7 28 (604) (by apply access0_of_mod2; change (s260.pc + addr 604).toNat%2 = 0;rw [h260.ready.pc,BitVec.add_assoc,addrPlus,pcNat h260.ready.code (by decide)];have := h260.ready.code.aligned;omega)) 264 rfl (by
        change (if decide ((s260.reg 7).toNat < (s260.reg 28).toNat) then ({s260 with pc := s260.pc + (604 : Addr)} : CPU) else cpuAdvance s260 4) = _
        simp only [decide_eq_false (show ¬(s260.reg 7).toNat < (s260.reg 28).toNat by rw [((k256 7 (by decide)).trans ((k252 7 (by decide)).trans v248)),v256,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=32) (n:=1) (by decide) (Or.inr hp) (by decide))];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s260.pc + 4#64 = e.base + addr 264 := advanceAt h260.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u264,s264⟩,⟨h264,
        ((k260 10).trans ((k256 10 (by decide)).trans ((k252 10 (by decide)).trans ((k248 10 (by decide)).trans ((k244 10 (by decide)).trans ((k240 10 (by decide)).trans ((k236 10 (by decide)).trans ((k232 10 (by decide)).trans ((k228 10 (by decide)).trans ((k224 10 (by decide)).trans arg0)))))))))),
        ((k260 11).trans ((k256 11 (by decide)).trans ((k252 11 (by decide)).trans ((k248 11 (by decide)).trans ((k244 11 (by decide)).trans ((k240 11 (by decide)).trans ((k236 11 (by decide)).trans ((k232 11 (by decide)).trans ((k228 11 (by decide)).trans ((k224 11 (by decide)).trans arg1)))))))))),
        ((k260 15).trans ((k256 15 (by decide)).trans ((k252 15 (by decide)).trans ((k248 15 (by decide)).trans ((k244 15 (by decide)).trans ((k240 15 (by decide)).trans ((k236 15 (by decide)).trans ((k232 15 (by decide)).trans ((k228 15 (by decide)).trans ((k224 15 (by decide)).trans arg2)))))))))),
        ((k260 5).trans ((k256 5 (by decide)).trans ((k252 5 (by decide)).trans ((k248 5 (by decide)).trans ((k244 5 (by decide)).trans ((k240 5 (by decide)).trans ((k236 5 (by decide)).trans ((k232 5 (by decide)).trans ((k228 5 (by decide)).trans ((k224 5 (by decide)).trans arg3)))))))))),
        ((m260.trans (m256.trans (m252.trans (m248.trans (m244.trans (m240.trans (m236.trans (m232.trans (m228.trans m224)))))))))).trans mem⟩,
      (p224.join (p228.join (p232.join (p236.join (p240.join (p244.join (p248.join (p252.join (p256.join p260)))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p260,k260,m260⟩ := jumpStep h260 (by decide) (by decide) (br 7 28 604 .BLTU) (tailWide (by decide) (by decide)) (decode260 _ _ h260.ready.board)
      (lantern_store_size.retireBltu _ _ h260.ready.agree h260.ready.board 7 28 (604) (by apply access0_of_mod2; change (s260.pc + addr 604).toNat%2 = 0;rw [h260.ready.pc,BitVec.add_assoc,addrPlus,pcNat h260.ready.code (by decide)];have := h260.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s260.reg 7).toNat < (s260.reg 28).toNat) then ({s260 with pc := s260.pc + (604 : Addr)} : CPU) else cpuAdvance s260 4) = _
        simp only [decide_eq_true (show (s260.reg 7).toNat < (s260.reg 28).toNat by rw [((k256 7 (by decide)).trans ((k252 7 (by decide)).trans v248)),v256,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=32) (n:=1) (by decide) (Or.inr hp) (by decide))];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h260.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m260.trans (m256.trans (m252.trans (m248.trans (m244.trans (m240.trans (m236.trans (m232.trans (m228.trans m224)))))))))).trans mem⟩,
      (p224.join (p228.join (p232.join (p236.join (p240.join (p244.join (p248.join (p252.join (p256.join p260)))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
