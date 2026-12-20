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

theorem blockPreviousFlags (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).previousFlags s →
    ∃ t, (if a.room 24 1 a.extra then (backend e m a).currentFlags t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPreviousFlags a .riscv64) := by
  intro s hl hp hs
  let s184 := s.cpu
  let u184 := s.sail
  obtain ⟨h184,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.previousFlags hp)
  have capacity : a.room 24 1 a.extra ↔ a.count 24+a.extra ≤ a.space 24 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨u188,s188,h188,p184,v184,k184,m184⟩ := loadInput ha he h184 (by decide) (by decide) 6 15 24 (by decide) (tailWide (by decide) (by decide)) (decode184 _ _ h184.ready.board)
    (he.tableWord 24 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 24) (a.field 24) (he.layout 24 (by decide) (by decide))
  obtain ⟨u192,s192,h192,p188,v188,k188,m188⟩ := writeReg h188 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode188 _ _ h188.ready.board)
    (lantern_store_size.retireAdd _ _ h188.ready.agree h188.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 24)) (by change cpuPut (cpuAdvance s188 4) 6 (s188.reg 6 + s188.reg 10) = _;rw [v184,((k184 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u196,s196,h196,p192,v192,k192,m192⟩ := loadInput ha he h192 (by decide) (by decide) 7 15 32 (by decide) (tailWide (by decide) (by decide)) (decode192 _ _ h192.ready.board)
    (he.tableWord 32 (by decide) (by decide)) (by rw [((k188 15 (by decide)).trans ((k184 15 (by decide)).trans arg2))];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨u200,s200,h200,p196,v196,k196,m196⟩ := writeReg h196 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode196 _ _ h196.ready.board)
    (lantern_store_size.retireAdd _ _ h196.ready.agree h196.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 32)) (by change cpuPut (cpuAdvance s196 4) 7 (s196.reg 7 + s196.reg 10) = _;rw [v192,((k192 10 (by decide)).trans ((k188 10 (by decide)).trans ((k184 10 (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u204,s204,h204,p200,v200,k200,m200⟩ := loadInput ha he h200 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode200 _ _ h200.ready.board)
    (vp.stop.word he) (by rw [v196];exact BitVec.add_zero _) (a.first 32) (vp.stop.value)
  obtain ⟨u208,s208,h208,p204,v204,k204,m204⟩ := loadInput ha he h204 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode204 _ _ h204.ready.board)
    (vp.start.word he) (by rw [((k200 6 (by decide)).trans ((k196 6 (by decide)).trans ((k192 6 (by decide)).trans v188)))];exact BitVec.add_zero _) (a.first 24) (vp.start.value)
  obtain ⟨u212,s212,h212,p208,v208,k208,m208⟩ := writeReg h208 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode208 _ _ h208.ready.board)
    (lantern_validator_room.retireSub _ _ h208.ready.agree h208.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 24)) (by change cpuPut (cpuAdvance s208 4) 7 (s208.reg 7 - s208.reg 28) = _;rw [((k204 7 (by decide)).trans v200),v204,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u216,s216,h216,p212,v212,k212,m212⟩ := loadInput ha he h212 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode212 _ _ h212.ready.board)
    (vp.word he) (by rw [((k208 6 (by decide)).trans ((k204 6 (by decide)).trans ((k200 6 (by decide)).trans ((k196 6 (by decide)).trans ((k192 6 (by decide)).trans v188)))))];exact addrPlus _ 8) (a.count 24) (vp.count)
  obtain ⟨u220,s220,h220,p216,v216,k216,m216⟩ := writeReg h216 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode216 _ _ h216.ready.board)
    (lantern_store_size.retireAdd _ _ h216.ready.agree h216.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 24+a.extra)) (by change cpuPut (cpuAdvance s216 4) 28 (s216.reg 28 + s216.reg 5) = _;rw [v212,((k212 5 (by decide)).trans ((k208 5 (by decide)).trans ((k204 5 (by decide)).trans ((k200 5 (by decide)).trans ((k196 5 (by decide)).trans ((k192 5 (by decide)).trans ((k188 5 (by decide)).trans ((k184 5 (by decide)).trans arg3)))))))),addrPlus] <;> rfl) rfl
  by_cases ok : a.count 24+a.extra ≤ a.space 24
  · simp only [ite_eq_left ok]
    obtain ⟨u224,s224,h224,p220,k220,m220⟩ := jumpStep h220 (by decide) (by decide) (br 7 28 644 .BLTU) (tailWide (by decide) (by decide)) (decode220 _ _ h220.ready.board)
      (lantern_store_size.retireBltu _ _ h220.ready.agree h220.ready.board 7 28 (644) (by apply access0_of_mod2; change (s220.pc + addr 644).toNat%2 = 0;rw [h220.ready.pc,BitVec.add_assoc,addrPlus,pcNat h220.ready.code (by decide)];have := h220.ready.code.aligned;omega)) 224 rfl (by
        change (if decide ((s220.reg 7).toNat < (s220.reg 28).toNat) then ({s220 with pc := s220.pc + (644 : Addr)} : CPU) else cpuAdvance s220 4) = _
        simp only [decide_eq_false (show ¬(s220.reg 7).toNat < (s220.reg 28).toNat by rw [((k216 7 (by decide)).trans ((k212 7 (by decide)).trans v208)),v216,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=24) (n:=1) (by decide) (Or.inr hp) (by decide))];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s220.pc + 4#64 = e.base + addr 224 := advanceAt h220.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u224,s224⟩,⟨h224,
        ((k220 10).trans ((k216 10 (by decide)).trans ((k212 10 (by decide)).trans ((k208 10 (by decide)).trans ((k204 10 (by decide)).trans ((k200 10 (by decide)).trans ((k196 10 (by decide)).trans ((k192 10 (by decide)).trans ((k188 10 (by decide)).trans ((k184 10 (by decide)).trans arg0)))))))))),
        ((k220 11).trans ((k216 11 (by decide)).trans ((k212 11 (by decide)).trans ((k208 11 (by decide)).trans ((k204 11 (by decide)).trans ((k200 11 (by decide)).trans ((k196 11 (by decide)).trans ((k192 11 (by decide)).trans ((k188 11 (by decide)).trans ((k184 11 (by decide)).trans arg1)))))))))),
        ((k220 15).trans ((k216 15 (by decide)).trans ((k212 15 (by decide)).trans ((k208 15 (by decide)).trans ((k204 15 (by decide)).trans ((k200 15 (by decide)).trans ((k196 15 (by decide)).trans ((k192 15 (by decide)).trans ((k188 15 (by decide)).trans ((k184 15 (by decide)).trans arg2)))))))))),
        ((k220 5).trans ((k216 5 (by decide)).trans ((k212 5 (by decide)).trans ((k208 5 (by decide)).trans ((k204 5 (by decide)).trans ((k200 5 (by decide)).trans ((k196 5 (by decide)).trans ((k192 5 (by decide)).trans ((k188 5 (by decide)).trans ((k184 5 (by decide)).trans arg3)))))))))),
        ((m220.trans (m216.trans (m212.trans (m208.trans (m204.trans (m200.trans (m196.trans (m192.trans (m188.trans m184)))))))))).trans mem⟩,
      (p184.join (p188.join (p192.join (p196.join (p200.join (p204.join (p208.join (p212.join (p216.join p220)))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p220,k220,m220⟩ := jumpStep h220 (by decide) (by decide) (br 7 28 644 .BLTU) (tailWide (by decide) (by decide)) (decode220 _ _ h220.ready.board)
      (lantern_store_size.retireBltu _ _ h220.ready.agree h220.ready.board 7 28 (644) (by apply access0_of_mod2; change (s220.pc + addr 644).toNat%2 = 0;rw [h220.ready.pc,BitVec.add_assoc,addrPlus,pcNat h220.ready.code (by decide)];have := h220.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s220.reg 7).toNat < (s220.reg 28).toNat) then ({s220 with pc := s220.pc + (644 : Addr)} : CPU) else cpuAdvance s220 4) = _
        simp only [decide_eq_true (show (s220.reg 7).toNat < (s220.reg 28).toNat by rw [((k216 7 (by decide)).trans ((k212 7 (by decide)).trans v208)),v216,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=24) (n:=1) (by decide) (Or.inr hp) (by decide))];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h220.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m220.trans (m216.trans (m212.trans (m208.trans (m204.trans (m200.trans (m196.trans (m192.trans (m188.trans m184)))))))))).trans mem⟩,
      (p184.join (p188.join (p192.join (p196.join (p200.join (p204.join (p208.join (p212.join (p216.join p220)))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
