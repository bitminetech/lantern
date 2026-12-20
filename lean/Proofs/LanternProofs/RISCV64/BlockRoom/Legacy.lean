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

theorem blockLegacy (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).legacy s →
    ∃ t, (if a.legacy then (backend e m a).registry t else (backend e m a).execution t) ∧ (backend e m a).segment s t (ticksLegacy a .riscv64) := by
  intro s  hs
  let s64 := s.cpu
  let u64 := s.sail
  obtain ⟨h64,arg0,arg1,arg2,mem⟩ := hs
  obtain ⟨u68,s68,h68,p64,v64,k64,m64⟩ := writeReg h64 (by decide) (by decide) (addi 5 0 0) (tailWide (by decide) (by decide)) (decode64 _ _ h64.ready.board)
    (lantern_store_size.retireAddi _ _ h64.ready.agree h64.ready.board _ _ _) rfl 5 (by decide) (addr 0) (rfl) rfl
  obtain ⟨u72,s72,h72,p68,v68,k68,m68⟩ := loadInput ha he h68 (by decide) (by decide) 6 15 16 (by decide) (tailWide (by decide) (by decide)) (decode68 _ _ h68.ready.board)
    (he.tableWord 16 (by decide) (by decide)) (by rw [((k64 15 (by decide)).trans arg2)];exact addrPlus _ 16) (a.field 16) (he.layout 16 (by decide) (by decide))
  by_cases ok : a.legacy
  · simp only [ite_eq_left ok]
    obtain ⟨u76,s76,h76,p72,k72,m72⟩ := jumpStep h72 (by decide) (by decide) (br 6 0 240 .BEQ) (tailWide (by decide) (by decide)) (decode72 _ _ h72.ready.board)
      (ProduceInSlashing.retireBeq _ _ h72.ready.agree h72.ready.board 6 0 (240) (by decide) (h72.ready.even (by decide) (by decide))) 76 rfl (by
        change (if decide (s72.reg 6 = s72.reg 0) then ({s72 with pc := s72.pc + (240 : Addr)} : CPU) else cpuAdvance s72 4) = _
        simp only [decide_eq_false (show ¬s72.reg 6 = s72.reg 0 by rw [show s72.reg 0 = (0 : Addr) from rfl];exact by rw [v68];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero16 a).mp eq ok)) (show a.field 16 < cap by rw [← he.layout 16 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s72.pc + 4#64 = e.base + addr 76 := advanceAt h72.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u76,s76⟩,⟨h76,
        ((k72 10).trans ((k68 10 (by decide)).trans ((k64 10 (by decide)).trans arg0))),
        ((k72 11).trans ((k68 11 (by decide)).trans ((k64 11 (by decide)).trans arg1))),
        ((k72 15).trans ((k68 15 (by decide)).trans ((k64 15 (by decide)).trans arg2))),
        ((m72.trans (m68.trans m64))).trans mem⟩,
      (p64.join (p68.join p72))⟩
  · simp only [ite_eq_right ok]
    have empty : a.extra = 0 := by simp [Args.extra,ok]
    obtain ⟨u312,s312,h312,p72,k72,m72⟩ := jumpStep h72 (by decide) (by decide) (br 6 0 240 .BEQ) (tailWide (by decide) (by decide)) (decode72 _ _ h72.ready.board)
      (ProduceInSlashing.retireBeq _ _ h72.ready.agree h72.ready.board 6 0 (240) (by decide) (h72.ready.even (by decide) (by decide))) 312 rfl (by
        change (if decide (s72.reg 6 = s72.reg 0) then ({s72 with pc := s72.pc + (240 : Addr)} : CPU) else cpuAdvance s72 4) = _
        simp only [decide_eq_true (show s72.reg 6 = s72.reg 0 by rw [show s72.reg 0 = (0 : Addr) from rfl];exact by rw [v68,(zero16 a).mpr ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h72.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u312,s312⟩,⟨h312,
        ((k72 10).trans ((k68 10 (by decide)).trans ((k64 10 (by decide)).trans arg0))),
        ((k72 11).trans ((k68 11 (by decide)).trans ((k64 11 (by decide)).trans arg1))),
        ((k72 15).trans ((k68 15 (by decide)).trans ((k64 15 (by decide)).trans arg2))),
        ((k72 5).trans (((k68 5 (by decide)).trans v64).trans (congrArg addr empty.symm))),
        ((m72.trans (m68.trans m64))).trans mem⟩,
      (p64.join (p68.join p72))⟩

end Lantern.Proofs.RISCV64.BlockRoom
