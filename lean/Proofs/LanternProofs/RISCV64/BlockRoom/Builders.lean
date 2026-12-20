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

theorem blockBuilders (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).builders s →
    ∃ t, (if a.fork = .gloas then (backend e m a).builderRows t else (backend e m a).succeed t) ∧ (backend e m a).segment s t (ticksBuilders a .riscv64) := by
  intro s  hs
  let s512 := s.cpu
  let u512 := s.sail
  obtain ⟨h512,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u516,s516,h516,p512,v512,k512,m512⟩ := loadInput ha he h512 (by decide) (by decide) 6 15 88 (by decide) (tailWide (by decide) (by decide)) (decode512 _ _ h512.ready.board)
    (he.tableWord 88 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 88) (a.field 88) (he.layout 88 (by decide) (by decide))
  by_cases ok : a.fork = .gloas
  · simp only [ite_eq_left ok]
    obtain ⟨u520,s520,h520,p516,k516,m516⟩ := jumpStep h516 (by decide) (by decide) (br 6 0 340 .BEQ) (tailWide (by decide) (by decide)) (decode516 _ _ h516.ready.board)
      (ProduceInSlashing.retireBeq _ _ h516.ready.agree h516.ready.board 6 0 (340) (by decide) (h516.ready.even (by decide) (by decide))) 520 rfl (by
        change (if decide (s516.reg 6 = s516.reg 0) then ({s516 with pc := s516.pc + (340 : Addr)} : CPU) else cpuAdvance s516 4) = _
        simp only [decide_eq_false (show ¬s516.reg 6 = s516.reg 0 by rw [show s516.reg 0 = (0 : Addr) from rfl];exact by rw [v512];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero88 a).mp eq ok)) (show a.field 88 < cap by rw [← he.layout 88 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s516.pc + 4#64 = e.base + addr 520 := advanceAt h516.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u520,s520⟩,⟨h520,
        ((k516 10).trans ((k512 10 (by decide)).trans arg0)),
        ((k516 11).trans ((k512 11 (by decide)).trans arg1)),
        ((k516 15).trans ((k512 15 (by decide)).trans arg2)),
        ((k516 12).trans ((k512 12 (by decide)).trans arg3)),
        ((m516.trans m512)).trans mem⟩,
      (p512.join p516)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u856,s856,h856,p516,k516,m516⟩ := jumpStep h516 (by decide) (by decide) (br 6 0 340 .BEQ) (tailWide (by decide) (by decide)) (decode516 _ _ h516.ready.board)
      (ProduceInSlashing.retireBeq _ _ h516.ready.agree h516.ready.board 6 0 (340) (by decide) (h516.ready.even (by decide) (by decide))) 856 rfl (by
        change (if decide (s516.reg 6 = s516.reg 0) then ({s516 with pc := s516.pc + (340 : Addr)} : CPU) else cpuAdvance s516 4) = _
        simp only [decide_eq_true (show s516.reg 6 = s516.reg 0 by rw [show s516.reg 0 = (0 : Addr) from rfl];exact by rw [v512,(zero88 a).mpr ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h516.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u856,s856⟩,⟨h856,
        ((m516.trans m512)).trans mem⟩,
      (p512.join p516)⟩

end Lantern.Proofs.RISCV64.BlockRoom
