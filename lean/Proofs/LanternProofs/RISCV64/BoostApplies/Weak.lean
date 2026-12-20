import LanternProofs.BoostApplies.Backend
import LanternProofs.RISCV64.BoostApplies.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockWeak (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).weak s →
    ∃ t, (backend e m a).btest 0 a.nodes t ∧ (backend e m a).segment s t (ticksWeak a .riscv64) := by
  intro s  hs
  let s76 := s.cpu
  let u76 := s.sail
  obtain ⟨h76,arg0,arg1,arg2,mem⟩ := hs
  obtain ⟨u80,s80,h80,p76,v76,k76,m76⟩ := loadInput ha he h76 (by decide) (by decide) 12 11 64 (by decide) (wide76 _) (decode76 _ _ h76.ready.board)
    (he.parentWord (Or.inl rfl)) (by rw [arg1];exact addrPlus _ 64) (slot m a.parent) (rfl)
  obtain ⟨u84,s84,h84,p80,v80,k80,m80⟩ := loadInput ha he h80 (by decide) (by decide) 14 11 72 (by decide) (wide80 _) (decode80 _ _ h80.ready.board)
    (he.parentWord (Or.inr (Or.inl rfl))) (by rw [((k76 11 (by decide)).trans arg1)];exact addrPlus _ 72) (proposer m a.parent) (rfl)
  obtain ⟨u88,s88,h88,p84,v84,k84,m84⟩ := loadInput ha he h84 (by decide) (by decide) 15 10 264 (by decide) (wide84 _) (decode84 _ _ h84.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [((k80 10 (by decide)).trans ((k76 10 (by decide)).trans arg0))];exact addrPlus _ 264) (Ancestor.start) (he.blocks)
  obtain ⟨u92,s92,h92,p88,v88,k88,m88⟩ := writeReg h88 (by decide) (by decide) (alu 15 15 10 .ADD) (wide88 _) (decode88 _ _ h88.ready.board)
    (lantern_store_size.retireAdd _ _ h88.ready.agree h88.ready.board _ _ _) rfl 15 (by decide) (addr (node a 0)) (by change cpuPut (cpuAdvance s88 4) 15 (s88.reg 15 + s88.reg 10) = _;rw [v84,((k84 10 (by decide)).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans arg0))),BitVec.add_comm,addrPlus,show node a 0 = a.store + Ancestor.start by simp [node]] <;> rfl) rfl
  obtain ⟨u96,s96,h96,p92,v92,k92,m92⟩ := loadInput ha he h92 (by decide) (by decide) 16 10 272 (by decide) (wide92 _) (decode92 _ _ h92.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [((k88 10 (by decide)).trans ((k84 10 (by decide)).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans arg0))))];exact addrPlus _ 272) (a.nodes) (he.count)
  exact ⟨⟨u96,s96⟩,⟨h96,
      ((k92 11 (by decide)).trans ((k88 11 (by decide)).trans ((k84 11 (by decide)).trans ((k80 11 (by decide)).trans ((k76 11 (by decide)).trans arg1))))),
      ((k92 12 (by decide)).trans ((k88 12 (by decide)).trans ((k84 12 (by decide)).trans ((k80 12 (by decide)).trans v76)))),
      ((k92 13 (by decide)).trans ((k88 13 (by decide)).trans ((k84 13 (by decide)).trans ((k80 13 (by decide)).trans ((k76 13 (by decide)).trans arg2))))),
      ((k92 14 (by decide)).trans ((k88 14 (by decide)).trans ((k84 14 (by decide)).trans v80))),
      ((k92 15 (by decide)).trans v88),
      v92,
      ((m92.trans (m88.trans (m84.trans (m80.trans m76))))).trans mem⟩,
    (p76.join (p80.join (p84.join (p88.join p92))))⟩

end Lantern.Proofs.RISCV64.BoostApplies
