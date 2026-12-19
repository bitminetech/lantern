import LanternProofs.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockField (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).row h steps s →
    ∃ t, (backend e m a).atLimit h steps z t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.fetch a h .riscv64) := by
  intro s h steps z rs cur hs
  let s80 := s.cpu
  let u80 := s.sail
  obtain ⟨h80,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨u84,s84,h84,p80,v80,k80,m80⟩ := loadInput ha he h80 (by decide) (by decide) 7 15 0 (by decide) (tailWide (by decide) (by decide)) (decode80 _ _ h80.ready.board)
    (cur.firstWord he) (by rw [arg2];exact BitVec.add_zero _) (z.row.field) (cur.loaded.field)
  obtain ⟨u88,s88,h88,p84,k84,m84⟩ := jumpStep h84 (by decide) (by decide) (br 7 0 76 .BEQ) (tailWide (by decide) (by decide)) (decode84 _ _ h84.ready.board)
    (ProduceInSlashing.retireBeq _ _ h84.ready.agree h84.ready.board 7 0 (76) (by decide) (h84.ready.even (by decide) (by decide))) 88 rfl (by
      change (if decide (s84.reg 7 = s84.reg 0) then ({s84 with pc := s84.pc + (76 : Addr)} : CPU) else cpuAdvance s84 4) = _
      simp only [decide_eq_false (show ¬s84.reg 7 = s84.reg 0 by rw [show s84.reg 0 = (0 : Addr) from rfl];exact by rw [v80];exact notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m _)),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s84.pc + 4#64 = e.base + addr 88 := advanceAt h84.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  exact ⟨⟨u88,s88⟩,⟨h88,
      ((k84 10).trans ((k80 10 (by decide)).trans arg0)),
      ((k84 14).trans ((k80 14 (by decide)).trans arg1)),
      ((k84 15).trans ((k80 15 (by decide)).trans arg2)),
      ((k84 29).trans ((k80 29 (by decide)).trans arg3)),
      ((k84 5).trans ((k80 5 (by decide)).trans arg4)),
      ((k84 11).trans ((k80 11 (by decide)).trans arg5)),
      ((k84 7).trans v80),
      ((m84.trans m80)).trans mem⟩,
    (p80.join p84)⟩

end Lantern.Proofs.RISCV64.SlotsRoom
