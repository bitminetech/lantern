import LanternProofs.RISCV64.StorePrune.Basic
import LanternProofs.RISCV64.StorePrune.Decode1
import LanternProofs.RISCV64.StorePrune.Decode2
import LanternProofs.RISCV64.StorePrune.Decode14
import LanternProofs.RISCV64.StorePrune.Decode15

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


open ForkDataRoot (Put)
theorem At.change (h : At e i s) {v : SailMachine} {c : CPU} {r : Reg} {x : Addr}
    (rd : Ready e j v c) (w : Put s.cpu c r x)
    (good : 2 ≠ r ∧ 3 ≠ r ∧ 4 ≠ r ∧ 8 ≠ r ∧ 27 ≠ r) : At e j ⟨v,c⟩ := by
  obtain ⟨sp,k3,k4,k8,k27⟩ := good
  refine ⟨rd,(w.other _ sp).trans h.sp,?_,(w.other _ k3).trans h.k3,(w.other _ k4).trans h.k4,
    (w.other _ k8).trans h.k8,(w.other _ k27).trans h.k27⟩
  change Secured e c
  unfold Secured;rw [w.mem];exact h.saved


theorem op24 (ha : Admitted e m a) (h : At e 24 s) :
    ∃ t : Final, At e 26 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 24] ∧
      Put s.cpu t.cpu 9 (s.cpu.reg 10) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width24 e.pr) (decode24 _ _ h.ready.board)
    (lantern_seen_size.retireCMv s.sail s.cpu h.ready.agree h.ready.board 9 10) rfl 9 (by decide) (s.cpu.reg 10) rfl
    (y:=quiet e 24) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op26 (ha : Admitted e m a) (h : At e 26 s) (r : Read a p)
    (loc : s.cpu.reg 9 + 272 = addr p) :
    ∃ t : Final, At e 30 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 26 false p 8] ∧
      Put s.cpu t.cpu 19 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 19 (by decide) 9 272
    (width26 e.pr) (decode26 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op30 (ha : Admitted e m a) (h : At e 30 s) (r : Read a p)
    (loc : s.cpu.reg 11 + 0 = addr p) :
    ∃ t : Final, At e 34 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 30 false p 8] ∧
      Put s.cpu t.cpu 5 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 5 (by decide) 11 0
    (width30 e.pr) (decode30 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op34 (ha : Admitted e m a) (h : At e 34 s) :
    ∃ t : Final, At e 38 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 34] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 19 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width34 e.pr) (decode34 _ _ h.ready.board)
    (lantern_seen_size.retireSll s.sail s.cpu h.ready.agree h.ready.board 6 19 3) rfl 6 (by decide) (s.cpu.reg 19 <<< (3 : Nat)) rfl
    (y:=quiet e 34) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op38 (ha : Admitted e m a) (h : At e 38 s) :
    ∃ t : Final, At e 42 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 38] ∧
      Put s.cpu t.cpu 7 (1048576) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width38 e.pr) (decode38 _ _ h.ready.board)
    (lantern_can_builder_cover_bid.retireLui _ _ h.ready.board h.ready.agree 256 7) rfl 7 (by decide) (1048576) rfl
    (y:=quiet e 38) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op42 (ha : Admitted e m a) (h : At e 42 s) :
    ∃ t : Final, At e 44 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 42] ∧
      Put s.cpu t.cpu 7 (s.cpu.reg 7 + 24) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width42 e.pr) (decode42 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 7 24) rfl 7 (by decide) (s.cpu.reg 7 + 24) rfl
    (y:=quiet e 42) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op44 (ha : Admitted e m a) (h : At e 44 s) :
    ∃ t : Final, At e 46 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 44] ∧
      Put s.cpu t.cpu 7 (s.cpu.reg 7 + s.cpu.reg 6) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width44 e.pr) (decode44 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 7 6) rfl 7 (by decide) (s.cpu.reg 7 + s.cpu.reg 6) rfl
    (y:=quiet e 44) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op424 (ha : Admitted e m a) (h : At e 424 s) :
    ∃ t : Final, At e 426 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 424] ∧
      Put s.cpu t.cpu 10 (1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width424 e.pr) (decode424 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 10 1) rfl 10 (by decide) (1) rfl
    (y:=quiet e 424) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

end Lantern.Proofs.RISCV64.StorePrune
