import LanternProofs.RISCV64.StorePrune.Gate
import LanternProofs.RISCV64.StorePrune.Decode2
import LanternProofs.RISCV64.StorePrune.Decode3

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

theorem op50 (ha : Admitted e m a) (h : At e 50 s) :
    ∃ t : Final, At e 54 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 50] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 5 &&& 0xfffffffffffffff8) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width50 e.pr) (decode50 _ _ h.ready.board)
    (lantern_seen_size.retireAndi s.sail s.cpu h.ready.agree h.ready.board 5 5 4088) rfl 5 (by decide) (s.cpu.reg 5 &&& 0xfffffffffffffff8) rfl
    (y:=quiet e 50) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op54 (ha : Admitted e m a) (h : At e 54 s) :
    ∃ t : Final, At e 58 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 54] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 5 - s.cpu.reg 6) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width54 e.pr) (decode54 _ _ h.ready.board)
    (lantern_validator_room.retireSub s.sail s.cpu h.ready.agree h.ready.board 5 5 6) rfl 5 (by decide) (s.cpu.reg 5 - s.cpu.reg 6) rfl
    (y:=quiet e 54) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op58 (ha : Admitted e m a) (h : At e 58 s) :
    ∃ t : Final, At e 62 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 58] ∧
      Put s.cpu t.cpu 18 (s.cpu.reg 11 + s.cpu.reg 5) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width58 e.pr) (decode58 _ _ h.ready.board)
    (lantern_seen_size.retireAdd s.sail s.cpu h.ready.agree h.ready.board 18 11 5) rfl 18 (by decide) (s.cpu.reg 11 + s.cpu.reg 5) rfl
    (y:=quiet e 58) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op62 (ha : Admitted e m a) (h : At e 62 s) (r : Read a p)
    (loc : s.cpu.reg 9 + 264 = addr p) :
    ∃ t : Final, At e 66 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 62 false p 8] ∧
      Put s.cpu t.cpu 21 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 21 (by decide) 9 264
    (width62 e.pr) (decode62 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op66 (ha : Admitted e m a) (h : At e 66 s) :
    ∃ t : Final, At e 68 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 66] ∧
      Put s.cpu t.cpu 21 (s.cpu.reg 21 + s.cpu.reg 9) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width66 e.pr) (decode66 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 21 9) rfl 21 (by decide) (s.cpu.reg 21 + s.cpu.reg 9) rfl
    (y:=quiet e 66) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op68 (ha : Admitted e m a) (h : At e 68 s) :
    ∃ t : Final, At e 72 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 68] ∧
      Put s.cpu t.cpu 28 (s.cpu.reg 9 + 72) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width68 e.pr) (decode68 _ _ h.ready.board)
    (lantern_seen_size.retireAddi s.sail s.cpu h.ready.agree h.ready.board 28 9 72) rfl 28 (by decide) (s.cpu.reg 9 + 72) rfl
    (y:=quiet e 68) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op72 (ha : Admitted e m a) (h : At e 72 s) (r : Read a p)
    (loc : s.cpu.reg 28 + 0 = addr p) :
    ∃ t : Final, At e 76 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 72 false p 8] ∧
      Put s.cpu t.cpu 12 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 12 (by decide) 28 0
    (width72 e.pr) (decode72 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op76 (ha : Admitted e m a) (h : At e 76 s) (r : Read a p)
    (loc : s.cpu.reg 28 + 8 = addr p) :
    ∃ t : Final, At e 80 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 76 false p 8] ∧
      Put s.cpu t.cpu 13 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 13 (by decide) 28 8
    (width76 e.pr) (decode76 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op80 (ha : Admitted e m a) (h : At e 80 s) (r : Read a p)
    (loc : s.cpu.reg 28 + 16 = addr p) :
    ∃ t : Final, At e 84 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 80 false p 8] ∧
      Put s.cpu t.cpu 14 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 14 (by decide) 28 16
    (width80 e.pr) (decode80 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op84 (ha : Admitted e m a) (h : At e 84 s) (r : Read a p)
    (loc : s.cpu.reg 28 + 24 = addr p) :
    ∃ t : Final, At e 88 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 84 false p 8] ∧
      Put s.cpu t.cpu 15 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 15 (by decide) 28 24
    (width84 e.pr) (decode84 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op88 (ha : Admitted e m a) (h : At e 88 s) :
    ∃ t : Final, At e 92 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 88] ∧
      Put s.cpu t.cpu 31 ((if e.pr = .mainnet then 576 else 328)) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width88 e.pr) (decode88 _ _ h.ready.board)
    (lantern_seen_size.retireAddi s.sail s.cpu h.ready.agree h.ready.board 31 0 (if e.pr = .mainnet then 576 else 328)) rfl 31 (by decide) ((if e.pr = .mainnet then 576 else 328)) (by cases e.pr <;> rfl)
    (y:=quiet e 88) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op92 (ha : Admitted e m a) (h : At e 92 s) :
    ∃ t : Final, At e 94 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 92] ∧
      Put s.cpu t.cpu 20 (s.cpu.reg 19) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width92 e.pr) (decode92 _ _ h.ready.board)
    (lantern_seen_size.retireCMv s.sail s.cpu h.ready.agree h.ready.board 20 19) rfl 20 (by decide) (s.cpu.reg 19) rfl
    (y:=quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

end Lantern.Proofs.RISCV64.StorePrune
