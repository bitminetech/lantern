import LanternProofs.RISCV64.StorePrune.Loops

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

theorem op334 (ha : Admitted e m a) (h : At e 334 s) (r : Read a p)
    (loc : s.cpu.reg 5 + 8 = addr p) :
    ∃ t : Final, At e 338 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 334 false p 8] ∧
      Put s.cpu t.cpu 7 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 7 (by decide) 5 8
    (width334 e.pr) (decode334 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op338 (ha : Admitted e m a) (h : At e 338 s)
    (flag : Prop) [Decidable flag] (test : ((s.cpu.reg 19).toNat ≤ (s.cpu.reg 7).toNat) ↔ flag) :
    ∃ t : Final, At e (if flag then 354 else 342) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 338] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 354 else 342)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 7 19 16 .BGEU) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBgeu _ _ r.agree r.board 7 19 16
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 7 19 16 .BGEU) = c := by
    change (if decide ((s.cpu.reg 19).toNat ≤ (s.cpu.reg 7).toNat) then {s.cpu with pc := s.cpu.pc + (16#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width338 _) (decode338 _ _ r.board) rt rfl act r.code (quiet e 338)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op342 (ha : Admitted e m a) (h : At e 342 s) :
    ∃ t : Final, At e 344 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 342] ∧
      Put s.cpu t.cpu 7 (s.cpu.reg 7 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width342 e.pr) (decode342 _ _ h.ready.board)
    (lantern_seen_size.retireCSll s.sail s.cpu h.ready.agree h.ready.board 7 3) rfl 7 (by decide) (s.cpu.reg 7 <<< (3 : Nat)) rfl
    (y:=quiet e 342) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op344 (ha : Admitted e m a) (h : At e 344 s) :
    ∃ t : Final, At e 346 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 344] ∧
      Put s.cpu t.cpu 7 (s.cpu.reg 7 + s.cpu.reg 18) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width344 e.pr) (decode344 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 7 18) rfl 7 (by decide) (s.cpu.reg 7 + s.cpu.reg 18) rfl
    (y:=quiet e 344) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op346 (ha : Admitted e m a) (h : At e 346 s) (r : Read a p)
    (loc : s.cpu.reg 7 + 0 = addr p) :
    ∃ t : Final, At e 350 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 346 false p 8] ∧
      Put s.cpu t.cpu 7 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 7 (by decide) 7 0
    (width346 e.pr) (decode346 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op354 (ha : Admitted e m a) (h : At e 354 s) :
    ∃ t : Final, At e 358 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 354] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 5 + 32) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width354 e.pr) (decode354 _ _ h.ready.board)
    (lantern_seen_size.retireAddi s.sail s.cpu h.ready.agree h.ready.board 5 5 32) rfl 5 (by decide) (s.cpu.reg 5 + 32) rfl
    (y:=quiet e 354) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op358 (ha : Admitted e m a) (h : At e 358 s) :
    ∃ t : Final, At e 360 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 358] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 6 - 1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width358 e.pr) (decode358 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 6 63) rfl 6 (by decide) (s.cpu.reg 6 - 1) (by rw [BitVec.sub_eq_add_neg];rfl)
    (y:=quiet e 358) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

end Lantern.Proofs.RISCV64.StorePrune
