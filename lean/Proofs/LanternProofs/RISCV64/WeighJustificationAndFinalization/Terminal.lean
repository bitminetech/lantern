import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


variable {path : Tape}

theorem finishDone (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 16) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 568 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt (viaDone a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaDone a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10⟩ := runDone ha he h keep g14
  obtain ⟨frame,res⟩ := successResult he pub agree b1
  exact ⟨u1,s1,h1,p1,frame,k1,by rw [v1_10];exact res⟩

theorem finishSlotError (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (bad : Failure a 2)
    (h : Ready e a.preset 584 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt (viaSlotError a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaSlotError a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10⟩ := runSlotError ha he h keep g14
  rw [orig] at b1
  obtain ⟨frame,res⟩ := errorResult he bad b1 (by decide)
  exact ⟨u1,s1,h1,p1,frame,k1,by rw [v1_10];exact res⟩

theorem finishOverflow (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (bad : Failure a 4)
    (h : Ready e a.preset 600 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt (viaOverflow a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaOverflow a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10⟩ := runOverflow ha he h keep g14
  rw [orig] at b1
  obtain ⟨frame,res⟩ := errorResult he bad b1 (by decide)
  exact ⟨u1,s1,h1,p1,frame,k1,by rw [v1_10];exact res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
