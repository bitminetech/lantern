import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.PublishCurrent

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

theorem finishNew (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 11) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 496 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaNew a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaNew a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runNew ha he h keep g10 g12 g14 g17
  have pub1 : Progress m a s1.mem 11 := by rw [b1];exact pub
  by_cases c1 : pick a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaNew,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishDone ha he (pub1.unchangedCurrent c1) agree h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaNew,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishEpoch ha he pub1 agree c1 h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMove4 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 10) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 488 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMove4 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMove4 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runMove4 ha he (pub.old 10 (by decide) (by decide)) h keep g10 g12 g14 g17
  have pub1 := Progress.advance he pub 5 (by decide) (by decide) b1 (by rfl)
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishNew ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMove3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 9) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 480 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMove3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMove3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runMove3 ha he (pub.old 9 (by decide) (by decide)) h keep g10 g12 g14 g17
  have pub1 := Progress.advance he pub 4 (by decide) (by decide) b1 (by rfl)
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMove4 ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMove2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 8) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 472 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMove2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMove2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runMove2 ha he (pub.old 8 (by decide) (by decide)) h keep g10 g12 g14 g17
  have pub1 := Progress.advance he pub 3 (by decide) (by decide) b1 (by rfl)
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMove3 ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMove1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 7) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 464 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMove1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMove1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runMove1 ha he (pub.old 7 (by decide) (by decide)) h keep g10 g12 g14 g17
  have pub1 := Progress.advance he pub 2 (by decide) (by decide) b1 (by rfl)
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMove2 ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMove0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 6) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 456 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMove0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMove0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runMove0 ha he (pub.old 6 (by decide) (by decide)) h keep g10 g12 g14 g17
  have pub1 := Progress.advance he pub 1 (by decide) (by decide) b1 (by rfl)
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMove1 ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishWriteBits (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 5) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 452 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaWriteBits a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaWriteBits a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runWriteBits ha he h keep g10 g12 g14 g16 g17
  have pub1 := Progress.advance he pub 0 (by decide) (by decide) b1 (by exact (nat64 (show bits a < 2^64 by have := bitsBound a;omega)).symm)
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMove0 ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
