import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Terminal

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

theorem finishRoot3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 15) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a.preset 560 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaRoot3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaRoot3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_12,v1_14,v1_17⟩ := runRoot3 ha he (pub.roots _ (indexLt a) 3 (by decide)) h keep g12 g14 g17
  have pub1 := Progress.advance he pub 10 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishDone ha he pub1 agree h1 k1 v1_14
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishRoot2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 14) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a.preset 552 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaRoot2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaRoot2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_12,v1_14,v1_17⟩ := runRoot2 ha he (pub.roots _ (indexLt a) 2 (by decide)) h keep g12 g14 g17
  have pub1 := Progress.advance he pub 9 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishRoot3 ha he pub1 agree nz h1 k1 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishRoot1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 13) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a.preset 544 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaRoot1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaRoot1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_12,v1_14,v1_17⟩ := runRoot1 ha he (pub.roots _ (indexLt a) 1 (by decide)) h keep g12 g14 g17
  have pub1 := Progress.advance he pub 8 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishRoot2 ha he pub1 agree nz h1 k1 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishRoot0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 12) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a.preset 536 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaRoot0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaRoot0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_12,v1_14,v1_17⟩ := runRoot0 ha he (pub.roots _ (indexLt a) 0 (by decide)) h keep g12 g14 g17
  have pub1 := Progress.advance he pub 7 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishRoot1 ha he pub1 agree nz h1 k1 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishLocate (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 12) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a.preset 508 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (chosen a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaLocate a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaLocate a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_12,v1_14,v1_17⟩ := runLocate ha he h keep g10 g12 g14 g17
  have pub1 : Progress m a s1.mem 12 := by rw [b1];exact pub
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishRoot0 ha he pub1 agree nz h1 k1 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishEpoch (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 11) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a.preset 500 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaEpoch a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaEpoch a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_17⟩ := runEpoch ha he nz h keep g10 g12 g14 g17
  have pub1 := Progress.advance he pub 6 (by decide) (by decide) b1 (by simp [target,nz,nat64 (chosenLt a)])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishLocate ha he pub1 agree nz h1 k1 v1_10 v1_12 v1_14 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
