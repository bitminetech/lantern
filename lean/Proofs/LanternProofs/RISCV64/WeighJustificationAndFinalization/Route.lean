import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.WeighPrevious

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

theorem finishTwiceTotal (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (small : 3*a.left.toNat < 2^64)
    (h : Ready e a.preset 32 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ v t, Ready e a.preset (returnAt (viaTwiceTotal a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaTwiceTotal a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_13,v1_14,v1_5⟩ := runTwiceTotal ha he orig h keep g10 g11 g13 g14 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaTwiceTotal,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTwiceTotal,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishThreshold ha he o1 (by omega) small (by rw [reference,decision,ite_eq_right (by omega)]) h1 k1 v1_10 v1_11 v1_13 v1_14 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishTripleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (small : (a.left.toNat+a.left.toNat) < 2^64)
    (h : Ready e a.preset 20 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g12 : s.reg 12 = addr (a.left.toNat))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.left.toNat+a.left.toNat))) :
    ∃ v t, Ready e a.preset (returnAt (viaTripleLeft a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaTripleLeft a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_13,v1_14,v1_5⟩ := runTripleLeft ha he small h keep g10 g11 g12 g13 g14 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat
  · rw [ite_eq_left c1] at h1
    rw [viaTripleLeft,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTripleLeft,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishTwiceTotal ha he o1 (by omega) h1 k1 v1_10 v1_11 v1_13 v1_14 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishDoubleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g12 : s.reg 12 = addr (a.prevPtr))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt (viaDoubleLeft a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaDoubleLeft a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_5⟩ := runDoubleLeft ha he orig h keep g10 g11 g12 g13 g14
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.left.toNat+a.left.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaDoubleLeft,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaDoubleLeft,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishTripleLeft ha he o1 (by omega) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g12 : s.reg 12 = addr (a.prevPtr))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  cases sched
  exact finishDoubleLeft ha he orig h keep g10 g11 g12 g13 g14

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
