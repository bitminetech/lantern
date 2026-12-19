import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.EarlyRules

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

theorem finishMarkCurrent (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = complete a) (yes : enoughCurr a = true)
    (h : Ready e a.preset 220 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (current a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMarkCurrent a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMarkCurrent a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runMarkCurrent ha he h keep g10 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishBegin ha he o1 agree h1 k1 v1_10 (by rw [pick,ite_eq_left yes];exact v1_12) v1_14 v1_15 (by rw [Lantern.Proofs.WeighJustificationAndFinalization.bits,ite_eq_left yes];exact v1_16) v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCurrentLimit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = if 2^64 ≤ firstSlot a (current a)+history a then .error overflow else complete a) (yes : enoughCurr a = true)
    (h : Ready e a.preset 200 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (current a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr (firstSlot a (current a))) :
    ∃ v t, Ready e a.preset (returnAt (viaCurrentLimit a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCurrentLimit a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runCurrentLimit ha he h keep g10 g12 g14 g15 g16 g17 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ firstSlot a (current a)+history a
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentLimit,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentLimit,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMarkCurrent ha he o1 agree yes h1 k1 v1_10 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCurrentSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = check a (enoughCurr a) (current a) (complete a)) (yes : enoughCurr a = true)
    (h : Ready e a.preset 180 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (prevPick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCurrentSlot a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCurrentSlot a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_15,v1_16,v1_17,v1_5⟩ := runCurrentSlot ha he orig h keep g10 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  rw [check,ite_eq_left yes] at agree
  by_cases c1 : a.slot.toNat ≤ firstSlot a (current a)
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentSlot,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishSlotError ha he o1 (.inr ⟨rfl,(firstSlot a (current a)).toUInt64,agree⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentSlot,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCurrentLimit ha he o1 agree yes h1 k1 v1_10 v1_12 v1_14 v1_15 v1_16 v1_17 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCurrentTest (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (small : 3*a.right.toNat < 2^64) (agree : ref a = check a (enoughCurr a) (current a) (complete a))
    (h : Ready e a.preset 176 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (prevPick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat)) :
    ∃ v t, Ready e a.preset (returnAt (viaCurrentTest a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCurrentTest a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runCurrentTest ha he (by constructor <;> omega) h keep g10 g11 g12 g14 g15 g16 g17 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentTest,ite_eq_left c1]
    have no : ¬ enoughCurr a = true := by unfold enoughCurr;rw [decide_eq_true_eq];omega
    rw [check,ite_eq_right no] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishBegin ha he o1 agree h1 k1 v1_10 (by rw [pick,ite_eq_right no];exact v1_12) v1_14 v1_15 (by rw [Lantern.Proofs.WeighJustificationAndFinalization.bits,ite_eq_right no];exact v1_16) v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentTest,ite_eq_right c1]
  have yes : enoughCurr a = true := by unfold enoughCurr;apply decide_eq_true;omega
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCurrentSlot ha he o1 agree yes h1 k1 v1_10 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishTripleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a) (small : (a.right.toNat+a.right.toNat) < 2^64)
    (h : Ready e a.preset 164 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (prevPick a))
    (g13 : s.reg 13 = addr (a.right.toNat))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr ((a.right.toNat+a.right.toNat))) :
    ∃ v t, Ready e a.preset (returnAt (viaTripleRight a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaTripleRight a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17,v1_5⟩ := runTripleRight ha he small h keep g10 g11 g12 g13 g14 g15 g16 g17 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat
  · rw [ite_eq_left c1] at h1
    rw [viaTripleRight,ite_eq_left c1]
    rw [second,ite_eq_left (by omega)] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTripleRight,ite_eq_right c1]
  rw [second,ite_eq_right (by omega)] at agree
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCurrentTest ha he o1 ht (by omega) agree h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishDoubleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a)
    (h : Ready e a.preset 144 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (prevPick a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaDoubleRight a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaDoubleRight a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17,v1_5⟩ := runDoubleRight ha he orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.right.toNat+a.right.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaDoubleRight,ite_eq_left c1]
    rw [second,ite_eq_left (by omega)] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaDoubleRight,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishTripleRight ha he o1 ht agree (Nat.lt_of_not_le c1) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
