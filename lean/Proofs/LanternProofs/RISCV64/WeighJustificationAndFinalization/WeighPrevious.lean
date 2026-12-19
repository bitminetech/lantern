import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.WeighCurrent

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

theorem finishMarkPrevious (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a) (yes : enoughPrev a = true)
    (h : Ready e a.preset 136 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (previous a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMarkPrevious a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMarkPrevious a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runMarkPrevious ha he h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishDoubleRight ha he o1 ht agree h1 k1 v1_10 v1_11 (by rw [prevPick,ite_eq_left yes];exact v1_12) v1_13 v1_14 v1_15 (by rw [before,ite_eq_left yes];exact v1_16) v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishPreviousLimit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = if 2^64 ≤ firstSlot a (previous a)+history a then .error overflow else second a) (yes : enoughPrev a = true)
    (h : Ready e a.preset 116 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (previous a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr (firstSlot a (previous a))) :
    ∃ v t, Ready e a.preset (returnAt (viaPreviousLimit a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaPreviousLimit a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runPreviousLimit ha he h keep g10 g11 g12 g13 g14 g15 g16 g17 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ firstSlot a (previous a)+history a
  · rw [ite_eq_left c1] at h1
    rw [viaPreviousLimit,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaPreviousLimit,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMarkPrevious ha he o1 ht agree yes h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishPreviousSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true)
    (h : Ready e a.preset 100 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (previous a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaPreviousSlot a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaPreviousSlot a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17,v1_5⟩ := runPreviousSlot ha he orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  rw [check,ite_eq_left yes] at agree
  by_cases c1 : a.slot.toNat ≤ firstSlot a (previous a)
  · rw [ite_eq_left c1] at h1
    rw [viaPreviousSlot,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishSlotError ha he o1 (.inr ⟨rfl,(firstSlot a (previous a)).toUInt64,agree⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaPreviousSlot,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishPreviousLimit ha he o1 ht agree yes h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17 v1_5
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishBack (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true) (nz : current a ≠ 0)
    (h : Ready e a.preset 96 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (current a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaBack a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaBack a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runBack ha he nz h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishPreviousSlot ha he o1 ht agree yes h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishGenesis (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true)
    (h : Ready e a.preset 88 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (0))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaGenesis a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaGenesis a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runGenesis ha he h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : current a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaGenesis,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishPreviousSlot ha he o1 ht agree yes h1 k1 v1_10 v1_11 (by rw [v1_12,previous,c1]) v1_13 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaGenesis,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishBack ha he o1 ht agree yes c1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishThreshold (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (ht : 2*a.total.toNat < 2^64) (small : 3*a.left.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a))
    (h : Ready e a.preset 48 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ v t, Ready e a.preset (returnAt (viaThreshold a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaThreshold a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runThreshold ha he (by constructor <;> omega) orig h keep g10 g11 g13 g14 g5
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaThreshold,ite_eq_left c1]
    have no : ¬ enoughPrev a = true := by unfold enoughPrev;rw [decide_eq_true_eq];omega
    rw [check,ite_eq_right no] at agree
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishDoubleRight ha he o1 ht agree h1 k1 v1_10 v1_11 (by rw [prevPick,ite_eq_right no];exact v1_12) v1_13 v1_14 v1_15 (by rw [before,ite_eq_right no];exact v1_16) v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaThreshold,ite_eq_right c1]
  have yes : enoughPrev a = true := by unfold enoughPrev;apply decide_eq_true;omega
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishGenesis ha he o1 ht agree yes h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
