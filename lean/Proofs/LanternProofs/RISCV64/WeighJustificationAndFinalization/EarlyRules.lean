import LanternProofs.JustificationChoice
import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.LateRules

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

theorem finishSelect1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 6) ≠ 6) (yes : ¬ (a.words 1).toNat+2 ≠ current a)
    (h : Ready e a.preset 312 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen1 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaSelect1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaSelect1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runSelect1 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask2 ha he o1 agree h1 k1 v1_10 (by rw [hit1 a onMask yes];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCompare1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 6) ≠ 6) (small : (a.words 1).toNat+2 < 2^64)
    (h : Ready e a.preset 308 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen1 a))
    (g12 : s.reg 12 = addr (pick a))
    (g13 : s.reg 13 = addr ((a.words 1).toNat+2))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCompare1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCompare1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runCompare1 ha he small h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (a.words 1).toNat+2 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare1,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask2 ha he o1 agree h1 k1 v1_10 (by rw [mismatch1 a c1];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare1,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishSelect1 ha he o1 agree onMask c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishAdd1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 6) ≠ 6)
    (h : Ready e a.preset 292 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen1 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaAdd1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaAdd1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runAdd1 ha he orig h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 1).toNat+2
  · rw [ite_eq_left c1] at h1
    rw [viaAdd1,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail1 a onMask c1)⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd1,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCompare1 ha he o1 (agree.trans (valid1 a c1)) onMask (Nat.lt_of_not_le c1) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMask1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining1 a)
    (h : Ready e a.preset 276 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen1 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMask1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMask1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runMask1 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 6) ≠ 6
  · rw [ite_eq_left c1] at h1
    rw [viaMask1,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask2 ha he o1 (agree.trans (skip1 a c1).1) h1 k1 v1_10 (by rw [(skip1 a c1).2];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask1,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishAdd1 ha he o1 agree c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishSelect0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 14) ≠ 14) (yes : ¬ (a.words 1).toNat+3 ≠ current a)
    (h : Ready e a.preset 268 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen0 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaSelect0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaSelect0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runSelect0 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask1 ha he o1 agree h1 k1 v1_10 (by rw [hit0 a onMask yes];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCompare0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 14) ≠ 14) (small : (a.words 1).toNat+3 < 2^64)
    (h : Ready e a.preset 264 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen0 a))
    (g12 : s.reg 12 = addr (pick a))
    (g13 : s.reg 13 = addr ((a.words 1).toNat+3))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCompare0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCompare0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runCompare0 ha he small h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (a.words 1).toNat+3 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare0,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask1 ha he o1 agree h1 k1 v1_10 (by rw [mismatch0 a c1];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare0,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishSelect0 ha he o1 agree onMask c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishAdd0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining0 a) (onMask : ¬ (bits a &&& 14) ≠ 14)
    (h : Ready e a.preset 248 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen0 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaAdd0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaAdd0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runAdd0 ha he orig h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 1).toNat+3
  · rw [ite_eq_left c1] at h1
    rw [viaAdd0,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail0 a onMask c1)⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd0,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCompare0 ha he o1 (agree.trans (valid0 a c1)) onMask (Nat.lt_of_not_le c1) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMask0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining0 a)
    (h : Ready e a.preset 232 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen0 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMask0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMask0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runMask0 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 14) ≠ 14
  · rw [ite_eq_left c1] at h1
    rw [viaMask0,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask1 ha he o1 (agree.trans (skip0 a c1).1) h1 k1 v1_10 (by rw [(skip0 a c1).2];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask0,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishAdd0 ha he o1 agree c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishBegin (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = complete a)
    (h : Ready e a.preset 228 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaBegin a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaBegin a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runBegin ha he h keep g10 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask0 ha he o1 agree h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
