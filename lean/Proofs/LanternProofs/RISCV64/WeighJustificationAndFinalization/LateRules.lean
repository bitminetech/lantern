import LanternProofs.JustificationChoice
import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.PublishFinal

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

theorem finishSelect3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining4 a) (onMask : ¬ (bits a &&& 3) ≠ 3) (yes : ¬ (a.words 6).toNat+1 ≠ current a)
    (h : Ready e a.preset 400 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen3 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaSelect3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaSelect3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runSelect3 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  have prog : Progress m a s1.mem 0 := by rw [o1];exact beginWrite he
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishFinal ha he prog agree h1 k1 v1_10 (by rw [sourceEq,hit3 a onMask yes];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCompare3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining4 a) (onMask : ¬ (bits a &&& 3) ≠ 3) (small : (a.words 6).toNat+1 < 2^64)
    (h : Ready e a.preset 396 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen3 a))
    (g12 : s.reg 12 = addr (pick a))
    (g13 : s.reg 13 = addr ((a.words 6).toNat+1))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCompare3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCompare3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runCompare3 ha he small h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (a.words 6).toNat+1 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare3,ite_eq_left c1]
    have prog : Progress m a s1.mem 0 := by rw [o1];exact beginWrite he
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishFinal ha he prog agree h1 k1 v1_10 (by rw [sourceEq,mismatch3 a c1];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare3,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishSelect3 ha he o1 agree onMask c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishAdd3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 3) ≠ 3)
    (h : Ready e a.preset 380 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen3 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaAdd3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaAdd3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runAdd3 ha he orig h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 6).toNat+1
  · rw [ite_eq_left c1] at h1
    rw [viaAdd3,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail3 a onMask c1)⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd3,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCompare3 ha he o1 (agree.trans (valid3 a c1)) onMask (Nat.lt_of_not_le c1) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMask3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining3 a)
    (h : Ready e a.preset 364 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen3 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMask3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMask3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runMask3 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 3) ≠ 3
  · rw [ite_eq_left c1] at h1
    rw [viaMask3,ite_eq_left c1]
    have prog : Progress m a s1.mem 0 := by rw [o1];exact beginWrite he
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishFinal ha he prog (agree.trans (skip3 a c1).1) h1 k1 v1_10 (by rw [sourceEq,(skip3 a c1).2];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask3,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishAdd3 ha he o1 agree c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishSelect2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 7) ≠ 7) (yes : ¬ (a.words 6).toNat+2 ≠ current a)
    (h : Ready e a.preset 356 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen2 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaSelect2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaSelect2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runSelect2 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask3 ha he o1 agree h1 k1 v1_10 (by rw [hit2 a onMask yes];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCompare2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 7) ≠ 7) (small : (a.words 6).toNat+2 < 2^64)
    (h : Ready e a.preset 352 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen2 a))
    (g12 : s.reg 12 = addr (pick a))
    (g13 : s.reg 13 = addr ((a.words 6).toNat+2))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCompare2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCompare2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runCompare2 ha he small h keep g10 g11 g12 g13 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (a.words 6).toNat+2 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare2,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask3 ha he o1 agree h1 k1 v1_10 (by rw [mismatch2 a c1];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare2,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishSelect2 ha he o1 agree onMask c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishAdd2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 7) ≠ 7)
    (h : Ready e a.preset 336 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen2 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaAdd2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaAdd2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runAdd2 ha he orig h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 6).toNat+2
  · rw [ite_eq_left c1] at h1
    rw [viaAdd2,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail2 a onMask c1)⟩) h1 k1 v1_14
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd2,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCompare2 ha he o1 (agree.trans (valid2 a c1)) onMask (Nat.lt_of_not_le c1) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishMask2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m) (agree : ref a = remaining2 a)
    (h : Ready e a.preset 320 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (chosen2 a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaMask2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaMask2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_15,v1_16,v1_17⟩ := runMask2 ha he h keep g10 g11 g12 g14 g15 g16 g17
  have o1 : s1.mem = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 7) ≠ 7
  · rw [ite_eq_left c1] at h1
    rw [viaMask2,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishMask3 ha he o1 (agree.trans (skip2 a c1).1) h1 k1 v1_10 (by rw [(skip2 a c1).2];exact v1_11) v1_12 v1_14 v1_15 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask2,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishAdd2 ha he o1 agree c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_15 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
