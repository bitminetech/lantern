import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Relocate

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem reject (ha : admitted e m a) (he : Entry m a) (no : ¬sufficient a)
    (orig : s.mem = m)
    (h : Ready e a.preset 408 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 412 v t ∧
      Segment e u s v t (eventsLog e a ([.bad])) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10⟩ := runBad ha h keep
  refine ⟨u1,s1,h1,p1,?_,k1,?_⟩
  · rw [b1,orig];exact fun _ _ => rfl
  · rw [b1,orig,v1_10]
    refine ⟨fitsRoom_iff he,?_⟩
    rw [ite_eq_right no]
    exact ⟨rfl,rfl⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt}
    (sched : Schedule 32 a last path)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g11 : s.reg 11 = addr (a.room))
    (g12 : s.reg 12 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  cases sched with
  | blocks stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_left stop] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := reject ha he no o1 h1 k1
    exact ⟨u8,s8,h8,p1.join (p8),b8,k8,res⟩
  | count b stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_14⟩ := runCount ha he o1 h1 k1 v1_10 v1_12 v1_15 v1_14
    rw [ite_eq_left stop] at h2
    have o2 : s2.mem = m := by rw [b2,b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := reject ha he no o2 h2 k2
    exact ⟨u8,s8,h8,p1.join (p2.join (p8)),b8,k8,res⟩
  | mul b c stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_14⟩ := runCount ha he o1 h1 k1 v1_10 v1_12 v1_15 v1_14
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_15,v3_14,v3_5⟩ := runMultiply ha he h2 k2 v2_10 v2_12 v2_15 v2_14
    rw [ite_eq_left stop] at h3
    have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := reject ha he no o3 h3 k3
    exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p8))),b8,k8,res⟩
  | add b c j stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_14⟩ := runCount ha he o1 h1 k1 v1_10 v1_12 v1_15 v1_14
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_15,v3_14,v3_5⟩ := runMultiply ha he h2 k2 v2_10 v2_12 v2_15 v2_14
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_15,v4_16,v4_5⟩ := runOffset ha he j h3 k3 v3_10 v3_12 v3_15 v3_14 v3_5
    rw [ite_eq_left stop] at h4
    have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := reject ha he no o4 h4 k4
    exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p4.join (p8)))),b8,k8,res⟩
  | offset b c j k stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_14⟩ := runCount ha he o1 h1 k1 v1_10 v1_12 v1_15 v1_14
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_15,v3_14,v3_5⟩ := runMultiply ha he h2 k2 v2_10 v2_12 v2_15 v2_14
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_15,v4_16,v4_5⟩ := runOffset ha he j h3 k3 v3_10 v3_12 v3_15 v3_14 v3_5
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_15,v5_16,v5_5,v5_13⟩ := runHeader ha he o4 k h4 k4 v4_10 v4_12 v4_15 v4_16 v4_5
    rw [ite_eq_left stop] at h5
    have o5 : s5.mem = m := by rw [b5,b4,b3,b2,b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := reject ha he no o5 h5 k5
    exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p8))))),b8,k8,res⟩
  | space b c j k l stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_14⟩ := runCount ha he o1 h1 k1 v1_10 v1_12 v1_15 v1_14
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_15,v3_14,v3_5⟩ := runMultiply ha he h2 k2 v2_10 v2_12 v2_15 v2_14
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_15,v4_16,v4_5⟩ := runOffset ha he j h3 k3 v3_10 v3_12 v3_15 v3_14 v3_5
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_15,v5_16,v5_5,v5_13⟩ := runHeader ha he o4 k h4 k4 v4_10 v4_12 v4_15 v4_16 v4_5
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_12,v6_15,v6_16,v6_5⟩ := runCapacity ha he l h5 k5 v5_10 v5_12 v5_15 v5_16 v5_5 v5_13
    rw [ite_eq_left stop] at h6
    have o6 : s6.mem = m := by rw [b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := reject ha he no o6 h6 k6
    exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p8)))))),b8,k8,res⟩
  | ok en =>
    obtain ⟨b,c,j,k,l,z⟩ := (tests he).mp en
    change offsetOf a < 2^64 at k
    change offsetOf a ≤ a.capacity at l
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_15,v1_14⟩ := runBlocks ha he orig h keep g10 g11 g12
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_14⟩ := runCount ha he o1 h1 k1 v1_10 v1_12 v1_15 v1_14
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_15,v3_14,v3_5⟩ := runMultiply ha he h2 k2 v2_10 v2_12 v2_15 v2_14
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_15,v4_16,v4_5⟩ := runOffset ha he j h3 k3 v3_10 v3_12 v3_15 v3_14 v3_5
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_15,v5_16,v5_5,v5_13⟩ := runHeader ha he o4 k h4 k4 v4_10 v4_12 v4_15 v4_16 v4_5
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_12,v6_15,v6_16,v6_5⟩ := runCapacity ha he l h5 k5 v5_10 v5_12 v5_15 v5_16 v5_5 v5_13
    rw [ite_eq_right (by omega)] at h6
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_12,v7_15,v7_16,v7_5,v7_30,v7_17,v7_11,v7_13⟩ := runSetup ha he h6 k6 v6_10 v6_12 v6_15 v6_16 v6_5
    have o7 : s7.mem = m := by rw [b7,b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨u8,s8,h8,p8,b8,k8,res⟩ := relocate ha he en o7 h7 k7 v7_10 v7_12 v7_15 v7_16 v7_5 v7_30 v7_17 v7_11 v7_13
    exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8))))))),b8,k8,res⟩

end Lantern.Proofs.RISCV64.StoreCopy
