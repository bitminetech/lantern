import LanternProofs.ARM64.StoreCopy.Copy
import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Clear

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem relocate (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (orig : s.mem.read8 = m)
    (h : Ready e 24 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset))
    (g7 : get s 7 = addr (a.out+8))
    (g1 : get s 1 = addr (a.store+8))
    (g3 : get s 3 = addr (2216)) :
    ∃ t, Ready e 102 t ∧
      Segment e s t (eventsLog e a (moved 64 a)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,r1,t1⟩ := runCopy ha he en .fixed h ⟨g1,g7,g3⟩
  have v1_0 : get s1 0 = addr (a.store) := (r1.z0).trans g0
  have v1_2 : get s1 2 = addr (a.out) := (r1.z2).trans g2
  have v1_5 : get s1 5 = addr (a.validators) := (r1.z5).trans g5
  have v1_6 : get s1 6 = addr (offsetOf a) := (r1.z6).trans g6
  have v1_8 : get s1 8 = addr (nodeStride a.preset) := (r1.z8).trans g8
  have v1_7 : get s1 7 = addr (a.out+2224) := t1.dst
  rw [orig] at b1
  obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_6,v2_8,v2_7⟩ := runFixFirst ha he en h1 v1_0 v1_2 v1_5 v1_6 v1_8 v1_7
  obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_5,v3_6,v3_8,v3_7⟩ := runFixSecond ha he en h2 v2_0 v2_2 v2_5 v2_6 v2_8 v2_7
  obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_5,v4_6,v4_8,v4_7⟩ := runFixThird ha he en h3 v3_0 v3_2 v3_5 v3_6 v3_8 v3_7
  obtain ⟨fr,hd⟩ := Lantern.Proofs.StoreCopy.fixed he en b1 b2 b3 b4
  obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_5,v5_6,v5_8,v5_7,v5_1,v5_3⟩ := runNodeSetup ha he fr h4 v4_0 v4_2 v4_5 v4_6 v4_8 v4_7
  obtain ⟨s6,h6,p6,b6,r6,t6⟩ := runCopy ha he en .nodes h5 ⟨v5_1,v5_7,v5_3⟩
  have v6_0 : get s6 0 = addr (a.store) := (r6.z0).trans v5_0
  have v6_2 : get s6 2 = addr (a.out) := (r6.z2).trans v5_2
  have v6_5 : get s6 5 = addr (a.validators) := (r6.z5).trans v5_5
  have v6_6 : get s6 6 = addr (offsetOf a) := (r6.z6).trans v5_6
  have v6_8 : get s6 8 = addr (nodeStride a.preset) := (r6.z8).trans v5_8
  rw [b5] at b6
  have read := ((regions he en).2.1.moved he fr b6).1
  obtain ⟨s7,h7,p7,b7,v7_1,v7_7,v7_3,v7_5⟩ := runVoteSetup ha he read en h6 v6_0 v6_2 v6_5 v6_6 v6_8
  obtain ⟨s8,h8,p8,b8,r8,t8⟩ := runCopy ha he en .votes h7 ⟨v7_1,v7_7,v7_3⟩
  have v8_5 : get s8 5 = addr (a.validators-a.count) := (r8.z5).trans v7_5
  have v8_7 : get s8 7 = addr (cell a a.count) := t8.dst
  rw [b7] at b8
  have prg := relocated he en fr hd b6 b8
  obtain ⟨s9,h9,p9,b9⟩ := complete ha he en prg h8 v8_5 v8_7
  obtain ⟨s10,h10,p10,b10,v10_0⟩ := runGood ha h9
  obtain ⟨frame,ok⟩ := b9.done he en
  refine ⟨s10,h10,?_,by rw [b10];exact frame,by rw [b10,v10_0];exact ok⟩
  simp only [moved,appLog]
  exact p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10)))))))))

end Lantern.Proofs.ARM64.StoreCopy
