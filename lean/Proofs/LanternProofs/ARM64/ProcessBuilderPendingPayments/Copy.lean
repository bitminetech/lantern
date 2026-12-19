import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Logs

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

theorem copyAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (hpr : Progress m a s.mem.read8 idx) (hi : idx < slots a) (yes : accepted a idx = true)
    (h : Ready e 60 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+(indices a idx).length)))
    (g6 : get s 6 = addr (a.count+(indices a idx).length))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e 72 t ∧
      Segment e s t (eventsLog e a (copying idx (indices a idx).length)) ∧
      Progress m a t.mem.read8 (idx+1) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+(indices a (idx+1)).length)) ∧
      get t 6 = addr (a.count+(indices a (idx+1)).length) ∧
      get t 11 = addr (header a) := by
  have hk := Nat.lt_of_le_of_lt (lengthLe a idx) hi
  have cp0 := hpr.start
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_11,v1_8⟩ := runTake0 ha he (cp0.words _ (by omega)) hi h g0 g1 g2 g3 g4 g5 g6 g11
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_11⟩ := runPut0 ha he en hk h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_11 v1_8
  rw [b1] at b2
  have cp1 := cp0.push he en hi (by decide) b2
  obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_11,v3_8⟩ := runTake1 ha he (cp1.words _ (by omega)) hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_11
  obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_11⟩ := runPut1 ha he en hk h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_11 v3_8
  rw [b3] at b4
  have cp2 := cp1.push he en hi (by decide) b4
  obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_11,v5_8⟩ := runTake2 ha he (cp2.words _ (by omega)) hi h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_11
  obtain ⟨s6,h6,p6,b6,v6_0,v6_1,v6_2,v6_3,v6_4,v6_5,v6_6,v6_11⟩ := runPut2 ha he en hk h5 v5_0 v5_1 v5_2 v5_3 v5_4 v5_5 v5_6 v5_11 v5_8
  rw [b5] at b6
  have cp3 := cp2.push he en hi (by decide) b6
  obtain ⟨s7,h7,p7,b7,v7_0,v7_1,v7_2,v7_3,v7_4,v7_5,v7_6,v7_11,v7_8⟩ := runTake3 ha he (cp3.words _ (by omega)) hi h6 v6_0 v6_1 v6_2 v6_3 v6_4 v6_5 v6_6 v6_11
  obtain ⟨s8,h8,p8,b8,v8_0,v8_1,v8_2,v8_3,v8_4,v8_5,v8_6,v8_11⟩ := runPut3 ha he en hk h7 v7_0 v7_1 v7_2 v7_3 v7_4 v7_5 v7_6 v7_11 v7_8
  rw [b7] at b8
  have cp4 := cp3.push he en hi (by decide) b8
  obtain ⟨s9,h9,p9,b9,v9_0,v9_1,v9_2,v9_3,v9_4,v9_5,v9_6,v9_11,v9_8⟩ := runTake4 ha he (cp4.words _ (by omega)) hi h8 v8_0 v8_1 v8_2 v8_3 v8_4 v8_5 v8_6 v8_11
  obtain ⟨s10,h10,p10,b10,v10_0,v10_1,v10_2,v10_3,v10_4,v10_5,v10_6,v10_11⟩ := runPut4 ha he en hk h9 v9_0 v9_1 v9_2 v9_3 v9_4 v9_5 v9_6 v9_11 v9_8
  rw [b9] at b10
  have cp5 := cp4.push he en hi (by decide) b10
  obtain ⟨s11,h11,p11,b11,v11_0,v11_1,v11_2,v11_3,v11_4,v11_5,v11_6,v11_11⟩ := runAdvance ha he hi h10 v10_0 v10_1 v10_2 v10_3 v10_4 v10_5 v10_6 v10_11
  have nx := cp5.finish yes
  rw [← b11] at nx
  rw [selected yes,List.length_append,List.length_singleton]
  exact ⟨s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),nx,v11_0,v11_1,v11_2,v11_3,v11_4,v11_5,v11_6,v11_11⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
