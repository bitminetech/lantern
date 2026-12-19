import LanternProofs.ARM64.GetIndexedPayloadAttestation.WalkCopy
import LanternProofs.ARM64.GetIndexedPayloadAttestation.WalkGroups
import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Safe

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

def Exit (m : Lantern.Reference.Memory) (a : Args) (t : State) : EndAt → Prop
  | .sort => sufficient a ∧ available a ∧ Copied m a t.mem.read8 18 ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (a.out+16)
  | _ => Unchanged m a t.mem.read8 ∧ Result m a (get t 0).toNat t.mem.read8

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path)
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.vote))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Exit m a t last := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3⟩ := runRoom ha he orig h g0 g1 g2 g3
  cases sched with
  | small no =>
    rw [ite_eq_left no] at h1
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runShort ha h1
    exact ⟨s2,h2,p1.join (p2),by simp only [Exit];rw [b2,b1,orig,v2_0];exact ⟨fun _ _ => rfl,short (Nat.not_le_of_lt no)⟩⟩
  | early en low =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_4,v2_5,v2_7⟩ := runFork ha he o1 h1 v1_0 v1_1 v1_2 v1_3
    rw [ite_eq_left low] at h2
    obtain ⟨s3,h3,p3,b3,v3_0⟩ := runInvalid ha h2
    exact ⟨s3,h3,p1.join (p2.join (p3)),by simp only [Exit];rw [b3,b2,b1,orig,v3_0];exact ⟨fun _ _ => rfl,invalid he en (fun h => Nat.not_le_of_lt low h.1)⟩⟩
  | stale en late out =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_4,v2_5,v2_7⟩ := runFork ha he o1 h1 v1_0 v1_1 v1_2 v1_3
    rw [ite_eq_right (Nat.not_lt_of_ge late)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_3,v3_4,v3_7⟩ := runWindow ha he h2 v2_0 v2_1 v2_3 v2_4 v2_5 v2_7
    rw [ite_eq_left out] at h3
    obtain ⟨s4,h4,p4,b4,v4_0⟩ := runInvalid ha h3
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by simp only [Exit];rw [b4,b3,b2,b1,orig,v4_0];exact ⟨fun _ _ => rfl,invalid he en (fun h => out h.2)⟩⟩
  | sort en hit =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_4,v2_5,v2_7⟩ := runFork ha he o1 h1 v1_0 v1_1 v1_2 v1_3
    have late := hit.1
    rw [ite_eq_right (Nat.not_lt_of_ge late)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_3,v3_4,v3_7⟩ := runWindow ha he h2 v2_0 v2_1 v2_3 v2_4 v2_5 v2_7
    rw [ite_eq_right (fun h => h hit.2)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩ := runSetup ha he hit h3 v3_0 v3_1 v3_3 v3_4 v3_7
    have r4 : Progress m a s4.mem.read8 (pos a 0 0) := by
      rw [b4,b3,b2,b1,orig,show pos a 0 0 = 0 by simp [pos]]
      exact begin _ _
    obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_6⟩ := walkGroups ha he en hit (j:=0) (n:=groups a.preset) (by omega) r4
      (by rw [ite_eq_left (sizes a).1];exact h4) (by rw [show pos a 0 0 = 0 by simp [pos]];exact v4_0) v4_1 (by rw [show pos a 0 0 = 0 by simp [pos]];exact v4_2) v4_3 v4_6
    rw [posDone] at b5 v5_2
    obtain ⟨s6,h6,p6,b6,v6_1,v6_2,v6_3⟩ := runHeader ha he en hit h5 v5_1 v5_2 v5_3
    obtain ⟨s7,h7,p7,b7,v7_0,v7_1,v7_2,v7_3,v7_6⟩ := runLength ha he en hit h6 v6_1 v6_2 v6_3
    have r7 := b5.headers he en hit b6 b7
    obtain ⟨s8,h8,p8,b8,v8_0,v8_1,v8_2,v8_3,v8_6⟩ := walkCopy ha he en hit (idx:=0) (n:=6) rfl r7
      (by rw [ite_eq_left (by decide : 0 < 6)];exact h7) v7_0 v7_1 v7_2 v7_3 v7_6
    obtain ⟨s9,h9,p9,b9,v9_0,v9_1⟩ := runTail ha h8 v8_0 v8_3
    rw [successful,appLog,appLog,appLog,appLog]
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),⟨en,hit,by rw [b9];exact b8,v9_0,v9_1⟩⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
