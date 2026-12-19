import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Traverse

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule m a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.bitPtr))
    (g2 : get s 2 = addr (a.epochPtr))
    (g3 : get s 3 = addr (a.scratch))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8 := fun q _ => congrFun orig q
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_9,v1_8⟩ := runRoom ha he read h g0 g1 g2 g3 g4
  have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem.read8 := by rw [b1];exact read
  cases sched with
  | roomFail bad =>
    rw [ite_eq_left bad] at h1
    have no : ¬enough a := fun h => (Nat.not_lt.mpr h.1) bad
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runShort ha h1
    have same : s9.mem.read8 = m := by rw [b9,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read8 := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p9),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_right no,v9_0]
    exact ⟨rfl,same⟩
  | short room bad =>
    rw [ite_eq_right (Nat.not_lt.mpr room)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_9⟩ := runScratch ha he read1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_9 v1_8
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
    rw [ite_eq_left bad] at h2
    have no : ¬enough a := fun h => (Nat.not_lt.mpr h.2) bad
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runShort ha h2
    have same : s9.mem.read8 = m := by rw [b9,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read8 := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p2.join (p9)),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_right no,v9_0]
    exact ⟨rfl,same⟩
  | zero en ne hz =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_9⟩ := runScratch ha he read1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_9 v1_8
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_3,v3_4,v3_5,v3_9,v3_10,v3_8⟩ := runEpoch ha he read2 h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read8 := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_3,v4_4,v4_5,v4_9,v4_10,v4_8⟩ := runZero ha he h3 v3_0 v3_2 v3_3 v3_4 v3_5 v3_9 v3_10 v3_8
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read8 := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_left hz] at h4
    have no : ¬recent a := by unfold recent;omega
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runInvalid ha h4
    have same : s9.mem.read8 = m := by rw [b9,b4,b3,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read8 := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_right no,v9_0]
    exact ⟨rfl,same⟩
  | invalid en ne nz old =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_9⟩ := runScratch ha he read1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_9 v1_8
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_3,v3_4,v3_5,v3_9,v3_10,v3_8⟩ := runEpoch ha he read2 h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read8 := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_3,v4_4,v4_5,v4_9,v4_10,v4_8⟩ := runZero ha he h3 v3_0 v3_2 v3_3 v3_4 v3_5 v3_9 v3_10 v3_8
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read8 := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_right nz] at h4
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_3,v5_4,v5_5,v5_9,v5_10⟩ := runPrevious ha he nz h4 v4_0 v4_2 v4_3 v4_4 v4_5 v4_9 v4_10 v4_8
    have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem.read8 := by rw [b5,b4,b3,b2,b1];exact read
    rw [ite_eq_left old] at h5
    have no : ¬recent a := by unfold recent;omega
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runInvalid ha h5
    have same : s9.mem.read8 = m := by rw [b9,b5,b4,b3,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read8 := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p9))))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_right no,v9_0]
    exact ⟨rfl,same⟩
  | cur en yes =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_9⟩ := runScratch ha he read1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_9 v1_8
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_3,v3_4,v3_5,v3_9,v3_10,v3_8⟩ := runEpoch ha he read2 h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read8 := by rw [b3,b2,b1];exact read
    rw [ite_eq_left yes] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_3,v4_4,v4_5,v4_9,v4_10,v4_1⟩ := runCur ha he read3 h3 v3_0 v3_2 v3_3 v3_4 v3_5 v3_9 v3_10
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read8 := by rw [b4,b3,b2,b1];exact read
    have yesEpoch : recent a := Or.inr yes
    have val : get s4 1 = addr (selected a) := by rw [v4_1,selected,ite_eq_left yes]
    obtain ⟨s7,h7,p7,b7,v7_0,v7_1,v7_2,v7_3,v7_4,v7_5⟩ := runInit ha he read4 en.1 h4 v4_0 v4_2 v4_3 v4_4 v4_5 v4_9 v4_10 val
    obtain ⟨s8,h8,p8,b8,v8_0,v8_1,v8_2,v8_3,v8_4,v8_5,v8_6,v8_7⟩ := runBeginScan ha he h7 v7_0 v7_1 v7_2 v7_3 v7_4 v7_5
    have fr := read4.step (outSpan he en.1 (off:=8) (by decide)) b7
    rw [← b8] at fr
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := traverseAll ha he en.1 (idx:=0) (j:=0) fr (Nat.zero_add _) (Nat.le_refl _) h8 v8_0 v8_1 v8_2 v8_3 v8_4 v8_5 v8_6 v8_7
    have frame := Filled.frame en.1 b9 (by rw [Nat.zero_add];exact indicesBound) fr
    rw [b8] at b9
    rw [b4,b3,b2,b1,orig] at b7
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p7.join (p8.join (p9)))))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_left yesEpoch,v9_0]
    exact ⟨rfl,filled he en.1 b7 b9⟩
  | prev en ne nz old =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_9⟩ := runScratch ha he read1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_9 v1_8
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_3,v3_4,v3_5,v3_9,v3_10,v3_8⟩ := runEpoch ha he read2 h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read8 := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_3,v4_4,v4_5,v4_9,v4_10,v4_8⟩ := runZero ha he h3 v3_0 v3_2 v3_3 v3_4 v3_5 v3_9 v3_10 v3_8
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read8 := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_right nz] at h4
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_3,v5_4,v5_5,v5_9,v5_10⟩ := runPrevious ha he nz h4 v4_0 v4_2 v4_3 v4_4 v4_5 v4_9 v4_10 v4_8
    have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem.read8 := by rw [b5,b4,b3,b2,b1];exact read
    rw [ite_eq_right (not_not_intro old)] at h5
    obtain ⟨s6,h6,p6,b6,v6_0,v6_2,v6_3,v6_4,v6_5,v6_9,v6_10,v6_1⟩ := runPrev ha he read5 h5 v5_0 v5_2 v5_3 v5_4 v5_5 v5_9 v5_10
    have read6 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s6.mem.read8 := by rw [b6,b5,b4,b3,b2,b1];exact read
    have yesEpoch : recent a := Or.inl old
    have val : get s6 1 = addr (selected a) := by rw [v6_1,selected,ite_eq_right ne]
    obtain ⟨s7,h7,p7,b7,v7_0,v7_1,v7_2,v7_3,v7_4,v7_5⟩ := runInit ha he read6 en.1 h6 v6_0 v6_2 v6_3 v6_4 v6_5 v6_9 v6_10 val
    obtain ⟨s8,h8,p8,b8,v8_0,v8_1,v8_2,v8_3,v8_4,v8_5,v8_6,v8_7⟩ := runBeginScan ha he h7 v7_0 v7_1 v7_2 v7_3 v7_4 v7_5
    have fr := read6.step (outSpan he en.1 (off:=8) (by decide)) b7
    rw [← b8] at fr
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := traverseAll ha he en.1 (idx:=0) (j:=0) fr (Nat.zero_add _) (Nat.le_refl _) h8 v8_0 v8_1 v8_2 v8_3 v8_4 v8_5 v8_6 v8_7
    have frame := Filled.frame en.1 b9 (by rw [Nat.zero_add];exact indicesBound) fr
    rw [b8] at b9
    rw [b6,b5,b4,b3,b2,b1,orig] at b7
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_left yesEpoch,v9_0]
    exact ⟨rfl,filled he en.1 b7 b9⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
