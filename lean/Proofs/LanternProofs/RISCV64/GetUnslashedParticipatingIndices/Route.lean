import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Traverse

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule m a last path)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.bitPtr))
    (g12 : s.reg 12 = addr (a.epochPtr))
    (g13 : s.reg 13 = addr (a.scratch))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem := fun q _ => congrFun orig q
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_6,v1_5⟩ := runRoom ha he read h keep g10 g11 g12 g13 g14
  have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem := by rw [b1];exact read
  cases sched with
  | roomFail bad =>
    rw [ite_eq_left bad] at h1
    have no : ¬enough a := fun h => (Nat.not_lt.mpr h.1) bad
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runShort ha h1 k1
    have same : s9.mem = m := by rw [b9,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem := fun q _ => congrFun same q
    refine ⟨u9,s9,h9,p1.join (p9),frame,k9,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_right no,v9_10]
    exact ⟨rfl,same⟩
  | short room bad =>
    rw [ite_eq_right (Nat.not_lt.mpr room)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_6⟩ := runScratch ha he read1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_6 v1_5
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
    rw [ite_eq_left bad] at h2
    have no : ¬enough a := fun h => (Nat.not_lt.mpr h.2) bad
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runShort ha h2 k2
    have same : s9.mem = m := by rw [b9,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem := fun q _ => congrFun same q
    refine ⟨u9,s9,h9,p1.join (p2.join (p9)),frame,k9,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_right no,v9_10]
    exact ⟨rfl,same⟩
  | zero en ne hz =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_6⟩ := runScratch ha he read1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_6 v1_5
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_13,v3_14,v3_15,v3_6,v3_7,v3_5⟩ := runEpoch ha he read2 h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_6
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_13,v4_14,v4_15,v4_6,v4_7,v4_5⟩ := runZero ha he h3 k3 v3_10 v3_12 v3_13 v3_14 v3_15 v3_6 v3_7 v3_5
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_left hz] at h4
    have no : ¬recent a := by unfold recent;omega
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runInvalid ha h4 k4
    have same : s9.mem = m := by rw [b9,b4,b3,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem := fun q _ => congrFun same q
    refine ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),frame,k9,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_right no,v9_10]
    exact ⟨rfl,same⟩
  | invalid en ne nz old =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_6⟩ := runScratch ha he read1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_6 v1_5
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_13,v3_14,v3_15,v3_6,v3_7,v3_5⟩ := runEpoch ha he read2 h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_6
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_13,v4_14,v4_15,v4_6,v4_7,v4_5⟩ := runZero ha he h3 k3 v3_10 v3_12 v3_13 v3_14 v3_15 v3_6 v3_7 v3_5
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_right nz] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_13,v5_14,v5_15,v5_6,v5_7⟩ := runPrevious ha he nz h4 k4 v4_10 v4_12 v4_13 v4_14 v4_15 v4_6 v4_7 v4_5
    have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem := by rw [b5,b4,b3,b2,b1];exact read
    rw [ite_eq_left old] at h5
    have no : ¬recent a := by unfold recent;omega
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runInvalid ha h5 k5
    have same : s9.mem = m := by rw [b9,b5,b4,b3,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem := fun q _ => congrFun same q
    refine ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p9))))),frame,k9,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_right no,v9_10]
    exact ⟨rfl,same⟩
  | cur en yes =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_6⟩ := runScratch ha he read1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_6 v1_5
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_13,v3_14,v3_15,v3_6,v3_7,v3_5⟩ := runEpoch ha he read2 h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_6
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem := by rw [b3,b2,b1];exact read
    rw [ite_eq_left yes] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_13,v4_14,v4_15,v4_6,v4_7,v4_11⟩ := runCur ha he read3 h3 k3 v3_10 v3_12 v3_13 v3_14 v3_15 v3_6 v3_7
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem := by rw [b4,b3,b2,b1];exact read
    have yesEpoch : recent a := Or.inr yes
    have val : s4.reg 11 = addr (selected a) := by rw [v4_11,selected,ite_eq_left yes]
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_11,v7_12,v7_13,v7_14,v7_15⟩ := runInit ha he read4 en.1 h4 k4 v4_10 v4_12 v4_13 v4_14 v4_15 v4_6 v4_7 val
    obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_11,v8_12,v8_13,v8_14,v8_15,v8_16,v8_17⟩ := runBeginScan ha he h7 k7 v7_10 v7_11 v7_12 v7_13 v7_14 v7_15
    have fr := read4.step (outSpan he en.1 (off:=8) (by decide)) b7
    rw [← b8] at fr
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := traverseAll ha he en.1 (idx:=0) (j:=0) fr (Nat.zero_add _) (Nat.le_refl _) h8 k8 v8_10 v8_11 v8_12 v8_13 v8_14 v8_15 v8_16 v8_17
    have frame := Filled.frame en.1 b9 (by rw [Nat.zero_add];exact indicesBound) fr
    rw [b8] at b9
    rw [b4,b3,b2,b1,orig] at b7
    refine ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p7.join (p8.join (p9)))))),frame,k9,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_left yesEpoch,v9_10]
    exact ⟨rfl,filled he en.1 b7 b9⟩
  | prev en ne nz old =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_6⟩ := runScratch ha he read1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_6 v1_5
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_13,v3_14,v3_15,v3_6,v3_7,v3_5⟩ := runEpoch ha he read2 h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_6
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_13,v4_14,v4_15,v4_6,v4_7,v4_5⟩ := runZero ha he h3 k3 v3_10 v3_12 v3_13 v3_14 v3_15 v3_6 v3_7 v3_5
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_right nz] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_13,v5_14,v5_15,v5_6,v5_7⟩ := runPrevious ha he nz h4 k4 v4_10 v4_12 v4_13 v4_14 v4_15 v4_6 v4_7 v4_5
    have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem := by rw [b5,b4,b3,b2,b1];exact read
    rw [ite_eq_right (not_not_intro old)] at h5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_12,v6_13,v6_14,v6_15,v6_6,v6_7,v6_11⟩ := runPrev ha he read5 h5 k5 v5_10 v5_12 v5_13 v5_14 v5_15 v5_6 v5_7
    have read6 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s6.mem := by rw [b6,b5,b4,b3,b2,b1];exact read
    have yesEpoch : recent a := Or.inl old
    have val : s6.reg 11 = addr (selected a) := by rw [v6_11,selected,ite_eq_right ne]
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_11,v7_12,v7_13,v7_14,v7_15⟩ := runInit ha he read6 en.1 h6 k6 v6_10 v6_12 v6_13 v6_14 v6_15 v6_6 v6_7 val
    obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_11,v8_12,v8_13,v8_14,v8_15,v8_16,v8_17⟩ := runBeginScan ha he h7 k7 v7_10 v7_11 v7_12 v7_13 v7_14 v7_15
    have fr := read6.step (outSpan he en.1 (off:=8) (by decide)) b7
    rw [← b8] at fr
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := traverseAll ha he en.1 (idx:=0) (j:=0) fr (Nat.zero_add _) (Nat.le_refl _) h8 k8 v8_10 v8_11 v8_12 v8_13 v8_14 v8_15 v8_16 v8_17
    have frame := Filled.frame en.1 b9 (by rw [Nat.zero_add];exact indicesBound) fr
    rw [b8] at b9
    rw [b6,b5,b4,b3,b2,b1,orig] at b7
    refine ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),frame,k9,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_left yesEpoch,v9_10]
    exact ⟨rfl,filled he en.1 b7 b9⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
