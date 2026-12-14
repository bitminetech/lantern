import LanternProofs.X86_64.lantern_node_size.Plan

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def startCommit (e : Env) : Trace :=
  [(e.base + addr 38, copy .r8 .rax)]

def variableAmount (room : Room) (raw count : Field) (extra : Nat) : Nat :=
  n room count * roundUp8 (n room raw + (extra - 7))

def widthPlan (e : Env) (a : Args) (room : Room) (raw : Field) (start len : Nat) (tail : RunPlan) :
    RunPlan :=
  nextPlan (n room raw < rawBytesLimit) ⟨widthTrace e raw start len, [readField a raw]⟩ tail

def variablePlan (e : Env) (a : Args) (room : Room) (width count : Field)
    (extra start len : Nat) (tail : RunPlan) : RunPlan :=
  nextPlan (variableAmount room width count extra < 2^64)
    ⟨variableTrace e count extra start len, [readField a count]⟩ tail

def sumPlan (e : Env) (off len total amount : Nat) (tail : RunPlan) : RunPlan :=
  nextPlan (total + amount < 2^64) ⟨accumulationTrace e off len, []⟩ tail

theorem sumConforms {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} {off len : Nat} (p : Point e off tr acs) (total amount : Nat)
    (ht : total < 2^64) (hw : amount < 2^64)
    (h8 : p.state.regs.get .r8 = addr total) (hx : p.state.regs.get .rax = addr amount)
    (hcode : instrAt off = some (binary .add .r8 .rax))
    (hguard : instrAt (off + 3) = some (guarded (off + 3) len))
    (hbound : off + 3 + len ≤ 502)
    (tail : RunPlan)
    (run : ∀ (q : Point e (off + 3 + len) (tr ++ accumulationTrace e off len) acs),
      total + amount < 2^64 → q.state.regs.get .r8 = addr (total + amount) →
      Conforms e a (tr ++ accumulationTrace e off len) acs tail) :
    Conforms e a tr acs (sumPlan e off len total amount tail) := by
  have replay := checkedAccumulate ha p hcode hguard hbound total amount ht hw h8 hx
  apply conformsIf ha
  · intro fit
    rw [ite_eq_left fit] at replay
    obtain ⟨q, r⟩ := replay
    simpa only [List.append_nil] using run q fit r
  · intro bad
    rw [ite_eq_right bad] at replay
    simpa only [List.append_nil] using replay

theorem widthConforms {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {tr acs} {raw : Field} {off len : Nat} (p : Point e off tr acs) (chunk : WidthPhase raw off len)
    (tail : RunPlan)
    (run : ∀ (q : Point e (off + len + 3 + 4 + 6) (tr ++ widthTrace e raw off len)
      (acs ++ [readField a raw])), n (decodeRoom m a.room) raw < rawBytesLimit →
      q.state.regs.get .rcx = addr (n (decodeRoom m a.room) raw) →
      q.state.regs.get .r8 = p.state.regs.get .r8 →
      Conforms e a (tr ++ widthTrace e raw off len) (acs ++ [readField a raw]) tail) :
    Conforms e a tr acs (widthPlan e a (decodeRoom m a.room) raw off len tail) := by
  let width := n (decodeRoom m a.room) raw
  have hw : width < 2^64 := (decodeRoom m a.room raw).toNat_lt
  have hb := chunk.bound
  have hloadSize : off + len ≤ 508 := by omega
  let p0 := loadRoom ha he p .rcx raw len (by decide) chunk.loadAt hloadSize
  have hcopySize : off + len + 3 ≤ 508 := by omega
  let p1 := copyRegister ha p0 .rax .rcx (by decide) chunk.copyAt hcopySize
  have hshiftSize : off + len + 3 + 4 ≤ 508 := by omega
  let p2 := shiftRightRegister ha p1 .rax 32 32 (by decide) rfl (by decide) chunk.shiftAt hshiftSize
  have hp0width : p0.state.regs.get .rcx = addr width := rfl
  have hp1width : p1.state.regs.get .rax = addr width :=
    (copyWrites ha p0 .rax .rcx (by decide) chunk.copyAt hcopySize).trans hp0width
  have hflag : Cc.eval .ne p2.state.flags = decide (rawBytesLimit ≤ width) := by
    have hf := shiftRightCheck ha p1 .rax 32 32 (by decide) rfl (by decide) chunk.shiftAt hshiftSize
    rw [hf, hp1width]
    exact decide_eq_decide.mpr ((not_congr (widthCheck (k := 32) hw)).trans Nat.not_lt)
  let delta := failureOffset - (off + len + 3 + 4 + 6)
  have hdest : off + len + 3 + 4 + 6 + delta = failureOffset := by
    change off + len + 3 + 4 + 6 + (502 - (off + len + 3 + 4 + 6)) = 502
    omega
  have hsize : off + len + 3 + 4 + 6 ≤ 508 := by omega
  apply conformsIf ha
  · intro hpass
    let q := jumpToFailure ha p2 .ne delta 6 false chunk.guardAt hsize hdest
      (hflag.trans (decide_eq_false (Nat.not_le_of_gt hpass)))
    let point : Point e (off + len + 3 + 4 + 6) (tr ++ widthTrace e raw off len)
        (acs ++ [readField a raw]) :=
      ⟨q.state, (by simpa only [widthTrace, readField, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using q.walked), q.pc, q.frame⟩
    have j := jumpValues ha p2 .ne delta 6 false chunk.guardAt hsize hdest
      (hflag.trans (decide_eq_false (Nat.not_le_of_gt hpass)))
    have hrcx : point.state.regs.get .rcx = addr width :=
      (congrArg (Regs.get · .rcx) j).trans
        ((shiftRightKeep ha p1 .rax 32 32 (by decide) rfl (by decide) chunk.shiftAt hshiftSize .rcx (by decide)).trans
          ((copyKeeps ha p0 .rax .rcx (by decide) chunk.copyAt hcopySize .rcx (by decide)).trans hp0width))
    have hr8 : point.state.regs.get .r8 = p.state.regs.get .r8 :=
      (congrArg (Regs.get · .r8) j).trans
        ((shiftRightKeep ha p1 .rax 32 32 (by decide) rfl (by decide) chunk.shiftAt hshiftSize .r8 (by decide)).trans
          ((copyKeeps ha p0 .rax .rcx (by decide) chunk.copyAt hcopySize .r8 (by decide)).trans
            (sizedLoadKeeps ha he p .rcx raw len (by decide) chunk.loadAt hloadSize .r8 (by decide))))
    exact run point hpass hrcx hr8
  · intro wide
    let q := jumpToFailure ha p2 .ne delta 6 true chunk.guardAt hsize hdest
      (hflag.trans (decide_eq_true (Nat.le_of_not_gt wide)))
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [widthTrace, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

theorem variableConforms {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {tr acs} {raw count : Field} {extra off len : Nat} (p : Point e off tr acs)
    (chunk : VariablePhase count extra off len) (hw : n (decodeRoom m a.room) raw < rawBytesLimit)
    (hreg : p.state.regs.get .rcx = addr (n (decodeRoom m a.room) raw))
    (tail : RunPlan)
    (run : ∀ (q : Point e (off + 8 + len + 3 + 6) (tr ++ variableTrace e count extra off len)
      (acs ++ [readField a count])), variableAmount (decodeRoom m a.room) raw count extra < 2^64 →
      q.state.regs.get .rax = addr (variableAmount (decodeRoom m a.room) raw count extra) →
      q.state.regs.get .r8 = p.state.regs.get .r8 →
      Conforms e a (tr ++ variableTrace e count extra off len) (acs ++ [readField a count]) tail) :
    Conforms e a tr acs (variablePlan e a (decodeRoom m a.room) raw count extra off len tail) := by
  have replay := checkedVariable ha he chunk p _ hw hreg
  dsimp only at replay
  apply conformsIf ha
  · intro fit
    split at replay
    · obtain ⟨q, h1, h2⟩ := replay
      exact run q fit h1 h2
    · rename_i bad
      exact (bad fit).elim
  · intro bad
    split at replay
    · rename_i fit
      exact (bad fit).elim
    · exact replay

theorem prependPlain {e : Env} {a : Args} {tr acs} (piece : Trace) (tail : RunPlan)
    (h : Conforms e a (tr ++ piece) acs tail) :
    Conforms e a tr acs ⟨⟨piece ++ tail.slice.trace, tail.slice.reads⟩, tail.value⟩ := by
  simp only [Conforms, ← List.append_assoc] at h ⊢
  exact h

end Lantern.Proofs.X86_64.lantern_node_size
