import LanternProofs.X86_64.lantern_node_size.Linear
import LanternProofs.X86_64.lantern_node_size.Phases

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 6000000

structure WidthPhase (field : Field) (start len : Nat) where
  loadAt : instrAt start = some (load .rcx field.offset len)
  copyAt : instrAt (start + len) = some (copy .rax .rcx)
  shiftAt : instrAt (start + len + 3) = some (shift .shr .rax 32)
  guardAt : instrAt (start + len + 3 + 4) = some (guarded (start + len + 3 + 4) 6 .ne)
  bound : start + len + 3 + 4 + 6 ≤ 502

theorem requestPhase : WidthPhase .requestBytes 0 4 := ⟨rfl, rfl, rfl, rfl, by decide⟩
theorem responsePhase : WidthPhase .responseBytes 41 7 := ⟨rfl, rfl, rfl, rfl, by decide⟩

def widthTrace (e : Env) (f : Field) (off len : Nat) : List (Val × Instr) :=
  [(e.base + addr off, load .rcx f.offset len),
   (e.base + addr (off + len), copy .rax .rcx),
   (e.base + addr (off + len + 3), shift .shr .rax 32),
   (e.base + addr (off + len + 3 + 4), guarded (off + len + 3 + 4) 6 .ne)]

def copyRegister {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst src : GPR)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some (copy dst src)) (hs : off + 3 ≤ 508) :
    Point e (off + 3) (tr ++ [(e.base + addr off, copy dst src)]) acs := by
  let q := assign ha p (copy dst src) dst (p.state.regs.get src) hdst hin hs
    (movRegStep _ _ _ p.frame.live) (data := []) rfl
  exact ⟨q.state, by simpa only [List.append_nil] using q.walked, q.pc, q.frame⟩

theorem copyKeeps {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst src : GPR)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some (copy dst src)) (hs : off + 3 ≤ 508) (r : GPR)
    (hne : dst ≠ r) :
    (copyRegister ha p dst src hdst hin hs).state.regs.get r = p.state.regs.get r :=
  Regs.get_set_ne _ _ _ _ hne

theorem copyWrites {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst src : GPR)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some (copy dst src)) (hs : off + 3 ≤ 508) :
    (copyRegister ha p dst src hdst hin hs).state.regs.get dst = p.state.regs.get src :=
  Regs.get_set_same _ _ _

theorem sizedLoadKeeps {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR)
    (field : Field) (len : Nat)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some (load dst field.offset len)) (hs : off + len ≤ 508)
    (g : GPR) (hne : dst ≠ g) :
    (loadRoom ha he p dst field len hdst hin hs).state.regs.get g = p.state.regs.get g :=
  Regs.get_set_ne _ _ _ _ hne

theorem checkedWidth {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {field : Field} {off len : Nat} (w : WidthPhase field off len)
    {tr acs} (p : Point e off tr acs) :
    if n (decodeRoom m a.room) field < rawBytesLimit then
      ∃ q : Point e (off + len + 3 + 4 + 6) (tr ++ widthTrace e field off len)
          (acs ++ [readField a field]),
        q.state.regs.get .rcx = addr (n (decodeRoom m a.room) field) ∧
        q.state.regs.get .r8 = p.state.regs.get .r8
    else Nonempty (Point e failureOffset (tr ++ widthTrace e field off len)
      (acs ++ [readField a field])) := by
  let width := n (decodeRoom m a.room) field
  have hw : width < 2^64 := (decodeRoom m a.room field).toNat_lt
  have hb := w.bound
  have hloadSize : off + len ≤ 508 := by omega
  let p0 := loadRoom ha he p .rcx field len (by decide) w.loadAt hloadSize
  have hcopySize : off + len + 3 ≤ 508 := by omega
  let p1 := copyRegister ha p0 .rax .rcx (by decide) w.copyAt hcopySize
  have hshiftSize : off + len + 3 + 4 ≤ 508 := by omega
  let p2 := shiftRightRegister ha p1 .rax 32 32 (by decide) rfl (by decide) w.shiftAt hshiftSize
  have hp0width : p0.state.regs.get .rcx = addr width := rfl
  have hp1width : p1.state.regs.get .rax = addr width :=
    (copyWrites ha p0 .rax .rcx (by decide) w.copyAt hcopySize).trans hp0width
  have hflag : Cc.eval .ne p2.state.flags = decide (rawBytesLimit ≤ width) := by
    have hf := shiftRightCheck ha p1 .rax 32 32 (by decide) rfl (by decide) w.shiftAt hshiftSize
    rw [hf, hp1width]
    exact decide_eq_decide.mpr ((not_congr (widthCheck (k := 32) hw)).trans Nat.not_lt)
  let delta := failureOffset - (off + len + 3 + 4 + 6)
  have hdest : off + len + 3 + 4 + 6 + delta = failureOffset := by
    change off + len + 3 + 4 + 6 + (502 - (off + len + 3 + 4 + 6)) = 502
    omega
  have hsize : off + len + 3 + 4 + 6 ≤ 508 := by omega
  split
  · rename_i hpass
    let q := jumpToFailure ha p2 .ne delta 6 false w.guardAt hsize hdest
      (hflag.trans (decide_eq_false (Nat.not_le_of_gt hpass)))
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, ?_, ?_⟩
    · simpa only [widthTrace, readField, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using q.walked
    · have j := jumpValues ha p2 .ne delta 6 false w.guardAt hsize hdest
          (hflag.trans (decide_eq_false (Nat.not_le_of_gt hpass)))
      exact (congrArg (Regs.get · .rcx) j).trans
        ((shiftRightKeep ha p1 .rax 32 32 (by decide) rfl (by decide) w.shiftAt hshiftSize .rcx (by decide)).trans
          ((copyKeeps ha p0 .rax .rcx (by decide) w.copyAt hcopySize .rcx (by decide)).trans hp0width))
    · have j := jumpValues ha p2 .ne delta 6 false w.guardAt hsize hdest
          (hflag.trans (decide_eq_false (Nat.not_le_of_gt hpass)))
      exact (congrArg (Regs.get · .r8) j).trans
        ((shiftRightKeep ha p1 .rax 32 32 (by decide) rfl (by decide) w.shiftAt hshiftSize .r8 (by decide)).trans
          ((copyKeeps ha p0 .rax .rcx (by decide) w.copyAt hcopySize .r8 (by decide)).trans
            (sizedLoadKeeps ha he p .rcx field len (by decide) w.loadAt hloadSize .r8 (by decide))))
  · rename_i hpass
    let q := jumpToFailure ha p2 .ne delta 6 true w.guardAt hsize hdest
      (hflag.trans (decide_eq_true (Nat.le_of_not_gt hpass)))
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [widthTrace, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

end Lantern.Proofs.X86_64.lantern_node_size
