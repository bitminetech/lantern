import LanternProofs.ARM64.ShuffledPermutation.Cycle

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



variable {u : State} {j b y len : Nat}
theorem resume (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u i n j)
    {off : BitVec 64} (site : Site a.preset i b len off) (hy : y < 2^64) (val : get u b = addr y)
    (dest : Destination e a p) (loc : if i = 45 then addr (buf e+40) = addr p else
      get u 27 + (get u 28 <<< 5) = addr p) :
    ∃ s t log, HashRun e (i+6) len p s t log ∧ Round e m a t (i+7) n j ∧
      Segment e u t (preparations e i ++ log) ∧
      seedAt s.mem.read8 (buf e) = seedAt m a.seed ∧
      u64At s.mem.read8 (buf e+32) = y ∧ get t 25 = get u 25 ∧ get t 28 = get u 28 ∧
      (∀ q, Within a.out a.outBytes q → t.mem.read8 q = u.mem.read8 q) ∧
      ∀ q, Within a.work a.workBytes q → ¬Within p 32 q → t.mem.read8 q = u.mem.read8 q := by
  obtain ⟨s,c,call,keep,last,size,eq1⟩ := stage ha h.toReady site hy val loc
  have saved : get s 18 = get e.state 18 := (keep _ (by decide) (by decide)).trans h.saved
  obtain ⟨t,log,run,ht,kept,eq2⟩ := hash ha c dest saved size (by have := site.length;omega)
  have reg (k) (lo : 19 ≤ k) (hi : k ≤ 28) : get t k = get u k :=
    (kept k lo hi).trans (keep k (by omega) hi)
  have same (q) (hq : Within (low e) 128 q) : t.mem.read8 q = u.mem.read8 q := by
    have ns : ¬Within p 32 q := by
      intro hw
      rcases dest.kind q hw with z|z
      · exact z.2 (by unfold Within at *;omega)
      exact (ha.2.stackApart q (localStack ha (by unfold Within at *;omega))).2.2 (.inl z.1)
    exact (eq2 q (.inr (by unfold Within at *;omega)) ns).trans (eq1 q (.inr hq))
  have regs : Saved e t.mem.read8 := Saved.keep ha h.regs (fun q hq => same q (by unfold Within at *;omega))
  have other (q) (ns : ¬stack e q) (nw : ¬Within p 32 q) : t.mem.read8 q = u.mem.read8 q :=
    (eq2 q (.inl ns) nw).trans (eq1 q (.inl ns))
  have frame : Frame e a m t.mem.read8 := by
    intro q nw ns
    have no (hw : Within p 32 q) : False :=
      (dest.kind q hw).elim (fun v => ns (localStack ha v.1)) (fun v => nw (.inl v.1))
    exact (other q ns no).trans (h.frame q nw ns)
  have out (q) (ho : Within a.out a.outBytes q) : t.mem.read8 q = u.mem.read8 q := by
    have ns : ¬stack e q := fun hs => (ha.2.stackApart q hs).2.2 (.inr ho)
    exact other q ns (fun hw => (dest.kind q hw).elim (fun v => ns (localStack ha v.1))
      (fun v => Lantern.Reference.ShuffledPermutation.disjoint l.entry v.1 ho))
  have work (q) (hw : Within a.work a.workBytes q) := other q
    (fun hs => (ha.2.stackApart q hs).2.2 (.inl hw))
  have heads : Headers a t.mem.read8 n := by
    apply h.heads.keep l
    have wf := l.entry.workHeader
    have ofit := l.enough.2
    intro q hq
    rcases hq with hw|ho
    · have ww : Within a.work a.workBytes q := by unfold Within at *;omega
      apply work q ww
      intro z
      rcases dest.kind q z with v|v
      · exact (ha.2.stackApart q (localStack ha v.1)).2.2 (.inl ww)
      exact v.2 hw
    · exact out q (by unfold Within at *;omega)
  refine ⟨s,t,log,run,⟨ht,⟨⟨h.args.keep (fun k lo hi => reg k lo (by omega)),
    (reg _ (by decide) (by decide)).trans h.bc,(reg _ (by decide) (by decide)).trans h.base,
    regs,frame,heads⟩,(reg _ (by decide) (by decide)).trans h.number,
    (reg _ (by decide) (by decide)).trans h.work,(keepSeed ha same).trans h.seed⟩⟩,?_,
    (keepSeed ha (fun q hq => eq1 q (.inr hq))).trans h.seed,last,
    reg _ (by decide) (by decide),reg _ (by decide) (by decide),out,work⟩
  intro f rest after
  rw [List.append_assoc]
  exact call (dwalk_shift_bind run.path after)

end Lantern.ARM64.ShuffledPermutation
