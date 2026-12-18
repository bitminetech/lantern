import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Call

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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



theorem endRunning {d : Nat} {l : List Event} (w : DWalk e.prog e.mkEvent d s t l) : t.status = .Running := by
  induction w with
  | last _ _ _ alive => exact alive
  | step _ _ _ _ ih => exact ih

variable {j : Nat} {es : List Event}
structure ChildTrace (e : Env) (a : Args) (m : Reference.Memory) (j : Nat) (t : State) (l : List Event) : Prop where
  call : Call e a 45 t
  entry : ShuffledIndex.Entry t.mem.read8 (child e a)
  adm : ShuffledIndex.admitted (sub e t) t.mem.read8 (child e a)
  hist : ShuffledIndex.trace (sub e t) (child e a) (start m a+j) (len m a) (seedAt m a.seed) l

theorem Loop.runChild (l : Layout m a) (hi : j < width m a) (ha : admitted e m a)
    (p : Loop e m a s i j) (h : Call e a 45 t)
    (keep : ∀ j, 19 ≤ j → j ≤ 28 → get t j = get s j)
    (fr : Frame e a m t.mem.read8)
    (index : u64At t.mem.read8 ((buf e)+8) = start m a+j)
    (unchanged : ∀ q : Reference.Address, Within (low e) 96 q ∨ Within (buf e) 8 q ∨ ¬stack e q →
      t.mem.read8 q = s.mem.read8 q)
    (saved : ∀ j, j = 18 ∨ 25 ≤ j → j ≤ 28 → get t j = get e.state j)
    (toChild : ToChild e s t es) :
    ∃ f log, Loop e m a f 46 j ∧ get f 0 = 0#64 ∧ u64At f.mem.read8 (low e+112) = selected m a j ∧
      Segment e s f (es++log) ∧ ChildTrace e a m j t log := by
  have same (q) (r : Source a q) : t.mem.read8 q = m q :=
    (fr q (r.sep l.entry) (fun st => (ha.2.stackApart q st).2.1 r.read)).trans rfl
  have fit : Fits (buf e) 24 := localFit ha (i := 96) (by decide)
  have ent : ShuffledIndex.Entry t.mem.read8 (child e a) :=
    childEntry l.entry fit (by have := lowAligned ha;unfold buf;omega)
      (fun q z r => (ha.2.stackApart q (localByte ha (i := 96) (n := 24) (by decide) z)).2.1 r.read) same
  have data : CallData m a j (buf e) t.mem.read8 := by
    refine ⟨?_,index,seedKeep l.entry same⟩
    exact (wordEq (by unfold Fits at *;omega) (fun q hq => unchanged q (.inr (.inl hq)))).trans p.count
  have adm := h.admissible l.entry ha

  obtain ⟨f,log,path,⟨⟨⟨pc,sp,held,x18⟩,fp⟩,res,frame⟩,hist⟩ := ShuffledIndex.execute ent adm
  have w : ShuffledIndex.Walk e t f log := path
  obtain ⟨ok,out⟩ := childValue l hi data res
  have sameMem (q : Reference.Address) (hq : ¬stack e q ∨ Within (low e) 112 q) :
      f.mem.read8 q = t.mem.read8 q := by
    apply frame q
    · intro hw
      obtain ⟨inside,notSaved⟩ := callWrite hw
      exact hq.elim (fun ns => ns (localStack ha inside)) notSaved
    · intro hs
      obtain ⟨hs,hno⟩ := childStack ha h.sp hs
      exact hq.elim (fun ns => ns hs) (fun hh => hno (by unfold Within at *;omega))
  have alive := endRunning w
  have runPerm : DWalk e.prog e.mkEvent 0 t f log := w
  rw [ha.1.prog] at runPerm
  obtain ⟨perm,lazy⟩ := Lantern.Proofs.ARM64.lantern_merkle_add.dwalk_noSyscalls_perm_lazy runPerm
  have stable : Stable e f.mem := by
    refine ⟨?_,fun q => (perm q).trans (h.stable.perm q),fun q hq => lazy q (h.stable.lazy q hq)⟩
    intro q im
    exact (sameMem q (.inl (fun hs => (ha.2.stackApart q hs).1 im))).trans (h.stable.unchanged q im)
  have fp' : platform f = platform t := fp

  have ready : Ready e 46 f := by
    refine ⟨pc.trans h.link,alive,sp.trans h.sp,fp'.trans h.fp,?_,stable⟩
    intro j lo hi
    rcases lo with rfl | lo
    · exact x18.trans (saved _ (.inl rfl) (by decide))
    · exact (held j (by omega) (by omega)).trans (saved _ (.inr lo) hi)
  have held' (k : Nat) (lo : 19 ≤ k) (hi : k ≤ 28) : get f k = get s k :=
    (held k lo (by omega)).trans (keep k lo hi)
  have trace : ChildTrace e a m j t log := by
    refine ⟨h,ent,adm,?_⟩
    rw [← data.index,← data.count,← data.seed]
    exact hist
  refine ⟨f,log,?_,BitVec.eq_of_toNat_eq ok,out,?_,trace⟩
  · refine ⟨ready,p.savedData.keep ha ?_,fun q nw ns => (sameMem q (.inl ns)).trans (fr q nw ns),
      ?_,p.list.keep l hi.le ?_,(held' 19 (by decide) (by decide)).trans p.input,
      (held' 20 (by decide) (by decide)).trans p.seed,
      (held' 23 (by decide) (by decide)).trans p.work,
      (held' 21 (by decide) (by decide)).trans p.cursor,
      (held' 22 (by decide) (by decide)).trans p.last,
      (held' 24 (by decide) (by decide)).trans p.dest⟩
    · intro q r
      exact (sameMem q (.inr (by unfold Within at *;omega))).trans (unchanged q (.inl r))
    · exact (wordEq (localFit ha (by decide : 96+8 ≤ 128))
        (fun q r => sameMem q (.inr (by unfold Within at *;omega)))).trans data.count
    · intro q w
      have ns : ¬stack e q := fun st => (ha.2.stackApart q st).2.2 w
      exact (sameMem q (.inl ns)).trans (unchanged q (.inr (.inr ns)))
  · intro b tail r
    rw [List.append_assoc]
    exact toChild (ShuffledIndex.dwalk_shift_bind w r)

end Lantern.ARM64.ComputeCommittee
