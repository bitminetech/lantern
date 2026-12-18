import LanternProofs.ARM64.MerkleRoot.Call

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx cur : Nat} {v : Reference.MerkleRoot.Root} {u : State} {l : List Event}
abbrev Walk (e : Env) (s t : State) := DWalk e.prog e.mkEvent 0 s t
abbrev Guarantee (e : Env) (s t : State) (l : List Event) :=
  SrHash.spec.Guarantees .arm64 Lantern.ARM64.lantern_sr_hash.stepBound
    (stack (sub e s)) s.mem.read8 (pair (buf e)) (project (sub e s) t l)

structure Resume (e : Env) (m : Reference.Memory) (a : Args) (t : State)
    (p idx n : Nat) (v : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e 47 t
  saved : Saved e t.mem.read8
  original : Original e m t.mem.read8
  branch : get t 19 = addr p
  depth : get t 20 = addr n
  index : get t 21 = addr idx
  root : get t 22 = addr (a.z p)
  out : get t 23 = addr a.out
  length : rootAt t.mem.read8 (low e+224) = countBytes a.position
  digest : rootAt t.mem.read8 (low e+192) = combine m a p idx n v

structure HashRun (e : Env) (s t : State) (l : List Event) : Prop where
  call : Call e s
  entry : SrHash.entry s.mem.read8 (pair (buf e))
  path : Walk e s t l
  result : Guarantee e s t l

theorem hashStep (ha : admitted e m a) (prep : Prepared e m a u p idx n v) :
    ∃ s t l, HashRun e s t l ∧ Resume e m a t p idx n v ∧
      Segment e u t (setupEvents e ++ l) := by
  obtain ⟨s,h,cpu,mem,keep⟩ := callStep ha prep.ready
  have pairOK := prep.pair
  rw [← mem] at pairOK
  have entry := pairEntry (localFit ha (i := 96) (by decide)) (by
    have := lowAligned ha;omega) pairOK
  obtain ⟨⟨t,run,l,w,rfl⟩,all⟩ := Lantern.ARM64.lantern_sr_hash.equal (sub e s)
    s.mem.read8 (pair (buf e)) entry (h.admissible ha)
  obtain ⟨g,ret⟩ := all t _ ⟨l,w,rfl⟩
  change Walk e s t l at w
  change Guarantee e s t l at g
  have same (q : Reference.Address) (ns : ¬stack e q) : t.mem.read8 q = m q := by
    refine (g.unchanged q (fun hw => ns (localStack ha (callWrite (b := s.mem.read8) hw).1))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans ?_
    rw [mem]
    exact prep.original q ns
  have save : Saved e t.mem.read8 := by
    apply prep.saved.keep ha
    intro q hq
    rw [← mem]
    exact g.unchanged q (fun hw => (callWrite (b := s.mem.read8) hw).2 hq) (fun no => no.elim)
      (fun hs => (childStack ha h.sp hs).2 (by unfold Within at *;omega))
  have size : rootAt t.mem.read8 (low e+224) = countBytes a.position := by
    refine (preserveRoot (localFit ha (by decide : 224+32 ≤ 256)) ?_).trans prep.length
    intro q hq
    rw [← mem]
    exact g.unchanged q (fun hw => by
      have := pairWrite (b := s.mem.read8) (d := buf e) hw
      unfold Within buf at *
      omega) (fun no => no.elim)
      (fun hs => (childStack ha h.sp hs).2 (by unfold Within at *;omega))
  have runPerm : DWalk e.prog e.mkEvent 0 s t l := w
  rw [ha.1.prog] at runPerm
  obtain ⟨perm,lazy⟩ := Lantern.Proofs.ARM64.lantern_merkle_add.dwalk_noSyscalls_perm_lazy runPerm
  have stable : Stable e t.mem := by
    refine ⟨?_,fun q => (perm q).trans (h.stable.perm q),fun q hq => lazy q (h.stable.lazy q hq)⟩
    intro q im
    exact (same q (fun hs => (ha.2.stackApart q hs).1 im)).trans (ha.2.memory q).symm
  obtain ⟨⟨pc,sp,held,x18⟩,fp⟩ := ret
  have kept (j) (lo : 19 ≤ j) (hi : j ≤ 28) : get t j = get u j :=
    (held _ lo (by omega)).trans (keep j (by omega) hi)
  refine ⟨s,t,l,⟨h,entry,w,g⟩,⟨⟨pc.trans h.link,w.alive,sp.trans h.sp,fp.trans h.fp,?_,stable⟩,
    save,same,(kept _ (by decide) (by decide)).trans prep.branch,
    (kept _ (by decide) (by decide)).trans prep.depth,(kept _ (by decide) (by decide)).trans prep.index,
    (kept _ (by decide) (by decide)).trans prep.root,(kept _ (by decide) (by decide)).trans prep.out,size,
    Reference.MerkleRoot.pairResult pairOK (f := t.mem.read8) (u := (get t 0).toNat) g.result⟩,?_⟩
  · intro j lo hi
    refine Eq.trans ?_ (prep.ready.saved j lo hi)
    rcases lo with rfl|lo
    · exact x18.trans (keep _ (by decide) (by decide))
    · exact kept _ (by omega) hi
  · intro f log after
    rw [List.append_assoc]
    exact cpu (dwalk_shift_bind w after)

theorem HashRun.same {e' : Env} {m' : Reference.Memory} {s' t' : State} {l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (h : HashRun e s t l) (h' : HashRun e' s' t' l')
    (pub : SamePublic e e') : l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 256) pub.2.2.2.2.2.1
  have eq : pair (buf e) = pair (buf e') := by rw [buf,buf,lo]
  have entry : SrHash.entry s'.mem.read8 (pair (buf e)) := eq.symm ▸ h'.entry
  have adm := h'.call.admissible ha'
  rw [← eq] at adm
  exact Lantern.Proofs.ARM64.lantern_sha256_at.eventsAtSameAddresses (sub e s) (sub e' s') s.mem.read8 s'.mem.read8 (pair (buf e))
    h.entry.1 entry.1 (h.call.admissible ha).2 adm.2 pub.1 pub.2.1
    (h.call.sp.trans ((congrArg addr lo).trans h'.call.sp.symm)) h.path h'.path

end Lantern.ARM64.MerkleRoot
