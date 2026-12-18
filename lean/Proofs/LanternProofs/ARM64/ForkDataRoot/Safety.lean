import LanternProofs.ARM64.ForkDataRoot.Tail

namespace Lantern.ARM64.ForkDataRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p n, Inside a p n ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p n, Inside a p n ∧ x = ⟨false,addr p,n⟩)) :
    Safe e a (⟨atPC e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (observe e (i,[]) :: l) (fuel+1) :=
  h.add i [] (by simp)

private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Mutable a p 8) :
    Safe e a (observe e (i,wr p) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p n : Nat} (ok : Inside a p n) :
    Safe e a (observe e (i,rd p n) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,n,ok,List.mem_singleton.mp hx⟩)


theorem shortSafe (e : Env) (a : Args) : Safe e a ((shortTicks a).map (observe e)) 5 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have g : Inside a a.work 8 := Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  exact ((((nil.skip 23).skip 22).skip 2).skip 1).read 0 g

theorem goodSafe (e : Env) (a : Args) : Safe e a ((fullTicks a).map (observe e)) 22 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have g : Inside a a.work 8 := Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have v : Inside a a.version 4 := Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩
  have gen (j : Nat) (h : j+8 ≤ 32) : Inside a (a.genesis+j) 8 := Or.inr (Or.inl (by omega))
  have out (d : Nat) (h : 32 ≤ d ∧ d ≤ 96) : Mutable a (a.work+d) 8 := by unfold Mutable;omega
  have l := (((nil.skip 21).skip 20).skip 19).skip 18
  have n := (l.out 17 (out 96 (by decide))).skip 16
  have o := (n.out 15 (out 88 (by decide))).read 14 (gen 24 (by decide))
  have p := (o.out 13 (out 80 (by decide))).read 12 (gen 16 (by decide))
  have q := (p.out 11 (out 72 (by decide))).read 10 (gen 8 (by decide))
  have r := (q.out 9 (out 64 (by decide))).read 8 (gen 0 (by decide))
  have t := (r.out 7 (out 56 (by decide))).out 6 (out 48 (by decide))
  have u := (t.out 5 (out 40 (by decide))).out 4 (out 32 (by decide))
  exact (((u.read 3 v).skip 2).skip 1).read 0 g

theorem Safe.access {l : List Event} (he : Entry m a) (hs : Safe e a l n)
    (w : Bool) (q : Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then required ≤ a.capacity → Writable a q else Readable a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact fun space => hd.wr space _ (byteIn (hd.fits he space) (List.mem_range.mp hj))
  · exact hd.rd he _ (byteIn (hd.fits he) (List.mem_range.mp hj))

theorem Safe.stackUse {l : List Event} (hs : Safe e a l n) (tail : List Event) :
    Lantern.Proofs.ARM64.Contract.stackUse e (l ++ tail) = Lantern.Proofs.ARM64.Contract.stackUse e tail := by
  have h := hs.sp
  have hz : ((l.map fun ev => (e.state.sp - ev.low).toNat).foldl max 0) = 0 := by
    clear hs
    induction l with
    | nil => rfl
    | cons x tl ih =>
      rw [List.map_cons,List.foldl_cons,h x (by simp),BitVec.sub_self]
      exact ih (fun ev hv => h ev (by simp [hv]))
  rw [Lantern.Proofs.ARM64.Contract.stackUse,List.map_append,List.foldl_append,hz]
  rfl

theorem bytesAppend (e : Env) (w : Bool) (a b : List Event) :
    dataBytes e w (a++b) = dataBytes e w a ++ dataBytes e w b := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

theorem Transfer.stackEq (h : Transfer e m a t) (q : Reference.Address) :
    stack (tailEnv e t) q ↔ stack e q := by simp only [stack,tailEnv,h.sp]

theorem Transfer.bytesEq (h : Transfer e m a t) (w : Bool) (l : List Event) :
    dataBytes e w l = dataBytes (tailEnv e t) w l := by
  unfold dataBytes
  refine congrArg (fun pred => List.filter pred _) (funext fun q => ?_)
  by_cases sk : stack e q
  · simp [sk,(h.stackEq q).mpr sk]
  · simp only [sk,mt (h.stackEq q).mp sk,decide_false]
    rfl

end Lantern.ARM64.ForkDataRoot
