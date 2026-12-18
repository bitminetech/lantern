import LanternProofs.ARM64.ShuffledPermutation.Trace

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

private theorem depth {l : List Event} (x : Event) (hx : x ∈ l) (e : Env) :
    (e.state.sp-x.low).toNat ≤ stackUse e l := by
  unfold stackUse
  generalize 0 = init
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons,List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · have hge : ∀ (xs : List Nat) (a0 : Nat), a0 ≤ xs.foldl max a0 := by
        intro xs
        induction xs with
        | nil => exact fun _ => le_rfl
        | cons _ _ ihy => intro a0; exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hge _ _)
    · exact ih h _


abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.state.sp-x.low).toNat ≤ 736
  names : ∀ c ∈ calls e l, c ∈ spec.callees

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [ForkDataRoot.bytesAppend,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

theorem HashRun.safe (ha : admitted e m a) (dest : Destination e a p) (h : HashRun e i n p s t l) : Safe e a l := by
  constructor
  · intro w q hq
    have filt := (List.mem_filter.mp hq).2
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    have ni : ¬image e q := by intro im;simp [im] at filt
    have nsub : ¬stack (sub e s) q := fun z => ns (childStack ha h.call.sp z).1
    have nimg : ¬image (sub e s) q := ni
    have z' : q ∈ dataBytes (sub e s) w l :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1,by simp [nsub,nimg]⟩
    have nw (hw : Sha256Short.spec.writable s.mem.read8 (hashArgs (buf e) p) q) : Writable a q :=
      (dest.kind q hw).elim (fun z => (ns (localStack ha z.1)).elim) (fun z => .inl z.1)
    cases w
    · rcases h.result.reads q z' with hr | hw | no
      · exact (ns (localStack ha (callRead h.len h.small hr))).elim
      · exact Or.inr (nw hw)
      · exact no.elim
    · exact nw ((h.result.writes q z').resolve_right id)
  · intro x hx
    have top : e.state.sp = addr (low e)+176#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    have b := (depth x hx (sub e s)).trans h.result.stack
    change (s.sp-x.low).toNat ≤ 560 at b
    rw [h.call.sp] at b
    rw [top];bv_omega
  · intro c hc;exact List.mem_cons.mpr (.inr (h.result.calls c hc))

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.low = e.state.sp ∨ x.low = addr (low e))
    (rw : ∀ x ∈ l.flatMap Event.accesses, Permitted e a x)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    have top : e.state.sp = addr (low e)+176#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    rcases whereSP x hx with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega

theorem onStack (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 176) :
    Permitted e a ⟨w,addr (low e+i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) (List.mem_range.mp hj)))).elim

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → Readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))


theorem seedPerm (he : Entry m a) (i : Nat) (hi : i+8 ≤ 32) :
    Permitted e a ⟨false,addr (a.seed+i),8⟩ := by
  have fit := he.seedFit
  apply readPerm (by unfold Fits at *;omega)
  intro q hq
  exact .inr (.inl (by unfold Within at *;omega))


theorem dataPerm (w : Bool) (fit : Fits p n) (out : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨w,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hw := out _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))
  cases w
  · exact Or.inr hw
  · exact hw

theorem slotPerm (l : Layout m a n) (hk : k < n) (w : Bool) :
    Permitted e a ⟨w,addr (slot a k),8⟩ :=
  dataPerm w (l.slotFit hk) (fun _ h => .inr (l.slotRange hk h))

theorem digestPerm (l : Layout m a n) (hp : p < n) :
    Permitted e a ⟨false,addr (a.work+8+p/8),1⟩ := by
  have := l.enough.1
  unfold buckets at this
  exact dataPerm false (byteRange l hp).1 (fun _ h => .inl (by unfold Within at *;omega))

theorem safeNil : Safe e a [] := ⟨by simp [dataBytes],by simp,by simp [calls]⟩

theorem safeMap (f : Nat → List Event) (h : ∀ i < k, Safe e a (f i)) :
    Safe e a ((List.range k).flatMap f) := by
  induction k with
  | zero => exact safeNil
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact (ih (fun i hi => h i (by omega))).join (h _ (by omega))

end Lantern.ARM64.ShuffledPermutation
