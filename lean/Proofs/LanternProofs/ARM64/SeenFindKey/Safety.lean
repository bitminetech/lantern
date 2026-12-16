import LanternProofs.ARM64.SeenFindKey.Loop

namespace Lantern.ARM64.SeenFindKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable .find a (x.address + addr j) else Readable a (x.address + addr j)

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
    Safe e a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)

theorem Safe.extendFuel {e : Env} {a : Args} {l : List Event} {fuel b : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ b) : Safe e a l b :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



def Access (a : Args) (w : Bool) (p : Lantern.Reference.Address) :=
  ∀ j : Nat, j < 8 → if w then Writable .find a (p + addr j) else Readable a (p + addr j)
theorem Safe.load {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a false (addr p)) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i [⟨false,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)

theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i [⟨true,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)




theorem keyAccess (he : Entry .find m a) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (a.key+j)) :=
  fun _ hi => .inr (cwWithin he.keyFit hj hi)

theorem headerAccess (he : Entry .find m a) (j : Nat) (hj : j+8 ≤ 112) :
    Access a false (addr (a.seen+j)) := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  exact fun _ hi => he.header hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)

attribute [local irreducible] u64At readLE in
theorem rowAccess (he : Entry .find m a) (hn : pos m a h ≠ 0) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (item m a h+j)) := by
  have hf := he.geom.extentFits
  have := he.itemBounds hn
  unfold Fits at hf
  exact fun _ hi => he.itemByte hn hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (item m a h+j) 8) hi)

variable {l : List Event} {fuel : Nat}

theorem probeSafe (he : Entry .find m a) (h : Lantern.Reference.Address)
    (ok : Safe e a l fuel) :
    Safe e a (probeLog e m a h ++ l) (fuel+3) := by
  have rd : Allowed a ⟨false,addr (cell m a h),4⟩ :=
    fun j hj => he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  have st := (ok.skip 19).add 18 [⟨false,addr (cell m a h),4⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx];exact rd)
  exact st.skip 17

theorem compareSafe (he : Entry .find m a) (hn : pos m a h ≠ 0) (ok : Safe e a l fuel) :
    Safe e a (compareLog e m a h ++ l) (fuel+17) := by
  unfold compareLog
  repeat' split
  · have h := ok
    have h := ((h.skip 36).skip 35).load 34 _ (rowAccess he hn 24 (by decide))
    have h := h.load 33 _ (keyAccess he 24 (by decide))
    have h := ((h.skip 32).skip 31).load 30 _ (rowAccess he hn 16 (by decide))
    have h := h.load 29 _ (keyAccess he 16 (by decide))
    have h := ((h.skip 28).skip 27).load 26 _ (rowAccess he hn 8 (by decide))
    have h := h.load 25 _ (keyAccess he 8 (by decide))
    have h := ((h.skip 24).skip 23).load 22 _ (rowAccess he hn 0 (by decide))
    have h := h.load 21 _ (keyAccess he 0 (by decide))
    exact (h.skip 20).extendFuel (by omega)
  · have h := ok
    have h := ((h.skip 32).skip 31).load 30 _ (rowAccess he hn 16 (by decide))
    have h := h.load 29 _ (keyAccess he 16 (by decide))
    have h := ((h.skip 28).skip 27).load 26 _ (rowAccess he hn 8 (by decide))
    have h := h.load 25 _ (keyAccess he 8 (by decide))
    have h := ((h.skip 24).skip 23).load 22 _ (rowAccess he hn 0 (by decide))
    have h := h.load 21 _ (keyAccess he 0 (by decide))
    exact (h.skip 20).extendFuel (by omega)
  · have h := ok
    have h := ((h.skip 28).skip 27).load 26 _ (rowAccess he hn 8 (by decide))
    have h := h.load 25 _ (keyAccess he 8 (by decide))
    have h := ((h.skip 24).skip 23).load 22 _ (rowAccess he hn 0 (by decide))
    have h := h.load 21 _ (keyAccess he 0 (by decide))
    exact (h.skip 20).extendFuel (by omega)
  · have h := ok
    have h := ((h.skip 24).skip 23).load 22 _ (rowAccess he hn 0 (by decide))
    have h := h.load 21 _ (keyAccess he 0 (by decide))
    exact (h.skip 20).extendFuel (by omega)

theorem loopSafe (e : Env) (he : Entry .find m a) {last : Lantern.Reference.Address} {ans : Nat}
    (p : Seek .find m a h n last ans) :
    Safe e a (loopLog e m a h n) (24*(n+1)) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have out : Access a true (addr a.out) :=
    fun _ hj => cwWithin (he.output rfl).1 (by decide : 0+8 ≤ 8) hj
  have store := ((nil.skip 44).skip 43).store 42 _ out
  induction p with
  | @empty h z =>
    rw [loopLog,ite_eq_left z]
    exact (probeSafe he h ((store.skip 40).skip 39)).extendFuel (by decide)
  | @found h _ hn _ =>
    rw [loopLog,ite_eq_right hn]
    exact (probeSafe he h (compareSafe he hn (store.skip 41))).extendFuel (by decide)
  | @more h n t ans hn _ _ ih =>
    rw [loopLog]
    exact (probeSafe he h (compareSafe he hn ((ih.skip 38).skip 37))).extendFuel (by omega)

theorem safety (e : Env) (he : Entry .find m a) {last : Lantern.Reference.Address} {ans : Nat}
    (p : Seek .find m a (start m a) n last ans) (lt : n < slots m a) :
    Safe e a (footprint e m a n) (stepBound m a) := by
  have h := loopSafe e he p
  have h := h.skip 16
  have h := h.skip 15
  have h := h.load 14 _ (headerAccess he 8 (by decide))
  have h := h.skip 13
  have h := h.load 12 _ (headerAccess he 80 (by decide))
  have h := h.skip 11
  have h := h.load 10 _ (headerAccess he 88 (by decide))
  have h := h.skip 9
  have h := h.skip 8
  have h := h.load 7 _ (keyAccess he 8 (by decide))
  have h := h.skip 6
  have h := h.load 5 _ (keyAccess he 16 (by decide))
  have h := h.skip 4
  have h := h.load 3 _ (keyAccess he 24 (by decide))
  have h := h.load 2 _ (keyAccess he 0 (by decide))
  have h := h.skip 1
  have h := h.skip 0
  exact h.extendFuel (by unfold stepBound;omega)

end Lantern.ARM64.SeenFindKey
