import LanternProofs.ARM64.SeenAddKey.Loop

namespace Lantern.ARM64.SeenAddKey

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
  ∀ j : Nat, j < x.bytes → if x.write then Writable .add a (x.address + addr j) else Readable a (x.address + addr j)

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
  ∀ j : Nat, j < 8 → if w then Writable .add a (p + addr j) else Readable a (p + addr j)
theorem Safe.load {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a false (addr p)) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i [⟨false,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)

theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i [⟨true,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)




theorem keyAccess (he : Entry .add m a) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (a.key+j)) :=
  fun _ hi => .inr (cwWithin he.keyFit hj hi)

theorem headerAccess (he : Entry .add m a) (j : Nat) (hj : j+8 ≤ 112) :
    Access a false (addr (a.seen+j)) := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  exact fun _ hi => he.header hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)

variable {l : List Event} {fuel : Nat}

theorem probeSafe (he : Entry .add m a) (h : Lantern.Reference.Address)
    (ok : Safe e a l fuel) :
    Safe e a (probeLog e m a h ++ l) (fuel+3) := by
  have rd : Allowed a ⟨false,addr (cell m a h),4⟩ :=
    fun j hj => he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  have st := (ok.skip 16).add 15 [⟨false,addr (cell m a h),4⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx];exact rd)
  exact st.skip 14


theorem appendSafe (e : Env) (he : Entry .add m a) (h : Lantern.Reference.Address) :
    Safe e a (appendLog e m a h) 17 := by
  have row (j) (le : j+8 ≤ 32) : Access a true (addr (dest m a+j)) :=
    fun _ hj => he.destByte le (by rw [← BitVec.ofNat_add];exact inRange (he.destWord le) hj)
  have count : Access a true (addr (a.seen+16)) :=
    fun _ hj => he.counterByte (by rw [← BitVec.ofNat_add];exact inRange he.counterFit hj)
  have index : Allowed a ⟨true,addr (cell m a h),4⟩ :=
    fun _ hj => he.indexByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have st := ((nil.skip 35).skip 34).add 33 [⟨true,addr (cell m a h),4⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx];exact index)
  have st := (st.store 32 _ count).skip 31
  have st := (st.store 30 _ (row 24 (by decide))).load 29 _ (keyAccess he 24 (by decide))
  have st := (st.store 28 _ (row 16 (by decide))).load 27 _ (keyAccess he 16 (by decide))
  have st := (st.store 26 _ (row 8 (by decide))).load 25 _ (keyAccess he 8 (by decide))
  have st := (st.store 24 _ (row 0 (by decide))).load 23 _ (keyAccess he 0 (by decide))
  have st := ((st.skip 22).skip 21)
  have st := st.load 20 _ (headerAccess he 8 (by decide))
  exact st.load 19 _ (headerAccess he 16 (by decide))

theorem loopSafe (e : Env) (he : Entry .add m a) (h : Lantern.Reference.Address) (n : Nat) :
    Safe e a (loopLog e m a h n) (24*(n+1)) := by
  induction n generalizing h with
  | zero => exact (probeSafe he h (appendSafe e he h)).extendFuel (by decide)
  | succ n ih =>
    exact (probeSafe he h (((ih _).skip 18).skip 17)).extendFuel (by omega)

theorem safety (e : Env) (he : Entry .add m a) (lt : n < slots m a) :
    Safe e a (footprint e m a n) (stepBound m a) := by
  have h := loopSafe e he (start m a) n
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

end Lantern.ARM64.SeenAddKey
