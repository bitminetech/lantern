import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Execution

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

abbrev allowed (a : Args) (w : Bool) (q : Lantern.Reference.Address) :=
  if w then Within a.out 8 q else Readable a q ∨ Within a.out 8 q

def Permitted (e : Setup) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e.env q → allowed a x.write q

def All (e : Setup) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Permitted e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Permitted e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (Lantern.ARM64.ForkDataRoot.byteIn fit (List.mem_range.mp hj)))

theorem outPerm (he : Entry m a) : Permitted e a ⟨true,addr a.out,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Lantern.ARM64.ForkDataRoot.byteIn he.outputFit (List.mem_range.mp hj)

theorem framePermitted (ha : Admitted e m a) (w : Bool)
    (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    Permitted e a ⟨w,addr p,n⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (stacked ha lo hi _ (Lantern.ARM64.ForkDataRoot.byteIn (stackFit ha lo hi) (List.mem_range.mp hj)))).elim

theorem inputPerm {v : Nat} (h : Input a m p v) :
    Permitted e a ⟨false,addr p,8⟩ := readPerm h.fit h.readable

theorem lapPerm (he : Entry m a) (lt : i < total m a) (k : Nat) (hk : k+8 ≤ 128) :
    Permitted e a ⟨false,addr (cursor m a i+k),8⟩ := by
  obtain ⟨lo,hi,fit,_⟩ := cursorRoom he lt
  apply readPerm (by unfold Fits at *;omega)
  intro q hw
  exact Or.inl (by unfold Within at *;omega)

def depth (e : Setup) (x : Event) := (e.state.sp - x.low).toNat ≤ 976

structure Safe (e : Setup) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e.env w l → allowed a w q
  low : ∀ x ∈ l, depth e x
  names : ∀ c ∈ calls e.env l, c ∈ spec.callees

variable {l k : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (g : Safe e a k) : Safe e a (l++k) := by
  constructor
  · intro w q hq
    simp only [dataBytes,List.flatMap_append,List.filter_append,List.mem_append] at hq
    exact hq.elim (h.access w q) (g.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (g.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (g.names c)

theorem localSafe (dep : ∀ x ∈ l, depth e x)
    (rw : All e a (l.flatMap Event.accesses))
    (names : ∀ c ∈ calls e.env l, c ∈ spec.callees) : Safe e a l := by
  refine ⟨?_,dep,names⟩
  intro w q hq
  obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
  have ns : ¬stack e.env q := by intro sk;simp [sk] at filt
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact rw x hx q inside ns

theorem depthFrame (ha : Admitted e m a) :
    (e.state.sp - addr (frame e)).toNat ≤ 976 := by
  rw [returnTop ha,addr,BitVec.ofNat_add,BitVec.add_comm,BitVec.add_sub_cancel]
  decide

theorem depthTop (e : Setup) : (e.state.sp - addr (top e)).toNat ≤ 976 := by
  unfold addr top;rw [BitVec.ofNat_toNat];bv_omega

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
