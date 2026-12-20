import LanternProofs.ARM64.StorePrune.Restore
import LanternProofs.StorePrune.Execution

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}

set_option linter.unusedSimpArgs false
abbrev allowed (a : Args) (w : Bool) (q : Lantern.Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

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

theorem framePermitted (ha : Admitted e m a) (w : Bool)
    (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    Permitted e a ⟨w,addr p,n⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (stacked ha lo hi _ (Lantern.ARM64.ForkDataRoot.byteIn (stackFit ha lo hi) (List.mem_range.mp hj)))).elim

def depth (e : Setup) (x : Event) := (e.state.sp - x.low).toNat ≤ 96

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
    (e.state.sp - addr (frame e)).toNat ≤ 96 := by
  rw [returnTop ha,addr,BitVec.ofNat_add,BitVec.add_comm,BitVec.add_sub_cancel]
  decide

theorem depthTop (e : Setup) : (e.state.sp - addr (top e)).toNat ≤ 96 := by
  unfold addr top;rw [BitVec.ofNat_toNat];bv_omega

theorem writePerm (fit : Fits p n) (write : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact write _ (Lantern.ARM64.ForkDataRoot.byteIn fit (List.mem_range.mp hj))

theorem saveSafe (ha : Admitted e m a) :
    Safe e a (saveLog e) := by
  apply localSafe
  all_goals simp only [saveLog,firstLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | (unfold depth;with_reducible exact depthTop e)
    | (apply framePermitted ha <;> unfold slot <;> omega)

theorem restoreSafe (ha : Admitted e m a) (path : Exit) :
    Safe e a (restoreLog e path) := by
  apply localSafe
  all_goals simp only [restoreLog,firstLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | (apply framePermitted ha <;> unfold slot <;> omega)

end Lantern.Proofs.ARM64.StorePrune
