import LanternProofs.X86_64.StorePrune.Restore
import LanternProofs.StorePrune.Execution

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}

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
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))

theorem framePermitted (ha : Admitted e m a) (w : Bool)
    (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    Permitted e a ⟨w,addr p,n⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (stacked ha lo hi _ (within_of_add (stackFit ha lo hi) (List.mem_range.mp hj)))).elim

open lantern_get_seed (fnDataBytes)
abbrev Events := List (Cpu × Instr)
structure Safe (e : Setup) (a : Args) (xs : Events) : Prop where
  access : ∀ w q, q ∈ fnDataBytes e.env w xs → allowed a w q
  low : ∀ x ∈ xs, shallow e x.1
  names : ∀ c ∈ calls e.env xs, c ∈ spec.callees

variable {xs ys : Events} {l : Log}

theorem Safe.join (h : Safe e a xs) (k : Safe e a ys) : Safe e a (xs++ys) := by
  constructor
  · intro w q hq
    simp only [fnDataBytes,fnAccessList,List.flatMap_append,List.filter_append,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [calls_append,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

theorem localSafe {ds : List DataAccess} (low : ∀ x ∈ xs, shallow e x.1)
    (acc : fnAccessList xs = ds) (ok : All e a ds) (names : ∀ c ∈ calls e.env xs, c ∈ spec.callees) :
    Safe e a xs := by
  refine ⟨?_,low,names⟩
  intro w q hq
  obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
  have ns : ¬stack e.env q := by intro sk;simp [sk] at filt
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  rw [acc] at hx
  exact ok x hx q inside ns

theorem Segment.silent {ds : List DataAccess} (h : Segment e s t l ds) : calls e.env (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat q hq).1

theorem Segment.good {ds : List DataAccess} (h : Segment e s t l ds) (ok : All e a ds) :
    Safe e a (obs s l) := by
  apply localSafe h.sp h.accesses ok
  rw [h.silent];simp

theorem writePerm (fit : Fits p n) (write : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact write _ (within_of_add fit (List.mem_range.mp hj))

theorem saveSafe (ha : Admitted e m a) :
    All e a (saveAccess e) := by
  simp only [saveAccess,rd,wr,All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (apply framePermitted ha <;> unfold slot <;> omega)

theorem restoreSafe (ha : Admitted e m a) :
    All e a (restoreAccess e) := by
  simp only [restoreAccess,rd,wr,All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (apply framePermitted ha <;> unfold slot <;> omega)

end Lantern.Proofs.X86_64.StorePrune
