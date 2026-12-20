import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.ScanSafe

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

theorem itemDepth (child : Env) (xs : List (Event)) (x : Event) (hx : x ∈ xs) :
    (child.state.sp - x.low).toNat ≤ stackUse child xs := by

  let cost (y : Event) := (child.state.sp - y.low).toNat
  have mem := List.mem_map_of_mem (f := cost) hx
  change cost x ≤ (xs.map cost).foldl max 0
  generalize xs.map cost = ns at mem ⊢
  suffices ∀ acc : Nat, cost x ≤ acc ∨ cost x ∈ ns → cost x ≤ ns.foldl max acc from this 0 (.inr mem)
  clear mem
  induction ns with
  | nil => simp
  | cons y ys ih =>
    intro acc h
    apply ih
    rcases h with le | mem
    · exact .inl (Nat.le_trans le (le_max_left _ _))
    rcases List.mem_cons.mp mem with eq | mem
    · exact .inl (eq.symm ▸ le_max_right _ _)
    exact .inr mem

theorem frameGap (ha : Admitted e m a) (child : Env) (sp : child.state.sp = addr (frame e)) :
    e.state.sp = 336#64 + (child.state.sp) := by
  rw [sp,returnTop ha]
  rw [addr,BitVec.ofNat_add,BitVec.add_comm]

theorem liftSafety (ha : Admitted e m a) (child : Env) (xs : List (Event))
    (sp : child.state.sp = addr (frame e))
    (bd : child.stackBytes ≤ 640)
    (included : ∀ p, image child p → image e.env p)
    {read write : Lantern.Reference.Address → Prop}
    (access : Access a (area e) read write)
    (reads : ∀ p ∈ dataBytes child false xs, read p ∨ write p ∨ False)
    (writes : ∀ p ∈ dataBytes child true xs, write p ∨ False)
    (low : stackUse child xs ≤ 640)
    (names : ∀ c ∈ calls e.env xs, c ∈ spec.callees) : Safe e a xs := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filter⟩ := List.mem_filter.mp hq
    have ns : ¬stack e.env q := by intro sk;simp [sk] at filter
    have nc : ¬image e.env q := by intro im;simp [im] at filter
    have nsc : ¬stack child q := fun sc => ns ((childStack ha child sp bd).inside _ sc)
    have ncc : ¬image child q := fun im => nc (included _ im)
    have atChild : q ∈ dataBytes child w xs := List.mem_filter.mpr ⟨raw,by simp [nsc,ncc]⟩
    have notTemp : ¬Within (area e) 240 q := fun h => ns ((space ha).temp _ h)
    have notWrite : ¬write q := fun h => notTemp (access.write _ h)
    cases w
    · rcases reads q atChild with rd|wr|no
      · exact Or.inl ((access.read _ rd).resolve_right notTemp)
      · exact (notWrite wr).elim
      · exact no.elim
    · exact ((writes q atChild).resolve_left notWrite).elim
  · intro x hx
    have le := Nat.le_trans (itemDepth child xs x hx) low
    unfold depth
    rw [frameGap ha child sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left le 336)

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
