import LanternReference.ExecutionEnabled
import LanternProofs.MergeTransitionBlock

namespace Lantern.Reference.ExecutionEnabled
open Lantern.Models Lantern.Contract
export Ancestor (Write)
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

variable {m : Memory} {a : Args}

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem postHit (he : Entry m a) {f : Memory} {v : Nat} (h : ref m a = v)
    (w : Write m a.out v f) : Post m a 0 f := by
  refine ⟨⟨rfl,?_,fun _ _ p => agrees he p⟩,w.frame⟩
  rw [h]
  exact w.holds


export MergeTransitionBlock (limb seed suffix scan hbase headerFold payloadFold headerEq payloadEq
  Inside hspan pspan hptr pptr predecessor nz)

theorem equation (he : Entry m a) : ref m a =
    if headerFold m a = 0 then (if payloadFold m a = 0 then 0 else 1) else 1 := by
  classical
  simp only [refEq he, headerEq, payloadEq]


theorem same {m' : Memory} (he : Entry m a)
    (h : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p) :
    hbase m a = hbase m' a ∧ payloadBase m a = payloadBase m' a ∧
    (headerFold m a = 0 ↔ headerFold m' a = 0) ∧
    (payloadFold m a = 0 ↔ payloadFold m' a = 0) := by
  exact MergeTransitionBlock.same he h

end Lantern.Reference.ExecutionEnabled
