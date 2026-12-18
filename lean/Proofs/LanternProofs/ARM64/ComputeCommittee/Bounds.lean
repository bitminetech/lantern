import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Local

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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



variable {j : Nat}

def perItem (a : Args) := 80 + 18100*rounds a.preset
theorem History.bounds {log : List Event} (l : Layout m a) (ha : admitted e m a)
    (h : History e m a j log) (hi : j ≤ width m a) :
    Safe e a log ∧ log.length ≤ perItem a*j := by
  induction h with
  | start =>
    refine ⟨⟨?_,?_,?_⟩,Nat.zero_le _⟩
    · simp [dataBytes]
    · simp
    · simp [calls]
  | @step t log tail j prior tr ih =>
    obtain ⟨s,b⟩ := ih (by omega)
    refine ⟨s.join (((beforeSafe ha).join (tr.safe ha)).join (afterSafe ha l hi)),?_⟩
    have sub : log.length ≤ 40 + 18100*rounds a.preset :=
      ShuffledIndex.traceLength (m := t.mem.read8) tr.hist
    have pre : (beforeChild e).length = 9 := rfl
    have post (x : Nat) : (afterChild e a j x).length = 8 := rfl
    rw [List.length_append,pass,List.length_append,List.length_append,pre,post,Nat.mul_succ]
    unfold perItem at *
    omega


end Lantern.ARM64.ComputeCommittee
