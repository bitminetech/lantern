import LanternReference.E1Hash2
import LanternReference.Sha256At

namespace Lantern.Reference.SrHash

open Lantern.Contract

abbrev Args := Sha256At.Args
abbrev argsList := Sha256At.argsList

/-- The two adjacent roots follow the 24-byte header. The public count is
separate from the entire ByteList. A tree may reuse a child slot for the
digest because both children have already been staged in the pair. -/
def entry (m : Memory) (a : Args) : Prop :=
  Sha256At.entry m a ∧ a.bytes = a.header + 24 ∧ a.length = 64 ∧ Apart a.header 88 a.lengthAddr 8

/-- ETHLIB's ordered pair of 32-byte roots. -/
def digest (m : Memory) (a : Args) : ByteArray :=
  E1Hash2.hashPairDigest m ⟨a.bytes, a.bytes + 32, a.out⟩

def result (m : Memory) (a : Args) (s : Nat) (after : Memory) : Prop :=
  s = Status.OK ∧ HoldsU64 after a.header 88 ∧ HoldsU64 after (a.header + 8) 24 ∧
    HoldsU64 after (a.header + 16) 64 ∧ HoldsBytes after a.out (digest m a)

def spec : Spec Args :=
  { Sha256At.spec with name := "lantern_sr_hash", entry, result }

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

theorem pairDigest (m : Memory) (a : Args) (len : a.length = 64) :
    Sha256At.sha256Digest m a = digest m a := by
  have splitPair (bufAddr : Nat) :
      bytesAt m bufAddr 64 = bytesAt m bufAddr 32 ++ bytesAt m (bufAddr + 32) 32 := by
    unfold bytesAt
    apply congrArg ByteArray.mk
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < 64 := by simpa using hi1
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
      by_cases hlt : i < 32
      · have hszL : i < ((List.range 32).map fun j => byteAt m (bufAddr + j)).length := by simpa using hlt
        change byteAt m (bufAddr + i) =
          (((List.range 32).map fun j => byteAt m (bufAddr + j)) ++
           ((List.range 32).map fun j => byteAt m (bufAddr + 32 + j)))[i]'(by simpa using hi2)
        rw [List.getElem_append_left hszL]
        simp
      · have hge : ((List.range 32).map fun j => byteAt m (bufAddr + j)).length ≤ i := by simp; omega
        change byteAt m (bufAddr + i) =
          (((List.range 32).map fun j => byteAt m (bufAddr + j)) ++
           ((List.range 32).map fun j => byteAt m (bufAddr + 32 + j)))[i]'(by simpa using hi2)
        rw [List.getElem_append_right hge]
        simp [show bufAddr + 32 + (i - 32) = bufAddr + i by omega]
  unfold Sha256At.sha256Digest digest
  rw [E1Hash2.hashPairDigest_eq_sha256, len, splitPair]

theorem refineResult {m after : Memory} {a : Args} {s : Nat}
    (he : entry m a) (h : Sha256At.result m a s after) : result m a s after := by
  obtain ⟨_, loc, len, _⟩ := he
  have gap : a.bytes - a.header = 24 := by omega
  have size : Sha256At.byteListSize a = 88 := by unfold Sha256At.byteListSize; omega
  have good : Sha256At.validSize a := by unfold Sha256At.validSize; omega
  rw [Sha256At.result, ite_eq_left good, size, gap, pairDigest m a len, len] at h
  exact h

theorem refineEqual {isa : Lantern.Models.Isa} {steps : Memory → Args → Nat} {M : Machine Args}
    (proof : Sha256At.spec.Equal isa steps M) : spec.Equal isa steps M := by
  intro e m a he ha
  obtain ⟨existsRun, allRuns⟩ := proof e m a he.1 ha
  refine ⟨existsRun, fun f run hr => ?_⟩
  obtain ⟨g, ret⟩ := allRuns f run hr
  exact ⟨⟨refineResult he g.result, g.writes, g.reads, g.unchanged, g.rollback,
    g.noFailedEffects, g.calls, g.stack, g.steps, g.effects⟩, ret⟩

end Lantern.Reference.SrHash
