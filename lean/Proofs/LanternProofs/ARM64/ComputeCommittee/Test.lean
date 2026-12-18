import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Stage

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



variable {j k : Nat}
theorem Loop.carry (h : Loop e m a s i j) (ht : Ready e k t) (mem : t.mem = s.mem)
    (reg : ∀ d, get t d = get s d) : Loop e m a t k j := by
  refine ⟨ht,by rw [mem];exact h.savedData,by rw [mem];exact h.frame,by rw [mem];exact h.count,
    by rw [mem];exact h.list,(reg _).trans h.input,(reg _).trans h.seed,(reg _).trans h.work,
    (reg _).trans h.cursor,(reg _).trans h.last,(reg _).trans h.dest⟩

theorem checkLoop (l : Layout m a) (ha : admitted e m a) (hi : j ≤ width m a) (h : Loop e m a s 37 j) :
    ∃ t, Loop e m a t (if j = width m a then 54 else 39) j ∧ Segment e s t [ev e 37,ev e 38] := by
  have g : Good m a := ⟨l.valid.1,l.valid.2.1⟩
  obtain ⟨t,ht,w,mm,r⟩ := compareBranch ha h.toReady (by decide)
    (cmp 21 22) rfl rfl rfl (x := start m a+j) (y := stop m a) (curLt g hi) (bound g).2
    (by rw [← h.cursor,← h.last];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CS 64 54 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if j = width m a then 54 else 39)
    (.inl ⟨rfl,fun yes => ite_eq_left ((curDone hi).mp yes),fun no =>
      ite_eq_right (fun z => (Nat.not_le_of_lt no) ((curDone hi).mpr z))⟩)
  exact ⟨_,h.carry ht mm r,w⟩

theorem checked (ha : admitted e m a) (h : Loop e m a s 46 j) (ok : get s 0 = 0#64)
    (value : u64At s.mem.read8 (low e+112) = selected m a j) :
    ∃ t, Loop e m a t 47 j ∧ u64At t.mem.read8 (low e+112) = selected m a j ∧ Segment e s t [ev e 46] := by
  obtain ⟨t,ht,w,mm,r⟩ := branch46 ha h.toReady False (by simp [ok])
  exact ⟨_,h.carry ht mm r,by rw [mm];exact value,w⟩

end Lantern.ARM64.ComputeCommittee
