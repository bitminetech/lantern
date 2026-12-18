import LanternProofs.ARM64.ShuffledPermutation.Pop

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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

def closing (failed : Exit) (e : Env) := [ev e (lastPair failed-6)] ++ recover failed e

theorem close (ha : admitted e m a) (failed : Exit) (h : Ready e (lastPair failed-6) s)
    (saved : Saved e s.mem.read8) :
    ∃ f, Walk e s f (closing failed e) ∧ machine.returned e f ∧ f.mem = s.mem ∧ get f 0 = statusWord failed := by
  have hpc : lastPair failed - 6 + 1 = lastPair failed - 5 := by cases failed <;> decide
  obtain ⟨t,ht,seg,x,_,mem⟩ := register ha h (by cases failed <;> decide)
    (op := movZ 0 (match failed with | .ok => 0 | .invalid => 5 | .short => 1)) (by cases failed <;> rfl) rfl rfl 0 (by decide)
    (statusWord failed) (by rw [movZStep];cases failed <;> rfl) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [hpc] at ht
  have ok : Restoring failed e t 5 := ⟨ht,by rw [mem];exact saved,x,by intro j lo hi;omega⟩
  obtain ⟨f,path,ret,eq,z⟩ := returnAll ha ok
  exact ⟨f,seg path,ret,eq.trans mem,z⟩

def Completed (e : Env) (m : Reference.Memory) (a : Args) (f : State) :=
  machine.returned e f ∧ result m a (get f 0).toNat f.mem.read8 ∧
    ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q


def Frame (e : Env) (a : Args) (m b : Reference.Memory) :=
  ∀ q, ¬Writable a q → ¬stack e q → b q = m q

theorem reject (he : Entry m a) (ha : admitted e m a) {z : Exit}
    (h : Ready e (lastPair z-6) s) (saved : Saved e s.mem.read8) (mem : Original e m s.mem.read8)
    (bad : (z = .invalid ∧ ¬u64At m a.count ≤ 2^40) ∨
      (z = .short ∧ u64At m a.count ≤ 2^40 ∧ ¬Enough a (u64At m a.count))) :
    ∃ f, Walk e s f (closing z e) ∧ Completed e m a f := by
  obtain ⟨f,w,ret,eq,status⟩ := close ha z h saved
  have orig (q) (hw : Writable a q) : s.mem.read8 q = m q :=
    mem q (fun hs => (ha.2.stackApart q hs).2.2 hw)
  have first : u64At s.mem.read8 a.work = a.workBytes := by
    have fit := he.workFit
    have := he.workHeader
    unfold Fits at *
    exact (wordEq (by unfold Fits;omega) (fun q hq => orig q (.inl (by unfold Within at *;omega)))).trans he.workSize
  refine ⟨f,w,ret,?_,?_⟩
  · rw [status,eq]
    refine ⟨first,.inr ⟨?_,fun _ hj => orig _ (.inr (inside he.outFit hj)),
      fun _ hj => orig _ (.inl (inside he.workFit hj))⟩⟩
    rcases bad with ⟨rfl,b⟩|⟨rfl,b⟩
    · exact .inl ⟨rfl,rejected b⟩
    · exact .inr ⟨rfl,b⟩
  · intro q _ ns;rw [eq];exact mem q ns

theorem publish (ha : admitted e m a) (l : Layout m a n)
    (h : Ready e 90 s) (saved : Saved e s.mem.read8) (mem : Frame e a m s.mem.read8)
    (heads : Headers a s.mem.read8 n)
    (data : Table a s.mem.read8 (seedAt m a.seed) n (rounds a.preset) 0) :
    ∃ f, Walk e s f (closing .ok e) ∧ Completed e m a f := by
  obtain ⟨f,w,ret,eq,status⟩ := close ha .ok h saved
  refine ⟨f,w,ret,?_,?_⟩
  · rw [status,eq];exact success l heads data
  · rw [eq];exact mem

end Lantern.ARM64.ShuffledPermutation
