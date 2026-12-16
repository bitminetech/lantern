import LanternProofs.ARM64.NodeDbEnvelope.Row

namespace Lantern.ARM64.NodeDbEnvelope

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep multiply lowStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}


def stopLog (e : Env) (a : Args) :=
  readLog e 5 (a.table+16) :: quiet e 6 :: quiet e 7 :: if a.stop ≤ a.slot then finishLog e a else rowLog e a

theorem checkStop (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 5 s)
    (tab : get s 0 = addr a.table)
    (queryVal : get s 10 = addr a.slot) (firstVal : get s 11 = addr a.first)
    (zero : get s 9 = addr 0) (ok : ¬ a.slot < a.first) :
    Runs e m a s (ref m a) (stopLog e a) := by
  have bounds := he.bounds
  have header := he.header
  unfold stopLog
  have fits5 : Fits (a.table+16) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;omega
  have ptr0 : get s 0 + 16#64 = addr (a.table+16) := by
    rw [show get s 0 = _ from tab,← show addr 16 = 16#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h (field 12 0 16) (by decide) rfl rfl rfl 12 (by decide) (by decide)
    (addr a.stop) (readLog e 5 (a.table+16)) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr0,rfl⟩) _ ?_
  · have read := readStep ha h 12 _ _ _ ptr0 fits5 (fun q hq => .inl (by unfold Within at hq ⊢;omega));rw [he.stopEq] at read;exact read
  intro s1 h1 val1 keep1
  refine cmpBranch ha h1 10 12 (by decide) rfl (.bCond .CS (64)) (64) 23 (if a.stop ≤ a.slot then 23 else 8)
    rfl ?_ rfl _ ?_
  · right
    refine ⟨rfl,?_⟩
    rw [show get s1 10 = _ from ((keep1 10 (by decide)).trans queryVal),show get s1 12 = _ from val1,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.slot < 2^64),Nat.mod_eq_of_lt (by omega : a.stop < 2^64)] <;>
      split <;> first | rfl | omega
  intro s2 h2 same2
  by_cases past : a.stop ≤ a.slot
  · rw [ite_eq_left past] at h2
    simp only [past,ite_true]
    refine finish he ha _ h2 _ (refBound m a) (((same2 9).trans ((keep1 9 (by decide)).trans zero)).trans ?_)
    rw [reference he,ite_eq_right ok,ite_eq_left past]
  · rw [ite_eq_right past] at h2
    simp only [past,ite_false]
    exact readRow he ha h2 ((same2 0).trans ((keep1 0 (by decide)).trans tab)) ((same2 10).trans ((keep1 10 (by decide)).trans queryVal)) ((same2 11).trans ((keep1 11 (by decide)).trans firstVal)) ⟨by omega,by omega⟩

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 a.query :: readLog e 2 (a.table+8) :: quiet e 3 :: quiet e 4 :: if a.slot < a.first then finishLog e a else stopLog e a

theorem setup (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 0 s)
    (tab : get s 0 = addr a.table) (query : get s 1 = addr a.query) :
    Runs e m a s (ref m a) (footprint e m a) := by
  have bounds := he.bounds
  have header := he.header
  unfold footprint
  refine putStep ha h (movZ 9 0) (by decide) rfl rfl rfl 9 (by decide) (by decide)
    (0) (quiet e 0) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · rw [movZStep];rfl
  intro s1 h1 val1 keep1
  have ptr1 : get s1 1 + 0#64 = addr (a.query) := by
    rw [show get s1 1 = _ from ((keep1 1 (by decide)).trans query),BitVec.add_zero]
  refine putStep ha h1 (field 10 1 0) (by decide) rfl rfl rfl 10 (by decide) (by decide)
    (addr a.slot) (readLog e 1 (a.query)) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr1,rfl⟩) _ ?_
  · have read := readStep ha h1 10 _ _ _ ptr1 he.queryFit (fun q hq => .inr hq);rw [he.slotEq] at read;exact read
  intro s2 h2 val2 keep2
  have fits2 : Fits (a.table+8) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;omega
  have ptr2 : get s2 0 + 8#64 = addr (a.table+8) := by
    rw [show get s2 0 = _ from ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans tab)),← show addr 8 = 8#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h2 (field 11 0 8) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr a.first) (readLog e 2 (a.table+8)) ?_ (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr2,rfl⟩) _ ?_
  · have read := readStep ha h2 11 _ _ _ ptr2 fits2 (fun q hq => .inl (by unfold Within at hq ⊢;omega));rw [he.firstEq] at read;exact read
  intro s3 h3 val3 keep3
  refine cmpBranch ha h3 10 11 (by decide) rfl (.bCond .CC (76)) (76) 23 (if a.slot < a.first then 23 else 5)
    rfl ?_ rfl _ ?_
  · left
    refine ⟨rfl,?_⟩
    rw [show get s3 10 = _ from ((keep3 10 (by decide)).trans val2),show get s3 11 = _ from val3,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.slot < 2^64),Nat.mod_eq_of_lt (by omega : a.first < 2^64)] <;>
      split <;> first | rfl | omega
  intro s4 h4 same4
  by_cases early : a.slot < a.first
  · rw [ite_eq_left early] at h4
    simp only [early,ite_true]
    refine finish he ha _ h4 _ (refBound m a) (((same4 9).trans ((keep3 9 (by decide)).trans ((keep2 9 (by decide)).trans val1))).trans ?_)
    rw [reference he,ite_eq_left early];rfl
  · rw [ite_eq_right early] at h4
    simp only [early,ite_false]
    exact checkStop he ha h4 ((same4 0).trans ((keep3 0 (by decide)).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans tab)))) ((same4 10).trans ((keep3 10 (by decide)).trans val2)) ((same4 11).trans val3) ((same4 9).trans ((keep3 9 (by decide)).trans ((keep2 9 (by decide)).trans val1))) early

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := e.state
  have h : Ready e a 0 s :=
    ⟨by simpa [s,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  exact setup he ha h (ha.2.argRegs 0 (by simp [argsList])) (ha.2.argRegs 1 (by simp [argsList]))

end Lantern.ARM64.NodeDbEnvelope
