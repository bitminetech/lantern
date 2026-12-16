import LanternProofs.ARM64.DbDiffer.Choose

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

theorem shifted (x : Nat) : addr x <<< 3 = addr (x*8) := by
  unfold addr
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul]
  rfl

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.range :: readLog e 1 (a.range+8) :: readLog e 2 (a.range+16) ::
    quiet e 3 :: quiet e 4 :: chooseLog e a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := e.state
  have h : Ready e a 0 s :=
    ⟨by simpa [s,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s 0 = addr a.base := ha.2.argRegs 0 (by simp [argsList])
  have state : get s 1 = addr a.state := ha.2.argRegs 1 (by simp [argsList])
  have rangeArg : get s 2 = addr a.range := ha.2.argRegs 2 (by simp [argsList])
  have fits0 : Fits (a.range) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  have ptr0 : get s 2 + 0#64 = addr (a.range) := by
    rw [show get s 2 = _ from rangeArg,BitVec.add_zero]
  refine putStep ha h (field 9 2 0) (by decide) rfl rfl rfl 9 (by decide) (by decide)
    (addr (u64At m (a.range))) (readLog e 0 (a.range)) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr0,rfl⟩) _ ?_
  · exact readStep ha h _ _ _ _ ptr0 fits0 (fun q hq => .inr (by unfold Within at hq ⊢;omega))
  intro s1 h1 val1 keep1
  change get s1 9 = addr (u64At m a.range) at val1
  rw [he.commonEq] at val1
  have fits1 : Fits (a.range+8) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  have ptr1 : get s1 2 + 8#64 = addr (a.range+8) := by
    rw [show get s1 2 = _ from ((keep1 2 (by decide)).trans rangeArg),← show addr 8 = 8#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h1 (field 10 2 8) (by decide) rfl rfl rfl 10 (by decide) (by decide)
    (addr (u64At m (a.range+8))) (readLog e 1 (a.range+8)) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr1,rfl⟩) _ ?_
  · exact readStep ha h1 _ _ _ _ ptr1 fits1 (fun q hq => .inr (by unfold Within at hq ⊢;omega))
  intro s2 h2 val2 keep2
  rw [he.sizeEq] at val2
  have fits2 : Fits (a.range+16) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  have ptr2 : get s2 2 + 16#64 = addr (a.range+16) := by
    rw [show get s2 2 = _ from ((keep2 2 (by decide)).trans ((keep1 2 (by decide)).trans rangeArg)),← show addr 16 = 16#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h2 (field 11 2 16) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr (u64At m (a.range+16))) (readLog e 2 (a.range+16)) ?_ (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr2,rfl⟩) _ ?_
  · exact readStep ha h2 _ _ _ _ ptr2 fits2 (fun q hq => .inr (by unfold Within at hq ⊢;omega))
  intro s3 h3 val3 keep3
  rw [he.wordEq] at val3
  refine putStep ha h3 (lsl 11 11 3) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr a.start) (quiet e 3) ?_ (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩) _ ?_
  · rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s3 11 (get s3 11 <<< 3)).advancePC = _
    rw [val3,shifted] <;> rfl
  intro s4 h4 val4 keep4
  refine putStep ha h4 (immOp .ADD 12 11 8) (by decide) rfl rfl rfl 12 (by decide) (by decide)
    (addr (a.start+8)) (quiet e 4) ?_ (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩) _ ?_
  · rw [addStep,val4,show (8 : BitVec 12).zeroExtend 64 = addr 8 from rfl,← BitVec.ofNat_add]
  intro s5 h5 val5 keep5
  exact choose he ha h5
    ((keep5 1 (by decide)).trans ((keep4 1 (by decide)).trans ((keep3 1 (by decide)).trans ((keep2 1 (by decide)).trans ((keep1 1 (by decide)).trans state)))))
    ((keep5 0 (by decide)).trans ((keep4 0 (by decide)).trans ((keep3 0 (by decide)).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base)))))
    ((keep5 9 (by decide)).trans ((keep4 9 (by decide)).trans ((keep3 9 (by decide)).trans ((keep2 9 (by decide)).trans val1))))
    ((keep5 10 (by decide)).trans ((keep4 10 (by decide)).trans ((keep3 10 (by decide)).trans val2)))
    ((keep5 11 (by decide)).trans val4)
    val5

end Lantern.ARM64.DbDiffer
