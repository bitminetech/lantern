import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Arithmetic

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
theorem Base.carry (h : Base e m a s i) (ht : Ready e j t)
    (same : t.mem = s.mem) (eq : ∀ k, k = 5 ∨ k = 19 ∨ k = 20 ∨ k = 23 → get t k = get s k) :
    Base e m a t j :=
  ⟨ht,(eq 19 (by decide)).trans h.input,(eq 20 (by decide)).trans h.seed,(eq 23 (by decide)).trans h.work,
    (eq 5 (by decide)).trans h.out,same.symm ▸ h.savedRegs,same.symm ▸ h.mem,by rw [same];exact h.count⟩

theorem branch14 (ha : admitted e m a) (h : Ready e 14 s) (flag : Prop) [Decidable flag]
    (test : get s 11 = 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 64 else 15) t ∧ Segment e s t [ev e 14] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 64 else 15))
  have cpu : e.prog.evalInst (.cbz .W64 false (r 11) 200) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 false (r 11) 200) s =
        (if (get s 11 == 0#64) then s.setPC (s.pc+200#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : ((get s 11 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 false (r 11) 200) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem branch16 (ha : admitted e m a) (h : Ready e 16 s) (flag : Prop) [Decidable flag]
    (test : get s 10 = 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 62 else 17) t ∧ Segment e s t [ev e 16] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 62 else 17))
  have cpu : e.prog.evalInst (.cbz .W64 false (r 10) 184) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 false (r 10) 184) s =
        (if (get s 10 == 0#64) then s.setPC (s.pc+184#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : ((get s 10 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 false (r 10) 184) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem branch18 (ha : admitted e m a) (h : Ready e 18 s) (flag : Prop) [Decidable flag]
    (test : get s 13 ≠ 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 62 else 19) t ∧ Segment e s t [ev e 18] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 62 else 19))
  have cpu : e.prog.evalInst (.cbz .W64 true (r 13) 176) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 true (r 13) 176) s =
        (if !(get s 13 == 0#64) then s.setPC (s.pc+176#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : (!(get s 13 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 true (r 13) 176) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem branch46 (ha : admitted e m a) (h : Ready e 46 s) (flag : Prop) [Decidable flag]
    (test : get s 0 ≠ 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 55 else 47) t ∧ Segment e s t [ev e 46] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 55 else 47))
  have cpu : e.prog.evalInst (.cbz .W64 true (r 0) 36) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 true (r 0) 36) s =
        (if !(get s 0 == 0#64) then s.setPC (s.pc+36#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : (!(get s 0 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 true (r 0) 36) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem checkCount (ha : admitted e m a) (h : Base e m a s 14) (ct : get s 11 = addr (u64At m a.count)) :
    ∃ t, Base e m a t (if u64At m a.count = 0 then 64 else 15) ∧ Segment e s t [ev e 14] ∧
      ∀ k, get t k = get s k := by
  obtain ⟨t,ht,w,mem,r⟩ := branch14 ha h.toReady (u64At m a.count = 0) (by
    rw [ct];exact addrZero (GetRandaoMix.u64At_lt m _))
  exact ⟨_,h.carry ht mem (fun j _ => r j),w,r⟩

theorem checkIndex (ha : admitted e m a) (h : Base e m a s 15) (ix : get s 10 = addr (u64At m a.index)) :
    ∃ t, Base e m a t (if ¬next m a < 2^64 then 62 else 17) ∧ Segment e s t [ev e 15,ev e 16] ∧
      get t 10 = addr (next m a) ∧ ∀ k, k < 31 → k ≠ 10 → get t k = get s k := by
  let s15 := s
  have h15 : Ready e 15 s15 := h.toReady
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op := immOp .ADD 10 10 1) rfl rfl rfl 10 (by decide) (addr (next m a)) (by
      rw [ForkDataRoot.addImm,show get s15 10 = _ from ix]
      exact congrArg (fun v => (put s15 10 v).advancePC) (BitVec.ofNat_add (u64At m a.index) 1).symm) [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)

  obtain ⟨t,ht,w,mem,r⟩ := branch16 ha h16 (¬next m a < 2^64) (by rw [x15];exact nextZero m a)
  exact ⟨_,h.carry ht (mem.trans m15) (fun k hk => (r k).trans (r15 k (by omega) (by omega))),
    p15.join w,(r 10).trans x15,fun k lo ne => (r k).trans (r15 k lo ne)⟩

theorem checkProduct (ha : admitted e m a) (h : Base e m a s 17)
    (n : get s 9 = addr (len m a)) (ix : get s 10 = addr (next m a)) (fit : next m a < 2^64) :
    ∃ t, Base e m a t (if ¬product m a < 2^64 then 62 else 19) ∧ Segment e s t [ev e 17,ev e 18] ∧
      ∀ k, k < 31 → k ≠ 13 → get t k = get s k := by
  let s17 := s
  have h17 : Ready e 17 s17 := h.toReady
  have nf : len m a < 2^64 := GetRandaoMix.u64At_lt _ _
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op := .dataProc3 .W64 .UMULH (r 13) (r 9) (r 10) .xzr) rfl rfl rfl 13 (by decide) (addr (product m a / 2^64)) (by
      change (put s17 13 ((((get s17 9).zeroExtend 128 * (get s17 10).zeroExtend 128) >>> 64).truncate 64)).advancePC = _
      rw [umulh_val,show get s17 9 = _ from n,show get s17 10 = _ from ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt nf];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)

  obtain ⟨t,ht,w,mem,r⟩ := branch18 ha h18 (¬product m a < 2^64) (by
    rw [x17];exact not_congr (high_zero_iff _ _ nf fit))
  exact ⟨_,h.carry ht (mem.trans m17) (fun k hk => (r k).trans (r17 k (by omega) (by omega))),
    p17.join w,fun k lo ne => (r k).trans (r17 k lo ne)⟩

end Lantern.ARM64.ComputeCommittee
