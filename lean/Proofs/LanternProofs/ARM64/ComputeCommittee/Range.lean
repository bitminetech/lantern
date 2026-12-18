import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Guard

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



theorem divide (ha : admitted e m a) (h : Base e m a s 19) (g : Good m a)
    (n : get s 9 = addr (len m a)) (ix : get s 10 = addr (next m a))
    (ct : get s 11 = addr (u64At m a.count)) :
    ∃ t, Base e m a t 23 ∧ Segment e s t [ev e 19,ev e 20,ev e 21,ev e 22] ∧
      get t 9 = addr (len m a) ∧ get t 21 = addr (start m a) ∧ get t 22 = addr (stop m a) := by
  let s19 := s
  have h19 : Ready e 19 s19 := h.toReady
  have nf : len m a < 2^64 := GetRandaoMix.u64At_lt _ _
  have cf := GetRandaoMix.u64At_lt m a.count
  have nz : addr (u64At m a.count) ≠ 0#64 := mt (addrZero cf).mp g.1
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op := .dataProc3 .W64 .MADD (r 12) (r 9) (r 10) .xzr) rfl rfl rfl 12 (by decide) (addr (product m a)) (by
      change (put s19 12 (0#64 + get s19 9 * get s19 10)).advancePC = _
      rw [BitVec.zero_add,show get s19 9 = _ from n,show get s19 10 = _ from ix]
      exact congrArg (fun v => (put s19 12 v).advancePC) (BitVec.ofNat_mul _ _).symm) [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide)
    (op := .dataProc2 .W64 .UDIV (r 22) (r 12) (r 11)) rfl rfl rfl 22 (by decide) (addr (stop m a)) (by
      have cc : get s20 11 = addr (u64At m a.count) := by rw [r19 11 (by decide) (by decide),show get s19 11 = _ from ct]
      change (put s20 22 (if get s20 11 == 0#64 then 0#64 else get s20 12 / get s20 11)).advancePC = _
      rw [cc,beq_eq_false_iff_ne.mpr nz,ite_eq_right (by decide),x19,quotientEq (g.2.2) cf];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op := .addSubShift .W64 .SUB (r 12) (r 12) (r 9) .LSL 0) rfl rfl rfl 12 (by decide) (addr (len m a * u64At m a.index)) (by
      rw [subRegStep,r20 12 (by decide) (by decide),x19,r20 9 (by decide) (by decide),r19 9 (by decide) (by decide),show get s19 9 = _ from n,difference]) [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op := .dataProc2 .W64 .UDIV (r 21) (r 12) (r 11)) rfl rfl rfl 21 (by decide) (addr (start m a)) (by
      have cc : get s22 11 = addr (u64At m a.count) := by rw [r21 11 (by decide) (by decide),r20 11 (by decide) (by decide),r19 11 (by decide) (by decide),show get s19 11 = _ from ct]
      change (put s22 21 (if get s22 11 == 0#64 then 0#64 else get s22 12 / get s22 11)).advancePC = _
      rw [cc,beq_eq_false_iff_ne.mpr nz,ite_eq_right (by decide),x21,quotientEq (firstFit g) cf];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  refine ⟨_,h.carry h23 (by rw [m22,m21,m20,m19]) ?_,(((p19.join p20).join p21).join p22),?_,x22,?_⟩
  · intro k hk
    rw [r22 k (by omega) (by omega),r21 k (by omega) (by omega),r20 k (by omega) (by omega),r19 k (by omega) (by omega)]
  · rw [r22 9 (by decide) (by decide),r21 9 (by decide) (by decide),r20 9 (by decide) (by decide),r19 9 (by decide) (by decide),show get s19 9 = _ from n]
  · rw [r22 22 (by decide) (by decide),r21 22 (by decide) (by decide),x20]

theorem test23 (ha : admitted e m a) (h : Base e m a s 23) (g : Good m a)
    (u : get s 21 = addr (start m a)) (v : get s 22 = addr (stop m a)) :
    ∃ t, Base e m a t (if start m a = stop m a then 27 else 25) ∧ Segment e s t [ev e 23,ev e 24] ∧
      ∀ k, get t k = get s k := by
  obtain ⟨t,ht,w,mm,r⟩ := compareBranch ha h.toReady (by decide)
    (cmp 21 22) rfl rfl rfl (x := start m a) (y := stop m a) ((bound g).1) ((bound g).2)
    (by rw [← u,← v];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .EQ 12 27 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if start m a = stop m a then 27 else 25)
    (.inr (.inr ⟨rfl,fun yes => ite_eq_left yes,fun no => ite_eq_right no⟩))
  exact ⟨_,h.carry ht mm (fun k _ => r k),w,r⟩

theorem test25 (ha : admitted e m a) (h : Base e m a s 25) (g : Good m a)
    (u : get s 9 = addr (len m a)) (v : get s 22 = addr (stop m a)) :
    ∃ t, Base e m a t (if len m a < stop m a then 64 else 27) ∧ Segment e s t [ev e 25,ev e 26] ∧
      ∀ k, get t k = get s k := by
  obtain ⟨t,ht,w,mm,r⟩ := compareBranch ha h.toReady (by decide)
    (cmp 9 22) rfl rfl rfl (x := len m a) (y := stop m a) (GetRandaoMix.u64At_lt _ _) ((bound g).2)
    (by rw [← u,← v];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CC 152 64 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if len m a < stop m a then 64 else 27)
    (.inr (.inl ⟨rfl,fun yes => ite_eq_left yes,fun no => ite_eq_right (by omega)⟩))
  exact ⟨_,h.carry ht mm (fun k _ => r k),w,r⟩

end Lantern.ARM64.ComputeCommittee
