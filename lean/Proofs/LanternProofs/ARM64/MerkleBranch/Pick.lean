import LanternProofs.ARM64.MerkleBranch.Read

namespace Lantern.ARM64.MerkleBranch

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}

theorem stopStep (ha : admitted e m a) (h : Ready e 13 s)
    (flag : (get s 20 = 0 ∧ i = 47) ∨ (get s 20 ≠ 0 ∧ i = 14)) :
    ∃ t, Ready e i t ∧ Segment e s t [ev e 13] ∧ t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e i)
  have cpu : e.prog.evalInst stop s = t := by
    change (if (get s 20 == 0#64) then s.setPC (s.pc+136#64) else s.advancePC) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [hx,ite_eq_left (by decide),h.pc,atPC,BitVec.add_assoc];rfl
    · have z := beq_eq_false_iff_ne.mpr (show get s 20 ≠ 0#64 from hx)
      rw [z,ite_eq_right (by decide)]
      exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem bitStep (ha : admitted e m a) (h : Ready e 16 s)
    (flag : get s 21 = addr idx) :
    ∃ t, Ready e (if idx%2 = 0 then 19 else 17) t ∧ Segment e s t [ev e 16] ∧
      t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e (if idx%2 = 0 then 19 else 17))
  have cpu : e.prog.evalInst bit s = t := by
    have z : e.prog.evalInst bit s =
        if (get s 21).getLsbD 0 then s.advancePC else s.setPC (s.pc+12#64) := by
      simp [Program.evalInst,bit,execInstWithSvc,r]
      change (if (get s 21)[0] = false then _ else _) = _
      cases (get s 21)[0] <;> rfl
    rw [z,flag,show (addr idx).getLsbD 0 = decide (idx%2 = 1) by
      simp [addr,BitVec.getLsbD,Nat.testBit_zero]]
    by_cases b : idx%2 = 0
    · simp only [b,decide_false, Bool.false_eq_true,↓reduceIte,t,h.pc,atPC,BitVec.add_assoc];rfl
    · have one : idx%2 = 1 := by omega
      simp only [one,decide_true,↓reduceIte,t,Nat.one_ne_zero]
      exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

def choose (e : Env) (idx : Nat) :=
  [ev e 13,ev e 14,ev e 15,ev e 16] ++ (if idx%2 = 0 then [] else [ev e 17,ev e 18])

def lptr (idx cur p : Nat) := if idx%2 = 0 then cur else p
def rptr (idx cur p : Nat) := if idx%2 = 0 then p else cur

theorem pick (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx (n+1) cur v) :
    ∃ t, Ready e 19 t ∧ Segment e s t (choose e idx) ∧ t.mem = s.mem ∧
      get t 9 = addr (lptr idx cur p) ∧ get t 10 = addr (rptr idx cur p) ∧
      ∀ j, 19 ≤ j → j ≤ 24 → get t j = get s j := by
  have nz : get s 20 ≠ 0 := by
    rw [h.depth]
    have fit := he.branchFit
    have := h.range
    unfold Fits at fit
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at zero
    exact Nat.succ_ne_zero n zero
  obtain ⟨s14,h14,p13,m13,r13⟩ := stopStep ha h.ready (i := 14) (.inr ⟨nz,rfl⟩)
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide) (op := mv 9 24) rfl rfl rfl 9
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide) (op := mv 10 19) rfl rfl rfl 10
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)

  obtain ⟨s17,h17,p16,m16,r16⟩ := bitStep ha h16 (idx := idx) (by
    rw [r15 _ (by decide) (by decide),r14 _ (by decide) (by decide),r13,h.index])
  have kept (j) (lo : 19 ≤ j) (hi : j ≤ 24) : get s17 j = get s j := by
    rw [r16,r15 _ (by omega) (by omega),r14 _ (by omega) (by omega),r13]
  have mm := m16.trans (m15.trans (m14.trans m13))
  by_cases b : idx%2 = 0
  · simp only [b, ↓reduceIte] at h17
    refine ⟨s17,h17,?_,mm,?_,?_,kept⟩
    · rw [choose,ite_eq_left b];exact ((p13.join p14).join p15).join p16
    · rw [r16,r15 _ (by decide) (by decide),x14,r13,h.node,lptr,ite_eq_left b]
    · rw [r16,x15,r14 _ (by decide) (by decide),r13,h.branch,rptr,ite_eq_left b]
  simp only [b, ↓reduceIte] at h17
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide) (op := mv 9 19) rfl rfl rfl 9
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := register ha h18 (by decide) (op := mv 10 24) rfl rfl rfl 10
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)

  refine ⟨s19,h19,?_,m18.trans (m17.trans mm),?_,?_,?_⟩
  · rw [choose,ite_eq_right b];exact ((((p13.join p14).join p15).join p16).join p17).join p18
  · rw [r18 _ (by decide) (by decide),x17,kept _ (by decide) (by decide),h.branch,lptr,ite_eq_right b]
  · rw [x18,r17 _ (by decide) (by decide),kept _ (by decide) (by decide),h.node,rptr,ite_eq_right b]
  · intro j lo hi
    rw [r18 _ (by omega) (by omega),r17 _ (by omega) (by omega),kept _ lo hi]

end Lantern.ARM64.MerkleBranch
