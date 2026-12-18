import LanternProofs.ARM64.MerkleRoot.Init

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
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

variable {idx cur : Nat} {v : Reference.MerkleRoot.Root}

theorem stopStep (ha : admitted e m a) (h : Ready e 19 s)
    (flag : (get s 20 = 0 ∧ i = 24) ∨ (get s 20 ≠ 0 ∧ i = 20)) :
    ∃ t, Ready e i t ∧ Segment e s t [ev e 19] ∧ t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e i)
  have cpu : e.prog.evalInst stop s = t := by
    change (if (get s 20 == 0#64) then s.setPC (s.pc+20#64) else s.advancePC) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [hx,ite_eq_left (by decide),h.pc,atPC,BitVec.add_assoc];rfl
    · have z := beq_eq_false_iff_ne.mpr (show get s 20 ≠ 0#64 from hx)
      rw [z,ite_eq_right (by decide)]
      exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem doneStep (ha : admitted e m a) (h : Ready e 48 s)
    (flag : (get s 20 = 0 ∧ i = 54) ∨ (get s 20 ≠ 0 ∧ i = 49)) :
    ∃ t, Ready e i t ∧ Segment e s t [ev e 48] ∧ t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e i)
  have cpu : e.prog.evalInst done s = t := by
    change (if (get s 20 == 0#64) then s.setPC (s.pc+24#64) else s.advancePC) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [hx,ite_eq_left (by decide),h.pc,atPC,BitVec.add_assoc];rfl
    · have z := beq_eq_false_iff_ne.mpr (show get s 20 ≠ 0#64 from hx)
      rw [z,ite_eq_right (by decide)]
      exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem bitStep (ha : admitted e m a) (h : Ready e 21 s)
    (flag : get s 21 = addr idx) :
    ∃ t, Ready e (if idx%2 = 0 then 24 else 22) t ∧ Segment e s t [ev e 21] ∧
      t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e (if idx%2 = 0 then 24 else 22))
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

def choose (e : Env) (n idx : Nat) :=
  [ev e 17,ev e 18,ev e 19] ++ (if n = 0 then [] else
    [ev e 20,ev e 21] ++ (if idx%2 = 0 then [] else [ev e 22,ev e 23]))

theorem pick (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx n cur v) :
    ∃ t, Ready e 24 t ∧ Segment e s t (choose e n idx) ∧ t.mem = s.mem ∧
      get t 9 = addr (lptr n idx cur p) ∧ get t 10 = addr (rptr a (low e+224) n idx cur p) ∧
      ∀ j, 19 ≤ j → j ≤ 24 → get t j = get s j := by
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h.ready (by decide) (op := mv 9 24) rfl rfl rfl 9
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.ready.sp,rfl,rfl⟩)
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := register ha h18 (by decide)
    (op := spReg 10 224) rfl rfl rfl 10 (by decide) (addr (low e+224)) (by
      rw [spReg,addSP,h18.sp]
      exact congrArg (fun x => (put s18 10 x).advancePC) (BitVec.ofNat_add (low e) 224).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have dep : get s19 20 = addr n := by rw [r18 _ (by decide) (by decide),r17 _ (by decide) (by decide),h.depth]
  by_cases hn : n = 0
  · obtain ⟨u,hu,path,mem,regs⟩ := stopStep ha h19 (i := 24) (.inl ⟨by rw [dep,hn];rfl,rfl⟩)
    refine ⟨u,hu,?_,mem.trans (m18.trans m17),?_,?_,?_⟩
    · rw [choose,ite_eq_left hn]; exact (p17.join p18).join path
    · rw [regs,r18 _ (by decide) (by decide),x17,h.node,lptr,ite_eq_left hn]
    · rw [regs,x18,rptr,ite_eq_left hn]
    · intro j lo hi
      rw [regs,r18 _ (by omega) (by omega),r17 _ (by omega) (by omega)]
  have nz : get s19 20 ≠ 0 := by
    rw [dep]
    have := h.range
    have := he.levels
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)] at zero
    exact hn zero
  obtain ⟨s20,h20,p19,m19,r19⟩ := stopStep ha h19 (i := 20) (.inr ⟨nz,rfl⟩)
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide) (op := mv 10 22) rfl rfl rfl 10
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  obtain ⟨s22,h22,p21,m21,r21⟩ := bitStep ha h21 (idx := idx) (by
    rw [r20 _ (by decide) (by decide),r19,r18 _ (by decide) (by decide),r17 _ (by decide) (by decide),h.index])
  have kept (j) (lo : 19 ≤ j) (hi : j ≤ 24) : get s22 j = get s j := by
    rw [r21,r20 _ (by omega) (by omega),r19,r18 _ (by omega) (by omega),r17 _ (by omega) (by omega)]
  have mm := m21.trans (m20.trans (m19.trans (m18.trans m17)))
  by_cases b : idx%2 = 0
  · simp only [b, ↓reduceIte] at h22
    refine ⟨s22,h22,?_,mm,?_,?_,kept⟩
    · rw [choose,ite_eq_right hn,ite_eq_left b];exact (((p17.join p18).join p19).join p20).join p21
    · rw [r21,r20 _ (by decide) (by decide),r19,r18 _ (by decide) (by decide),x17,h.node,lptr,ite_eq_right hn,ite_eq_left b]
    · rw [r21,x20,r19,r18 _ (by decide) (by decide),r17 _ (by decide) (by decide),h.root,rptr,ite_eq_right hn,ite_eq_left b]
  simp only [b, ↓reduceIte] at h22
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide) (op := mv 9 19) rfl rfl rfl 9
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := register ha h23 (by decide) (op := mv 10 24) rfl rfl rfl 10
    (by decide) _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)

  refine ⟨s24,h24,?_,m23.trans (m22.trans mm),?_,?_,?_⟩
  · rw [choose,ite_eq_right hn,ite_eq_right b];exact (((((p17.join p18).join p19).join p20).join p21).join p22).join p23
  · rw [r23 _ (by decide) (by decide),x22,kept _ (by decide) (by decide),h.branch,lptr,ite_eq_right hn,ite_eq_right b]
  · rw [x23,r22 _ (by decide) (by decide),kept _ (by decide) (by decide),h.node,rptr,ite_eq_right hn,ite_eq_right b]
  · intro j lo hi
    rw [r23 _ (by omega) (by omega),r22 _ (by omega) (by omega),kept _ lo hi]

end Lantern.ARM64.MerkleRoot
