import LanternProofs.ARM64.ComputeDomain.Resume

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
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

theorem branchStep (ha : admitted e m a) (h : Ready e 8 s)
    (flag : (get s 0 = 0 ∧ i = 9) ∨ (get s 0 = 1 ∧ i = 22)) :
    ∃ t, Ready e i t ∧ Segment e s t [ev e 8] ∧ t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e i)
  have cpu : e.prog.evalInst branch s = t := by
    change (if (get s 0 == 0#64) != true then s.setPC (s.pc+56#64) else s.advancePC) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [hx,ite_eq_right (by decide)]
      exact congrArg s.setPC (forward h.pc)
    · rw [hx,ite_eq_left (by decide),h.pc,atPC,BitVec.add_assoc];rfl
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

def back (e : Env) := [ev e 22 (slots e false 0),endEvent e]

theorem finish (ha : admitted e m a) (h : Ready e 22 s) (reg : savedRegs e s.mem.read8) :
    ∃ f, Walk e s f (back e) ∧ machine.returned e f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have loc : s.sp+8#64 = addr (low e+8) := by rw [h.sp];exact (BitVec.ofNat_add _ _).symm
  have top : s.sp+64#64 = e.state.sp := by
    rw [h.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _
  let u := put (put s 29 (get e.state 29)) 30 (get e.state 30)
  let t := (u.writeReg64 .sp e.state.sp).advancePC
  have cpu : e.prog.evalInst leave s = t := by
    have z := exec_ldp_post_29_30 (evalSvc e.prog.svc) s 64#64 (h.alignedSP ha)
      (by rw [h.sp]; exact canGet ha h.stable (i := 0) (by decide))
      (by rw [loc]; exact canGet ha h.stable (i := 8) (by decide))
    rw [loc,top,h.sp,readWord reg.1,readWord reg.2] at z
    exact z
  have obs : mkEvent leave s = ev e 22 (slots e false 0) := by
    change Event.mk s.pc s.sp [⟨false,s.sp,8⟩,⟨false,s.sp+8#64,8⟩] none = _
    rw [loc,h.sp,h.pc];rfl
  have seg := one ha h (by decide) rfl rfl rfl cpu _ obs
  have pc : t.pc = atPC e 23 := forward (s := u.writeReg64 .sp e.state.sp) h.pc
  have hf : e.prog.fetchMem t.mem t.pc = some retInst :=
    fetch (s := t) ha.1 (Ready.loaded (s := s) ha h) ⟨23,by decide⟩ pc
  have last : Walk e t (t.setPC (get t 30)) [endEvent e] := by
    have evr : e.mkEvent retInst t = endEvent e := by
      rw [ha.1.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩
    rw [← evr,← retStep e.prog t]
    exact .last h.running hf rfl h.running
  refine ⟨_,seg last,⟨⟨rfl,rfl,?_,?_⟩,h.fp⟩,rfl,rfl⟩
  · intro j lo hi
    by_cases eq : j = 29
    · subst j;rfl
    change get u j = get e.state j
    have diff (k : Nat) (hk : k = 29 ∨ k = 30) :
        BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
      intro hx
      have := congrArg BitVec.toNat hx
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [show u = put (put s 29 (get e.state 29)) 30 (get e.state 30) from rfl,
      getPutOther _ _ _ _ (diff 30 (Or.inr rfl)),getPutOther _ _ _ _ (diff 29 (Or.inl rfl))]
    exact h.saved j (by omega) (by omega)
  · exact h.saved 18 (by decide) (by decide)

theorem loadPtrs (ha : admitted e m a) (h : Ready e 9 s) (saved : Saved e a s.mem.read8) :
    ∃ t, Ready e 10 t ∧ Segment e s t [ev e 9 (slots e false 16)] ∧
      t.mem = s.mem ∧ get t 9 = addr a.kind ∧ get t 10 = addr a.out := by
  let t := (put (put s 9 (addr a.kind)) 10 (addr a.out)).advancePC
  have p1 : s.sp+16#64 = addr (low e+16) := by rw [h.sp];exact (BitVec.ofNat_add _ _).symm
  have p2 : s.sp+16#64+8#64 = addr (low e+24) := by rw [p1];exact (BitVec.ofNat_add _ 8).symm
  have c1 : s.mem.canRead (s.sp+16#64) 8 = true := p1.symm ▸ canGet ha h.stable (i := 16) (by decide)
  have c2 : s.mem.canRead (s.sp+16#64+8#64) 8 = true := p2.symm ▸ canGet ha h.stable (i := 24) (by decide)
  have x : s.mem.read64 (s.sp+16#64) = addr a.kind := by
    rw [p1];exact readWord (saved.kind.trans (Nat.mod_eq_of_lt (ha.2.argFit _ (by simp [argsList]))).symm)
  have y : s.mem.read64 (s.sp+16#64+8#64) = addr a.out := by
    rw [p2];exact readWord (saved.out.trans (Nat.mod_eq_of_lt (ha.2.argFit _ (by simp [argsList]))).symm)
  have cpu : e.prog.evalInst restore s = t := by
    have hc : checkAddrSPAligned s (.Offset .sp 16) = true := h.alignedSP ha
    have hev : evalAddrMode s (.Offset .sp 16) = (s.sp+16#64, none) := rfl
    simp only [Program.evalInst,restore,execInstWithSvc,execLdp,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,c1,c2,Bool.and_self,Arm64.Memory.readSized,State.writeReg,x,y]
    rfl
  have obs : mkEvent restore s = ev e 9 (slots e false 16) := by
    change Event.mk s.pc s.sp [⟨false,s.sp+16#64,8⟩,⟨false,s.sp+16#64+8#64,8⟩] none = _
    rw [p2,p1,h.sp,h.pc];rfl
  refine ⟨t,⟨forward (s := put (put s 9 (addr a.kind)) 10 (addr a.out)) h.pc,
    h.running,h.sp,h.fp,?_,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu _ obs,rfl,rfl,rfl⟩
  intro j lo hi
  have diff (k : Nat) (hk : k = 9 ∨ k = 10) : BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
    intro hx
    have := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_ofNat] at this
    omega
  unfold t
  rw [getNext,getPutOther _ _ _ _ (diff 10 (Or.inr rfl)),getPutOther _ _ _ _ (diff 9 (Or.inl rfl))]
  exact h.saved j lo hi

end Lantern.ARM64.ComputeDomain
