import LanternProofs.ARM64.MerkleRoot.Resume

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

private theorem bv_lsr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]


variable {idx cur : Nat} {v : Reference.MerkleRoot.Root}

def advanceEvents (e : Env) := [ev e 47,ev e 48,ev e 49,ev e 50,ev e 51,ev e 52,ev e 53]

theorem advance (he : Entry m a) (ha : admitted e m a) (h : Resume e m a s p idx (n+1) v)
    (hidx : idx < 2^64) (range : a.branch ≤ p ∧ p + 32*(n+1) = a.branch + 32*a.count) :
    ∃ t, Loop e m a t (p+32) (idx/2) n (low e+192) (join idx v (sibling m p (a.z p) idx)) ∧
      Segment e s t (advanceEvents e) := by
  have h47 := h.ready
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op := spReg 24 192) rfl rfl rfl 24 (by decide) (addr (low e+192)) (by
      rw [spReg,addSP,h47.sp]
      exact congrArg (fun x => (put s 24 x).advancePC) (BitVec.ofNat_add (low e) 192).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have nz : get s48 20 ≠ 0 := by
    rw [r47 _ (by decide) (by decide),h.depth]
    have := he.levels
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at zero
    exact Nat.succ_ne_zero n zero
  obtain ⟨s49,h49,p48,m48,r48⟩ := doneStep ha h48 (i := 49) (.inr ⟨nz,rfl⟩)
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op := immOp .ADD 19 19 32) rfl rfl rfl 19 (by decide) (addr (p+32)) (by
      rw [ForkDataRoot.addImm,r48,r47 _ (by decide) (by decide),h.branch]
      exact congrArg (fun x => (put s49 19 x).advancePC) (BitVec.ofNat_add p 32).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  obtain ⟨s51,h51,p50,x50,r50,m50⟩ := register ha h50 (by decide)
    (op := immOp .ADD 22 22 32) rfl rfl rfl 22 (by decide) (addr (a.z (p+32))) (by
      rw [ForkDataRoot.addImm,r49 _ (by decide) (by decide),r48,r47 _ (by decide) (by decide),
        h.root,zNext range.1]
      exact congrArg (fun x => (put s50 22 x).advancePC) (BitVec.ofNat_add (a.z p) 32).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h50.pc,h50.sp,rfl,rfl⟩)
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op := shift) rfl rfl rfl 21 (by decide) (addr (idx/2)) (by
      change (put s51 21 (get s51 21 >>> 1)).advancePC = _
      rw [r50 _ (by decide) (by decide),r49 _ (by decide) (by decide),r48,r47 _ (by decide) (by decide),h.index,bv_lsr1_ofNat idx hidx])
    [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  have sub : e.prog.evalInst (immOp .SUB 20 20 1) s52 =
      (put s52 20 (get s52 20 - 1#64)).advancePC := by
    change (put s52 20 (AddWithCarry64 (get s52 20) (~~~1#64) true).1).advancePC = _
    rw [subResult]
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op := immOp .SUB 20 20 1) rfl rfl rfl 20 (by decide) (addr n) (by
      rw [sub,r51 _ (by decide) (by decide),r50 _ (by decide) (by decide),r49 _ (by decide) (by decide),r48,
        r47 _ (by decide) (by decide),h.depth,addr,BitVec.ofNat_add]
      exact congrArg (fun x => (put s52 20 x).advancePC) (BitVec.add_sub_cancel _ _))
    [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have pc : s53.pc+(-144#64) = atPC e 17 := by rw [h53.pc,atPC,atPC,BitVec.add_assoc];rfl
  let t := s53.setPC (atPC e 17)
  have cpu : e.prog.evalInst (.b (-144)) s53 = t := congrArg s53.setPC pc
  have p53 := one ha h53 (by decide) (op := .b (-144)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have mm : t.mem = s.mem := m52.trans (m51.trans (m50.trans (m49.trans (m48.trans m47))))
  have eq (j : Nat) : get t j = get s53 j := rfl
  refine ⟨t,⟨⟨rfl,h53.running,h53.sp,h53.fp,h53.saved,h53.stable⟩,mm.symm ▸ h.saved,
    mm.symm ▸ h.original,?_,?_,?_,?_,?_,?_,by omega,by omega,.inr rfl,mm.symm ▸ h.length,?_⟩,
    (((((p47.join p48).join p49).join p50).join p51).join p52).join p53⟩
  · rw [eq,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50 _ (by decide) (by decide),x49]
  · rw [eq,x52]
  · rw [eq,r52 _ (by decide) (by decide),x51]
  · rw [eq,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),x50]
  · rw [eq,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50 _ (by decide) (by decide),r49 _ (by decide) (by decide),r48,r47 _ (by decide) (by decide),h.out]
  · rw [eq,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50 _ (by decide) (by decide),r49 _ (by decide) (by decide),r48,x47]
  · rw [mm];exact h.digest.trans combineStep

end Lantern.ARM64.MerkleRoot
