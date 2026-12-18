import LanternProofs.ARM64.MerkleBranch.Resume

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

private theorem bv_lsr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]


variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}

def advanceEvents (e : Env) := [ev e 42,ev e 43,ev e 44,ev e 45,ev e 46]

theorem advance (ha : admitted e m a) (h : Resume e m a s p idx (n+1) v)
    (hidx : idx < 2^64) (range : a.branch ≤ p ∧ p + 32*(n+1) = a.branch + 32*a.count) :
    ∃ t, Loop e m a t (p+32) (idx/2) n (low e+192) (join idx v (rootAt m p)) ∧
      Segment e s t (advanceEvents e) := by
  have h42 := h.ready
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op := spReg 24 192) rfl rfl rfl 24 (by decide) (addr (low e+192)) (by
      rw [spReg,addSP,h42.sp]
      exact congrArg (fun x => (put s 24 x).advancePC) (BitVec.ofNat_add (low e) 192).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op := immOp .ADD 19 19 32) rfl rfl rfl 19 (by decide) (addr (p+32)) (by
      rw [ForkDataRoot.addImm,r42 _ (by decide) (by decide),h.branch]
      exact congrArg (fun x => (put s43 19 x).advancePC) (BitVec.ofNat_add p 32).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op := shift) rfl rfl rfl 21 (by decide) (addr (idx/2)) (by
      change (put s44 21 (get s44 21 >>> 1)).advancePC = _
      rw [r43 _ (by decide) (by decide),r42 _ (by decide) (by decide),h.index,bv_lsr1_ofNat idx hidx])
    [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have sub : e.prog.evalInst (immOp .SUB 20 20 1) s45 =
      (put s45 20 (get s45 20 - 1#64)).advancePC := by
    change (put s45 20 (AddWithCarry64 (get s45 20) (~~~1#64) true).1).advancePC = _
    rw [subResult]
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op := immOp .SUB 20 20 1) rfl rfl rfl 20 (by decide) (addr n) (by
      rw [sub,r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),
        r42 _ (by decide) (by decide),h.depth,addr,BitVec.ofNat_add]
      exact congrArg (fun x => (put s45 20 x).advancePC) (BitVec.add_sub_cancel _ _))
    [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have pc : s46.pc+(-132#64) = atPC e 13 := by rw [h46.pc,atPC,atPC,BitVec.add_assoc];rfl
  let t := s46.setPC (atPC e 13)
  have cpu : e.prog.evalInst (.b (-132)) s46 = t := congrArg s46.setPC pc
  have p46 := one ha h46 (by decide) (op := .b (-132)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have mm : t.mem = s.mem := m45.trans (m44.trans (m43.trans m42))
  have eq (j : Nat) : get t j = get s46 j := rfl
  refine ⟨t,⟨⟨rfl,h46.running,h46.sp,h46.fp,h46.saved,h46.stable⟩,mm.symm ▸ h.saved,
    mm.symm ▸ h.original,?_,?_,?_,?_,?_,?_,by omega,by omega,.inr rfl,?_⟩,
    (((p42.join p43).join p44).join p45).join p46⟩
  · rw [eq,r45 _ (by decide) (by decide),r44 _ (by decide) (by decide),x43]
  · rw [eq,x45]
  · rw [eq,r45 _ (by decide) (by decide),x44]
  · rw [eq,r45 _ (by decide) (by decide),r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),r42 _ (by decide) (by decide),h.root]
  · rw [eq,r45 _ (by decide) (by decide),r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),r42 _ (by decide) (by decide),h.out]
  · rw [eq,r45 _ (by decide) (by decide),r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),x42]
  · rw [mm];exact h.digest

end Lantern.ARM64.MerkleBranch
