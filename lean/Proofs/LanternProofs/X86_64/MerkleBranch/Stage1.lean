import LanternProofs.X86_64.MerkleBranch.Stage

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {x y : Nat} {z : Memory}

theorem stage2 (ha : admitted e m a) (h : Copying e a z s x y 81 2) (src : Source e a x) :
    ∃ t, Copying e a z t x y 90 3 ∧ Segment e s t [entry e 81 i81,entry e 85 i85]
      [rd (x+8) 8,wr (low e+72) 8] ∧ Keep s t := by
  let s81 := s
  have h81 := h.ready
  have ptr : s81.regs.get .rdi + 8 = addr (x+8) := by
    rw [h.first];exact (BitVec.ofNat_add x 8).symm
  generalize st81 : step i81 s81 = s85
  obtain ⟨pc81,l81,fp81,df81,m81,x81,r81⟩ := exec81 h81.live st81.symm
  have p81 := single ha h81 i81 rfl (by decide) (by decide) st81.symm (xs := [rd (x+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h85 : Ready e a s85 85 := h81.move pc81 l81 fp81 df81 m81 .rax r81 ((r81 _ (by decide)).trans h81.slot)
  have val : s85.regs.get .rax = addr (u64At z (x+8)) := by
    rw [x81,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s85.regs.get .rsp + 64 = addr (low e+72) := by
    rw [h85.slot];exact (BitVec.ofNat_add (low e+8) 64).symm
  generalize st85 : step i85 s85 = s90
  obtain ⟨pc85,l85,fp85,df85,m85,r85⟩ := exec85 h85.live st85.symm
  have p85 := single ha h85 i85 rfl (by decide) (by decide) st85.symm (xs := [wr (low e+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i85,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m85
  obtain ⟨fr,w⟩ := stored (k := 72) ha h85.frame _ (by decide) m85
  rw [m81,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h85.store pc85 l85 fp85 df85 r85 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p81.join p85,?_⟩
  · rw [r85,r81 _ (by decide),h.first]
  · rw [r85,r81 _ (by decide),h.second]
  · intro g hg;rw [r85,r81 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage3 (ha : admitted e m a) (h : Copying e a z s x y 90 3) (src : Source e a y) :
    ∃ t, Copying e a z t x y 99 4 ∧ Segment e s t [entry e 90 i90,entry e 94 i94]
      [rd (y+8) 8,wr (low e+104) 8] ∧ Keep s t := by
  let s90 := s
  have h90 := h.ready
  have ptr : s90.regs.get .rsi + 8 = addr (y+8) := by
    rw [h.second];exact (BitVec.ofNat_add y 8).symm
  generalize st90 : step i90 s90 = s94
  obtain ⟨pc90,l90,fp90,df90,m90,x90,r90⟩ := exec90 h90.live st90.symm
  have p90 := single ha h90 i90 rfl (by decide) (by decide) st90.symm (xs := [rd (y+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i90,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h94 : Ready e a s94 94 := h90.move pc90 l90 fp90 df90 m90 .rax r90 ((r90 _ (by decide)).trans h90.slot)
  have val : s94.regs.get .rax = addr (u64At z (y+8)) := by
    rw [x90,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s94.regs.get .rsp + 96 = addr (low e+104) := by
    rw [h94.slot];exact (BitVec.ofNat_add (low e+8) 96).symm
  generalize st94 : step i94 s94 = s99
  obtain ⟨pc94,l94,fp94,df94,m94,r94⟩ := exec94 h94.live st94.symm
  have p94 := single ha h94 i94 rfl (by decide) (by decide) st94.symm (xs := [wr (low e+104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i94,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m94
  obtain ⟨fr,w⟩ := stored (k := 104) ha h94.frame _ (by decide) m94
  rw [m90,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h94.store pc94 l94 fp94 df94 r94 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p90.join p94,?_⟩
  · rw [r94,r90 _ (by decide),h.first]
  · rw [r94,r90 _ (by decide),h.second]
  · intro g hg;rw [r94,r90 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleBranch
