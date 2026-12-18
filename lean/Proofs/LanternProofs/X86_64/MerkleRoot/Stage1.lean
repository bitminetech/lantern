import LanternProofs.X86_64.MerkleRoot.Stage

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {x y : Nat} {z : Memory}

theorem stage2 (ha : admitted e m a) (h : Copying e a z s x y 130 2) (src : Source e a x) :
    ∃ t, Copying e a z t x y 139 3 ∧ Segment e s t [entry e 130 i130,entry e 134 i134]
      [rd (x+8) 8,wr (low e+72) 8] ∧ Keep s t := by
  let s130 := s
  have h130 := h.ready
  have ptr : s130.regs.get .rdi + 8 = addr (x+8) := by
    rw [h.first];exact (BitVec.ofNat_add x 8).symm
  generalize st130 : step i130 s130 = s134
  obtain ⟨pc130,l130,fp130,df130,m130,x130,r130⟩ := exec130 h130.live st130.symm
  have p130 := single ha h130 i130 rfl (by decide) (by decide) st130.symm (xs := [rd (x+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i130,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h134 : Ready e a s134 134 := h130.move pc130 l130 fp130 df130 m130 .rax r130 ((r130 _ (by decide)).trans h130.slot)
  have val : s134.regs.get .rax = addr (u64At z (x+8)) := by
    rw [x130,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s134.regs.get .rsp + 64 = addr (low e+72) := by
    rw [h134.slot];exact (BitVec.ofNat_add (low e+8) 64).symm
  generalize st134 : step i134 s134 = s139
  obtain ⟨pc134,l134,fp134,df134,m134,r134⟩ := exec134 h134.live st134.symm
  have p134 := single ha h134 i134 rfl (by decide) (by decide) st134.symm (xs := [wr (low e+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i134,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m134
  obtain ⟨fr,w⟩ := stored (k := 72) ha h134.frame _ (by decide) m134
  rw [m130,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h134.store pc134 l134 fp134 df134 r134 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p130.join p134,?_⟩
  · rw [r134,r130 _ (by decide),h.first]
  · rw [r134,r130 _ (by decide),h.second]
  · intro g hg;rw [r134,r130 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage3 (ha : admitted e m a) (h : Copying e a z s x y 139 3) (src : Source e a y) :
    ∃ t, Copying e a z t x y 148 4 ∧ Segment e s t [entry e 139 i139,entry e 143 i143]
      [rd (y+8) 8,wr (low e+104) 8] ∧ Keep s t := by
  let s139 := s
  have h139 := h.ready
  have ptr : s139.regs.get .rsi + 8 = addr (y+8) := by
    rw [h.second];exact (BitVec.ofNat_add y 8).symm
  generalize st139 : step i139 s139 = s143
  obtain ⟨pc139,l139,fp139,df139,m139,x139,r139⟩ := exec139 h139.live st139.symm
  have p139 := single ha h139 i139 rfl (by decide) (by decide) st139.symm (xs := [rd (y+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h143 : Ready e a s143 143 := h139.move pc139 l139 fp139 df139 m139 .rax r139 ((r139 _ (by decide)).trans h139.slot)
  have val : s143.regs.get .rax = addr (u64At z (y+8)) := by
    rw [x139,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s143.regs.get .rsp + 96 = addr (low e+104) := by
    rw [h143.slot];exact (BitVec.ofNat_add (low e+8) 96).symm
  generalize st143 : step i143 s143 = s148
  obtain ⟨pc143,l143,fp143,df143,m143,r143⟩ := exec143 h143.live st143.symm
  have p143 := single ha h143 i143 rfl (by decide) (by decide) st143.symm (xs := [wr (low e+104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m143
  obtain ⟨fr,w⟩ := stored (k := 104) ha h143.frame _ (by decide) m143
  rw [m139,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h143.store pc143 l143 fp143 df143 r143 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p139.join p143,?_⟩
  · rw [r143,r139 _ (by decide),h.first]
  · rw [r143,r139 _ (by decide),h.second]
  · intro g hg;rw [r143,r139 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleRoot
