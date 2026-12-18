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

theorem stage4 (ha : admitted e m a) (h : Copying e a z s x y 148 4) (src : Source e a x) :
    ∃ t, Copying e a z t x y 157 5 ∧ Segment e s t [entry e 148 i148,entry e 152 i152]
      [rd (x+16) 8,wr (low e+80) 8] ∧ Keep s t := by
  let s148 := s
  have h148 := h.ready
  have ptr : s148.regs.get .rdi + 16 = addr (x+16) := by
    rw [h.first];exact (BitVec.ofNat_add x 16).symm
  generalize st148 : step i148 s148 = s152
  obtain ⟨pc148,l148,fp148,df148,m148,x148,r148⟩ := exec148 h148.live st148.symm
  have p148 := single ha h148 i148 rfl (by decide) (by decide) st148.symm (xs := [rd (x+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h152 : Ready e a s152 152 := h148.move pc148 l148 fp148 df148 m148 .rax r148 ((r148 _ (by decide)).trans h148.slot)
  have val : s152.regs.get .rax = addr (u64At z (x+16)) := by
    rw [x148,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s152.regs.get .rsp + 72 = addr (low e+80) := by
    rw [h152.slot];exact (BitVec.ofNat_add (low e+8) 72).symm
  generalize st152 : step i152 s152 = s157
  obtain ⟨pc152,l152,fp152,df152,m152,r152⟩ := exec152 h152.live st152.symm
  have p152 := single ha h152 i152 rfl (by decide) (by decide) st152.symm (xs := [wr (low e+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m152
  obtain ⟨fr,w⟩ := stored (k := 80) ha h152.frame _ (by decide) m152
  rw [m148,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h152.store pc152 l152 fp152 df152 r152 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p148.join p152,?_⟩
  · rw [r152,r148 _ (by decide),h.first]
  · rw [r152,r148 _ (by decide),h.second]
  · intro g hg;rw [r152,r148 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage5 (ha : admitted e m a) (h : Copying e a z s x y 157 5) (src : Source e a y) :
    ∃ t, Copying e a z t x y 166 6 ∧ Segment e s t [entry e 157 i157,entry e 161 i161]
      [rd (y+16) 8,wr (low e+112) 8] ∧ Keep s t := by
  let s157 := s
  have h157 := h.ready
  have ptr : s157.regs.get .rsi + 16 = addr (y+16) := by
    rw [h.second];exact (BitVec.ofNat_add y 16).symm
  generalize st157 : step i157 s157 = s161
  obtain ⟨pc157,l157,fp157,df157,m157,x157,r157⟩ := exec157 h157.live st157.symm
  have p157 := single ha h157 i157 rfl (by decide) (by decide) st157.symm (xs := [rd (y+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i157,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h161 : Ready e a s161 161 := h157.move pc157 l157 fp157 df157 m157 .rax r157 ((r157 _ (by decide)).trans h157.slot)
  have val : s161.regs.get .rax = addr (u64At z (y+16)) := by
    rw [x157,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s161.regs.get .rsp + 104 = addr (low e+112) := by
    rw [h161.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  generalize st161 : step i161 s161 = s166
  obtain ⟨pc161,l161,fp161,df161,m161,r161⟩ := exec161 h161.live st161.symm
  have p161 := single ha h161 i161 rfl (by decide) (by decide) st161.symm (xs := [wr (low e+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i161,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m161
  obtain ⟨fr,w⟩ := stored (k := 112) ha h161.frame _ (by decide) m161
  rw [m157,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h161.store pc161 l161 fp161 df161 r161 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p157.join p161,?_⟩
  · rw [r161,r157 _ (by decide),h.first]
  · rw [r161,r157 _ (by decide),h.second]
  · intro g hg;rw [r161,r157 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleRoot
