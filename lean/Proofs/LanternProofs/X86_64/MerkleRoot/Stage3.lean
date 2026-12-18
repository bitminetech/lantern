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

theorem stage6 (ha : admitted e m a) (h : Copying e a z s x y 166 6) (src : Source e a x) :
    ∃ t, Copying e a z t x y 175 7 ∧ Segment e s t [entry e 166 i166,entry e 170 i170]
      [rd (x+24) 8,wr (low e+88) 8] ∧ Keep s t := by
  let s166 := s
  have h166 := h.ready
  have ptr : s166.regs.get .rdi + 24 = addr (x+24) := by
    rw [h.first];exact (BitVec.ofNat_add x 24).symm
  generalize st166 : step i166 s166 = s170
  obtain ⟨pc166,l166,fp166,df166,m166,x166,r166⟩ := exec166 h166.live st166.symm
  have p166 := single ha h166 i166 rfl (by decide) (by decide) st166.symm (xs := [rd (x+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i166,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h170 : Ready e a s170 170 := h166.move pc166 l166 fp166 df166 m166 .rax r166 ((r166 _ (by decide)).trans h166.slot)
  have val : s170.regs.get .rax = addr (u64At z (x+24)) := by
    rw [x166,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s170.regs.get .rsp + 80 = addr (low e+88) := by
    rw [h170.slot];exact (BitVec.ofNat_add (low e+8) 80).symm
  generalize st170 : step i170 s170 = s175
  obtain ⟨pc170,l170,fp170,df170,m170,r170⟩ := exec170 h170.live st170.symm
  have p170 := single ha h170 i170 rfl (by decide) (by decide) st170.symm (xs := [wr (low e+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i170,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m170
  obtain ⟨fr,w⟩ := stored (k := 88) ha h170.frame _ (by decide) m170
  rw [m166,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h170.store pc170 l170 fp170 df170 r170 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p166.join p170,?_⟩
  · rw [r170,r166 _ (by decide),h.first]
  · rw [r170,r166 _ (by decide),h.second]
  · intro g hg;rw [r170,r166 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage7 (ha : admitted e m a) (h : Copying e a z s x y 175 7) (src : Source e a y) :
    ∃ t, Copying e a z t x y 184 8 ∧ Segment e s t [entry e 175 i175,entry e 179 i179]
      [rd (y+24) 8,wr (low e+120) 8] ∧ Keep s t := by
  let s175 := s
  have h175 := h.ready
  have ptr : s175.regs.get .rsi + 24 = addr (y+24) := by
    rw [h.second];exact (BitVec.ofNat_add y 24).symm
  generalize st175 : step i175 s175 = s179
  obtain ⟨pc175,l175,fp175,df175,m175,x175,r175⟩ := exec175 h175.live st175.symm
  have p175 := single ha h175 i175 rfl (by decide) (by decide) st175.symm (xs := [rd (y+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i175,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h179 : Ready e a s179 179 := h175.move pc175 l175 fp175 df175 m175 .rax r175 ((r175 _ (by decide)).trans h175.slot)
  have val : s179.regs.get .rax = addr (u64At z (y+24)) := by
    rw [x175,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s179.regs.get .rsp + 112 = addr (low e+120) := by
    rw [h179.slot];exact (BitVec.ofNat_add (low e+8) 112).symm
  generalize st179 : step i179 s179 = s184
  obtain ⟨pc179,l179,fp179,df179,m179,r179⟩ := exec179 h179.live st179.symm
  have p179 := single ha h179 i179 rfl (by decide) (by decide) st179.symm (xs := [wr (low e+120) 8]) (by simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m179
  obtain ⟨fr,w⟩ := stored (k := 120) ha h179.frame _ (by decide) m179
  rw [m175,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h179.store pc179 l179 fp179 df179 r179 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p175.join p179,?_⟩
  · rw [r179,r175 _ (by decide),h.first]
  · rw [r179,r175 _ (by decide),h.second]
  · intro g hg;rw [r179,r175 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleRoot
