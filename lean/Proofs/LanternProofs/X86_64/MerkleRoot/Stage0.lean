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

theorem stage0 (ha : admitted e m a) (h : Copying e a z s x y 114 0) (src : Source e a x) :
    ∃ t, Copying e a z t x y 122 1 ∧ Segment e s t [entry e 114 i114,entry e 117 i117]
      [rd (x+0) 8,wr (low e+64) 8] ∧ Keep s t := by
  let s114 := s
  have h114 := h.ready
  have ptr : s114.regs.get .rdi = addr (x+0) := by
    rw [h.first];rfl
  generalize st114 : step i114 s114 = s117
  obtain ⟨pc114,l114,fp114,df114,m114,x114,r114⟩ := exec114 h114.live st114.symm
  have p114 := single ha h114 i114 rfl (by decide) (by decide) st114.symm (xs := [rd (x+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i114,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h117 : Ready e a s117 117 := h114.move pc114 l114 fp114 df114 m114 .rax r114 ((r114 _ (by decide)).trans h114.slot)
  have val : s117.regs.get .rax = addr (u64At z (x+0)) := by
    rw [x114,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s117.regs.get .rsp + 56 = addr (low e+64) := by
    rw [h117.slot];exact (BitVec.ofNat_add (low e+8) 56).symm
  generalize st117 : step i117 s117 = s122
  obtain ⟨pc117,l117,fp117,df117,m117,r117⟩ := exec117 h117.live st117.symm
  have p117 := single ha h117 i117 rfl (by decide) (by decide) st117.symm (xs := [wr (low e+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m117
  obtain ⟨fr,w⟩ := stored (k := 64) ha h117.frame _ (by decide) m117
  rw [m114,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h117.store pc117 l117 fp117 df117 r117 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p114.join p117,?_⟩
  · rw [r117,r114 _ (by decide),h.first]
  · rw [r117,r114 _ (by decide),h.second]
  · intro g hg;rw [r117,r114 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage1 (ha : admitted e m a) (h : Copying e a z s x y 122 1) (src : Source e a y) :
    ∃ t, Copying e a z t x y 130 2 ∧ Segment e s t [entry e 122 i122,entry e 125 i125]
      [rd (y+0) 8,wr (low e+96) 8] ∧ Keep s t := by
  let s122 := s
  have h122 := h.ready
  have ptr : s122.regs.get .rsi = addr (y+0) := by
    rw [h.second];rfl
  generalize st122 : step i122 s122 = s125
  obtain ⟨pc122,l122,fp122,df122,m122,x122,r122⟩ := exec122 h122.live st122.symm
  have p122 := single ha h122 i122 rfl (by decide) (by decide) st122.symm (xs := [rd (y+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i122,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h125 : Ready e a s125 125 := h122.move pc122 l122 fp122 df122 m122 .rax r122 ((r122 _ (by decide)).trans h122.slot)
  have val : s125.regs.get .rax = addr (u64At z (y+0)) := by
    rw [x122,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s125.regs.get .rsp + 88 = addr (low e+96) := by
    rw [h125.slot];exact (BitVec.ofNat_add (low e+8) 88).symm
  generalize st125 : step i125 s125 = s130
  obtain ⟨pc125,l125,fp125,df125,m125,r125⟩ := exec125 h125.live st125.symm
  have p125 := single ha h125 i125 rfl (by decide) (by decide) st125.symm (xs := [wr (low e+96) 8]) (by simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m125
  obtain ⟨fr,w⟩ := stored (k := 96) ha h125.frame _ (by decide) m125
  rw [m122,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h125.store pc125 l125 fp125 df125 r125 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p122.join p125,?_⟩
  · rw [r125,r122 _ (by decide),h.first]
  · rw [r125,r122 _ (by decide),h.second]
  · intro g hg;rw [r125,r122 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleRoot
