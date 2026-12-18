import LanternProofs.X86_64.MerkleBranch.Compare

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

variable {cur : Nat} {z : Memory}
theorem chunk2 (he : Entry m a) (ha : admitted e m a) (src : Source e a cur)
    (h : Compare e a z s cur 224 2) :
    ∃ t, Compare e a z t cur 238 3 ∧ Segment e s t [entry e 224 i224,entry e 228 i228,entry e 232 i232,entry e 235 i235]
      [rd (cur+16) 8,rd (a.root+16) 8] := by
  let s224 := s
  have h224 := h.ready
  have ptr224 : s224.regs.get .r15 + 16 = addr (cur+16) := by
    rw [h.node];exact (BitVec.ofNat_add cur 16).symm
  generalize st224 : step i224 s224 = s228
  obtain ⟨pc224,l224,fp224,df224,m224,x224,r224⟩ := exec224 h224.live st224.symm
  have p224 := single ha h224 i224 rfl (by decide) (by decide) st224.symm (xs := [rd (cur+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i224,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr224)
  have h228 : Ready e a s228 228 := h224.move pc224 l224 fp224 df224 m224 .rdx r224 ((r224 _ (by decide)).trans h224.slot)
  have val224 : s228.regs.get .rdx = chunk z cur 16 := by
    have fit : Fits (cur+16) 8 := by have := src.fit ha;unfold Fits at *;omega
    rw [x224,ptr224,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  have ptr228 : s228.regs.get .r13 + 16 = addr (a.root+16) := by
    rw [r224 _ (by decide),h.root];exact (BitVec.ofNat_add a.root 16).symm
  generalize st228 : step i228 s228 = s232
  obtain ⟨pc228,l228,fp228,df228,m228,x228,r228⟩ := exec228 h228.live st228.symm
  have p228 := single ha h228 i228 rfl (by decide) (by decide) st228.symm (xs := [rd (a.root+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i228,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr228)
  have h232 : Ready e a s232 232 := h228.move pc228 l228 fp228 df228 m228 .rcx r228 ((r228 _ (by decide)).trans h228.slot)
  have val228 : s232.regs.get .rcx = chunk z a.root 16 := by
    have fit : Fits (a.root+16) 8 := by have := he.rootFit;unfold Fits at *;omega
    rw [x228,ptr228,m224,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  generalize st232 : step i232 s232 = s235
  obtain ⟨pc232,l232,fp232,df232,m232,x232,r232⟩ := exec232 h232.live st232.symm
  have p232 := single ha h232 i232 rfl (by decide) (by decide) st232.symm (xs := []) (rfl)
  have h235 : Ready e a s235 235 := h232.move pc232 l232 fp232 df232 m232 .rdx r232 ((r232 _ (by decide)).trans h232.slot)
  generalize st235 : step i235 s235 = s238
  obtain ⟨pc235,l235,fp235,df235,m235,x235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by decide) (by decide) st235.symm (xs := []) (rfl)
  have h238 : Ready e a s238 238 := h235.move pc235 l235 fp235 df235 m235 .rax r235 ((r235 _ (by decide)).trans h235.slot)
  refine ⟨_,⟨h238,?_,?_,?_,?_,?_⟩,(((p224.join p228).join p232).join p235)⟩
  · rw [m235,m232,m228,m224];exact h.mem
  · rw [r235 _ (by decide),r232 _ (by decide),r228 _ (by decide),r224 _ (by decide),h.node]
  · rw [r235 _ (by decide),r232 _ (by decide),r228 _ (by decide),r224 _ (by decide),h.root]
  · rw [r235 _ (by decide),r232 _ (by decide),r228 _ (by decide),r224 _ (by decide),h.out]
  · rw [x235,x232,r232 _ (by decide),r228 _ (by decide),r224 _ (by decide),h.acc,
      val228,r228 _ (by decide),val224]
    rfl

end Lantern.X86_64.MerkleBranch
