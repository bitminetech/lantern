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
theorem chunk1 (he : Entry m a) (ha : admitted e m a) (src : Source e a cur)
    (h : Compare e a z s cur 210 1) :
    ∃ t, Compare e a z t cur 224 2 ∧ Segment e s t [entry e 210 i210,entry e 214 i214,entry e 218 i218,entry e 221 i221]
      [rd (cur+8) 8,rd (a.root+8) 8] := by
  let s210 := s
  have h210 := h.ready
  have ptr210 : s210.regs.get .r15 + 8 = addr (cur+8) := by
    rw [h.node];exact (BitVec.ofNat_add cur 8).symm
  generalize st210 : step i210 s210 = s214
  obtain ⟨pc210,l210,fp210,df210,m210,x210,r210⟩ := exec210 h210.live st210.symm
  have p210 := single ha h210 i210 rfl (by decide) (by decide) st210.symm (xs := [rd (cur+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i210,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr210)
  have h214 : Ready e a s214 214 := h210.move pc210 l210 fp210 df210 m210 .rdx r210 ((r210 _ (by decide)).trans h210.slot)
  have val210 : s214.regs.get .rdx = chunk z cur 8 := by
    have fit : Fits (cur+8) 8 := by have := src.fit ha;unfold Fits at *;omega
    rw [x210,ptr210,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  have ptr214 : s214.regs.get .r13 + 8 = addr (a.root+8) := by
    rw [r210 _ (by decide),h.root];exact (BitVec.ofNat_add a.root 8).symm
  generalize st214 : step i214 s214 = s218
  obtain ⟨pc214,l214,fp214,df214,m214,x214,r214⟩ := exec214 h214.live st214.symm
  have p214 := single ha h214 i214 rfl (by decide) (by decide) st214.symm (xs := [rd (a.root+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i214,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr214)
  have h218 : Ready e a s218 218 := h214.move pc214 l214 fp214 df214 m214 .rcx r214 ((r214 _ (by decide)).trans h214.slot)
  have val214 : s218.regs.get .rcx = chunk z a.root 8 := by
    have fit : Fits (a.root+8) 8 := by have := he.rootFit;unfold Fits at *;omega
    rw [x214,ptr214,m210,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  generalize st218 : step i218 s218 = s221
  obtain ⟨pc218,l218,fp218,df218,m218,x218,r218⟩ := exec218 h218.live st218.symm
  have p218 := single ha h218 i218 rfl (by decide) (by decide) st218.symm (xs := []) (rfl)
  have h221 : Ready e a s221 221 := h218.move pc218 l218 fp218 df218 m218 .rdx r218 ((r218 _ (by decide)).trans h218.slot)
  generalize st221 : step i221 s221 = s224
  obtain ⟨pc221,l221,fp221,df221,m221,x221,r221⟩ := exec221 h221.live st221.symm
  have p221 := single ha h221 i221 rfl (by decide) (by decide) st221.symm (xs := []) (rfl)
  have h224 : Ready e a s224 224 := h221.move pc221 l221 fp221 df221 m221 .rax r221 ((r221 _ (by decide)).trans h221.slot)
  refine ⟨_,⟨h224,?_,?_,?_,?_,?_⟩,(((p210.join p214).join p218).join p221)⟩
  · rw [m221,m218,m214,m210];exact h.mem
  · rw [r221 _ (by decide),r218 _ (by decide),r214 _ (by decide),r210 _ (by decide),h.node]
  · rw [r221 _ (by decide),r218 _ (by decide),r214 _ (by decide),r210 _ (by decide),h.root]
  · rw [r221 _ (by decide),r218 _ (by decide),r214 _ (by decide),r210 _ (by decide),h.out]
  · rw [x221,x218,r218 _ (by decide),r214 _ (by decide),r210 _ (by decide),h.acc,
      val214,r214 _ (by decide),val210]
    rfl

end Lantern.X86_64.MerkleBranch
