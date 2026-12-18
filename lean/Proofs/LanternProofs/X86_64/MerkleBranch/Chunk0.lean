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
theorem chunk0 (he : Entry m a) (ha : admitted e m a) (src : Source e a cur)
    (h : Compare e a z s cur 197 0) :
    ∃ t, Compare e a z t cur 210 1 ∧ Segment e s t [entry e 197 i197,entry e 200 i200,entry e 204 i204,entry e 207 i207]
      [rd (cur+0) 8,rd (a.root+0) 8] := by
  let s197 := s
  have h197 := h.ready
  have ptr197 : s197.regs.get .r15 = addr (cur+0) := by
    rw [h.node];rfl
  generalize st197 : step i197 s197 = s200
  obtain ⟨pc197,l197,fp197,df197,m197,x197,r197⟩ := exec197 h197.live st197.symm
  have p197 := single ha h197 i197 rfl (by decide) (by decide) st197.symm (xs := [rd (cur+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i197,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr197)
  have h200 : Ready e a s200 200 := h197.move pc197 l197 fp197 df197 m197 .rdx r197 ((r197 _ (by decide)).trans h197.slot)
  have val197 : s200.regs.get .rdx = chunk z cur 0 := by
    have fit : Fits (cur+0) 8 := by have := src.fit ha;unfold Fits at *;omega
    rw [x197,ptr197,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  have ptr200 : s200.regs.get .r13 = addr (a.root+0) := by
    rw [r197 _ (by decide),h.root];rfl
  generalize st200 : step i200 s200 = s204
  obtain ⟨pc200,l200,fp200,df200,m200,x200,r200⟩ := exec200 h200.live st200.symm
  have p200 := single ha h200 i200 rfl (by decide) (by decide) st200.symm (xs := [rd (a.root+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i200,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr200)
  have h204 : Ready e a s204 204 := h200.move pc200 l200 fp200 df200 m200 .rcx r200 ((r200 _ (by decide)).trans h200.slot)
  have val200 : s204.regs.get .rcx = chunk z a.root 0 := by
    have fit : Fits (a.root+0) 8 := by have := he.rootFit;unfold Fits at *;omega
    rw [x200,ptr200,m197,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  generalize st204 : step i204 s204 = s207
  obtain ⟨pc204,l204,fp204,df204,m204,x204,r204⟩ := exec204 h204.live st204.symm
  have p204 := single ha h204 i204 rfl (by decide) (by decide) st204.symm (xs := []) (rfl)
  have h207 : Ready e a s207 207 := h204.move pc204 l204 fp204 df204 m204 .rdx r204 ((r204 _ (by decide)).trans h204.slot)
  generalize st207 : step i207 s207 = s210
  obtain ⟨pc207,l207,fp207,df207,m207,x207,r207⟩ := exec207 h207.live st207.symm
  have p207 := single ha h207 i207 rfl (by decide) (by decide) st207.symm (xs := []) (rfl)
  have h210 : Ready e a s210 210 := h207.move pc207 l207 fp207 df207 m207 .rax r207 ((r207 _ (by decide)).trans h207.slot)
  refine ⟨_,⟨h210,?_,?_,?_,?_,?_⟩,(((p197.join p200).join p204).join p207)⟩
  · rw [m207,m204,m200,m197];exact h.mem
  · rw [r207 _ (by decide),r204 _ (by decide),r200 _ (by decide),r197 _ (by decide),h.node]
  · rw [r207 _ (by decide),r204 _ (by decide),r200 _ (by decide),r197 _ (by decide),h.root]
  · rw [r207 _ (by decide),r204 _ (by decide),r200 _ (by decide),r197 _ (by decide),h.out]
  · rw [x207,x204,r204 _ (by decide),r200 _ (by decide),r197 _ (by decide),h.acc,
      val200,r200 _ (by decide),val197]
    rfl

end Lantern.X86_64.MerkleBranch
