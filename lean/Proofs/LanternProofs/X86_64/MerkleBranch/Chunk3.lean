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
theorem chunk3 (he : Entry m a) (ha : admitted e m a) (src : Source e a cur)
    (h : Compare e a z s cur 238 3) :
    ∃ t, Compare e a z t cur 252 4 ∧ Segment e s t [entry e 238 i238,entry e 242 i242,entry e 246 i246,entry e 249 i249]
      [rd (cur+24) 8,rd (a.root+24) 8] ∧ t.flags.zf = (t.regs.get .rax == 0) := by
  let s238 := s
  have h238 := h.ready
  have ptr238 : s238.regs.get .r15 + 24 = addr (cur+24) := by
    rw [h.node];exact (BitVec.ofNat_add cur 24).symm
  generalize st238 : step i238 s238 = s242
  obtain ⟨pc238,l238,fp238,df238,m238,x238,r238⟩ := exec238 h238.live st238.symm
  have p238 := single ha h238 i238 rfl (by decide) (by decide) st238.symm (xs := [rd (cur+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i238,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr238)
  have h242 : Ready e a s242 242 := h238.move pc238 l238 fp238 df238 m238 .rdx r238 ((r238 _ (by decide)).trans h238.slot)
  have val238 : s242.regs.get .rdx = chunk z cur 24 := by
    have fit : Fits (cur+24) 8 := by have := src.fit ha;unfold Fits at *;omega
    rw [x238,ptr238,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  have ptr242 : s242.regs.get .r13 + 24 = addr (a.root+24) := by
    rw [r238 _ (by decide),h.root];exact (BitVec.ofNat_add a.root 24).symm
  generalize st242 : step i242 s242 = s246
  obtain ⟨pc242,l242,fp242,df242,m242,x242,r242⟩ := exec242 h242.live st242.symm
  have p242 := single ha h242 i242 rfl (by decide) (by decide) st242.symm (xs := [rd (a.root+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i242,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr242)
  have h246 : Ready e a s246 246 := h242.move pc242 l242 fp242 df242 m242 .rcx r242 ((r242 _ (by decide)).trans h242.slot)
  have val242 : s246.regs.get .rcx = chunk z a.root 24 := by
    have fit : Fits (a.root+24) 8 := by have := he.rootFit;unfold Fits at *;omega
    rw [x242,ptr242,m238,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,h.mem];rfl
  generalize st246 : step i246 s246 = s249
  obtain ⟨pc246,l246,fp246,df246,m246,x246,r246⟩ := exec246 h246.live st246.symm
  have p246 := single ha h246 i246 rfl (by decide) (by decide) st246.symm (xs := []) (rfl)
  have h249 : Ready e a s249 249 := h246.move pc246 l246 fp246 df246 m246 .rdx r246 ((r246 _ (by decide)).trans h246.slot)
  generalize st249 : step i249 s249 = s252
  obtain ⟨pc249,l249,fp249,df249,m249,zf249,x249,r249⟩ := exec249 h249.live st249.symm
  have p249 := single ha h249 i249 rfl (by decide) (by decide) st249.symm (xs := []) (rfl)
  have h252 : Ready e a s252 252 := h249.move pc249 l249 fp249 df249 m249 .rax r249 ((r249 _ (by decide)).trans h249.slot)
  refine ⟨_,⟨h252,?_,?_,?_,?_,?_⟩,(((p238.join p242).join p246).join p249),by rw [zf249,x249]⟩
  · rw [m249,m246,m242,m238];exact h.mem
  · rw [r249 _ (by decide),r246 _ (by decide),r242 _ (by decide),r238 _ (by decide),h.node]
  · rw [r249 _ (by decide),r246 _ (by decide),r242 _ (by decide),r238 _ (by decide),h.root]
  · rw [r249 _ (by decide),r246 _ (by decide),r242 _ (by decide),r238 _ (by decide),h.out]
  · rw [x249,x246,r246 _ (by decide),r242 _ (by decide),r238 _ (by decide),h.acc,
      val242,r242 _ (by decide),val238]
    rfl

end Lantern.X86_64.MerkleBranch
