import LanternProofs.X86_64.MerkleRoot.Exit
import LanternProofs.X86_64.MerkleRoot.Advance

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

variable {idx : Nat} {v : Reference.MerkleRoot.Root}
def outputLog (e : Env) := decision e ++ [entry e 253 i253,entry e 256 i256,entry e 259 i259,entry e 263 i263,entry e 267 i267,entry e 271 i271,entry e 275 i275,entry e 279 i279,entry e 283 i283]
def outputAcc (e : Env) (a : Args) := [rd (low e+136) 8,wr (a.out+0) 8,
    rd (low e+144) 8,wr (a.out+8) 8,
    rd (low e+152) 8,wr (a.out+16) 8,
    rd (low e+160) 8,wr (a.out+24) 8]

open Lantern.Reference.ForkDataRoot (Wrote)
theorem wordOut {m' : Memory} (he : Entry m a) (ha : admitted e m a)
    (h : Frame e a s) (hi : i+8 ≤ 32)
    (w : t.mem = s.mem.writeSize .q (addr (a.out+i)) (addr (u64At m' k))) :
    Frame e a t ∧ Wrote s.mem.read t.mem.read (a.out+i) 8 (u64At m' k) ∧
      (∀ q, localArea e q → t.mem.read q = s.mem.read q) := by
  have fit : Fits (a.out+i) 8 := by have := he.outFit;unfold Fits at *;omega
  have eq (q) (nw : ¬Within (a.out+i) 8 q) : t.mem.read q = s.mem.read q := by
    rw [w];exact writeSize_q_unchanged _ _ _ fit _ nw
  have same (q) (nw : ¬Writable a q) := eq q (by unfold Writable Within at *;omega)
  refine ⟨fun q nw ns => (same q nw).trans (h q nw ns),⟨?_,eq⟩,
    fun q sk => same q (ha.2.1.stackApart q (inStack ha sk)).2.2⟩
  rw [w]
  exact (readLE_write8 _ _ _ fit).trans (Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _))

theorem output (he : Entry m a) (ha : admitted e m a) (h : Resume e m a s p idx 0 v)
    (range : a.branch ≤ p ∧ p + 32*0 = a.branch + 32*a.count) :
    ∃ t, Ready e a t 285 ∧ Segment e s t (outputLog e) (outputAcc e a) ∧
      Saved e t.mem.read ∧ t.regs.get .rax = 0 ∧ rootAt t.mem.read a.out = combine m a p idx 0 v := by
  obtain ⟨s253,h253,path,mem,dst,regs⟩ := decideNext he ha h range
  change Ready e a s253 253 at h253
  have src253 := dst
  have out253 := (regs .r14 (by decide)).trans h.out
  have eq253 (q) (_hq : localArea e q) : s253.mem.read q = s.mem.read q := by rw [mem]
  have ptr253 : s253.regs.get .r15 = addr (low e+136) := by
    rw [src253]
  generalize st253 : step i253 s253 = s256
  obtain ⟨pc253,l253,fp253,df253,m253,x253,r253⟩ := exec253 h253.live st253.symm
  have p253 := single ha h253 i253 rfl (by decide) (by decide) st253.symm (xs := [rd (low e+136) 8]) (by simp [accessOf,dataAccesses,operandAccess,i253,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr253)
  have h256 : Ready e a s256 256 := h253.move pc253 l253 fp253 df253 m253 .rdx r253 ((r253 _ (by decide)).trans h253.slot)
  have val253 : s256.regs.get .rdx = addr (u64At s.mem.read (low e+136)) := by
    have fit := lowFit ha (i := 136) (n := 8) (by decide)
    rw [x253,ptr253,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit]
    exact congrArg addr (wordEq fit fun q hq => eq253 q (localByte ha (by decide) hq))
  have ptr256 : s256.regs.get .r14 = addr (a.out+0) := by
    rw [r253 _ (by decide),out253];rfl
  generalize st256 : step i256 s256 = s259
  obtain ⟨pc256,l256,fp256,df256,m256,r256⟩ := exec256 h256.live st256.symm
  have p256 := single ha h256 i256 rfl (by decide) (by decide) st256.symm (xs := [wr (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i256,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr256)
  rw [ptr256,val253] at m256
  obtain ⟨fr256,w256,same256⟩ := wordOut (i := 0) he ha h256.frame (by decide) m256
  have h259 : Ready e a s259 259 := h256.store pc256 l256 fp256 df256 r256 fr256 rfl
  rw [m253] at w256 same256
  have eq259 (q) (hq : localArea e q) := (same256 q hq).trans (eq253 q hq)
  have src259 : s259.regs.get .r15 = addr (low e+136) := by rw [r256,r253 _ (by decide),src253]
  have out259 : s259.regs.get .r14 = addr a.out := by rw [r256,r253 _ (by decide),out253]
  have ptr259 : s259.regs.get .r15 + 8 = addr (low e+144) := by
    rw [src259];exact (BitVec.ofNat_add (low e+136) 8).symm
  generalize st259 : step i259 s259 = s263
  obtain ⟨pc259,l259,fp259,df259,m259,x259,r259⟩ := exec259 h259.live st259.symm
  have p259 := single ha h259 i259 rfl (by decide) (by decide) st259.symm (xs := [rd (low e+144) 8]) (by simp [accessOf,dataAccesses,operandAccess,i259,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr259)
  have h263 : Ready e a s263 263 := h259.move pc259 l259 fp259 df259 m259 .rdx r259 ((r259 _ (by decide)).trans h259.slot)
  have val259 : s263.regs.get .rdx = addr (u64At s.mem.read (low e+144)) := by
    have fit := lowFit ha (i := 144) (n := 8) (by decide)
    rw [x259,ptr259,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit]
    exact congrArg addr (wordEq fit fun q hq => eq259 q (localByte ha (by decide) hq))
  have ptr263 : s263.regs.get .r14 + 8 = addr (a.out+8) := by
    rw [r259 _ (by decide),out259];exact (BitVec.ofNat_add a.out 8).symm
  generalize st263 : step i263 s263 = s267
  obtain ⟨pc263,l263,fp263,df263,m263,r263⟩ := exec263 h263.live st263.symm
  have p263 := single ha h263 i263 rfl (by decide) (by decide) st263.symm (xs := [wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i263,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr263)
  rw [ptr263,val259] at m263
  obtain ⟨fr263,w263,same263⟩ := wordOut (i := 8) he ha h263.frame (by decide) m263
  have h267 : Ready e a s267 267 := h263.store pc263 l263 fp263 df263 r263 fr263 rfl
  rw [m259] at w263 same263
  have eq267 (q) (hq : localArea e q) := (same263 q hq).trans (eq259 q hq)
  have src267 : s267.regs.get .r15 = addr (low e+136) := by rw [r263,r259 _ (by decide),src259]
  have out267 : s267.regs.get .r14 = addr a.out := by rw [r263,r259 _ (by decide),out259]
  have ptr267 : s267.regs.get .r15 + 16 = addr (low e+152) := by
    rw [src267];exact (BitVec.ofNat_add (low e+136) 16).symm
  generalize st267 : step i267 s267 = s271
  obtain ⟨pc267,l267,fp267,df267,m267,x267,r267⟩ := exec267 h267.live st267.symm
  have p267 := single ha h267 i267 rfl (by decide) (by decide) st267.symm (xs := [rd (low e+152) 8]) (by simp [accessOf,dataAccesses,operandAccess,i267,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr267)
  have h271 : Ready e a s271 271 := h267.move pc267 l267 fp267 df267 m267 .rdx r267 ((r267 _ (by decide)).trans h267.slot)
  have val267 : s271.regs.get .rdx = addr (u64At s.mem.read (low e+152)) := by
    have fit := lowFit ha (i := 152) (n := 8) (by decide)
    rw [x267,ptr267,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit]
    exact congrArg addr (wordEq fit fun q hq => eq267 q (localByte ha (by decide) hq))
  have ptr271 : s271.regs.get .r14 + 16 = addr (a.out+16) := by
    rw [r267 _ (by decide),out267];exact (BitVec.ofNat_add a.out 16).symm
  generalize st271 : step i271 s271 = s275
  obtain ⟨pc271,l271,fp271,df271,m271,r271⟩ := exec271 h271.live st271.symm
  have p271 := single ha h271 i271 rfl (by decide) (by decide) st271.symm (xs := [wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i271,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr271)
  rw [ptr271,val267] at m271
  obtain ⟨fr271,w271,same271⟩ := wordOut (i := 16) he ha h271.frame (by decide) m271
  have h275 : Ready e a s275 275 := h271.store pc271 l271 fp271 df271 r271 fr271 rfl
  rw [m267] at w271 same271
  have eq275 (q) (hq : localArea e q) := (same271 q hq).trans (eq267 q hq)
  have src275 : s275.regs.get .r15 = addr (low e+136) := by rw [r271,r267 _ (by decide),src267]
  have out275 : s275.regs.get .r14 = addr a.out := by rw [r271,r267 _ (by decide),out267]
  have ptr275 : s275.regs.get .r15 + 24 = addr (low e+160) := by
    rw [src275];exact (BitVec.ofNat_add (low e+136) 24).symm
  generalize st275 : step i275 s275 = s279
  obtain ⟨pc275,l275,fp275,df275,m275,x275,r275⟩ := exec275 h275.live st275.symm
  have p275 := single ha h275 i275 rfl (by decide) (by decide) st275.symm (xs := [rd (low e+160) 8]) (by simp [accessOf,dataAccesses,operandAccess,i275,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr275)
  have h279 : Ready e a s279 279 := h275.move pc275 l275 fp275 df275 m275 .rdx r275 ((r275 _ (by decide)).trans h275.slot)
  have val275 : s279.regs.get .rdx = addr (u64At s.mem.read (low e+160)) := by
    have fit := lowFit ha (i := 160) (n := 8) (by decide)
    rw [x275,ptr275,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit]
    exact congrArg addr (wordEq fit fun q hq => eq275 q (localByte ha (by decide) hq))
  have ptr279 : s279.regs.get .r14 + 24 = addr (a.out+24) := by
    rw [r275 _ (by decide),out275];exact (BitVec.ofNat_add a.out 24).symm
  generalize st279 : step i279 s279 = s283
  obtain ⟨pc279,l279,fp279,df279,m279,r279⟩ := exec279 h279.live st279.symm
  have p279 := single ha h279 i279 rfl (by decide) (by decide) st279.symm (xs := [wr (a.out+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i279,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr279)
  rw [ptr279,val275] at m279
  obtain ⟨fr279,w279,same279⟩ := wordOut (i := 24) he ha h279.frame (by decide) m279
  have h283 : Ready e a s283 283 := h279.store pc279 l279 fp279 df279 r279 fr279 rfl
  rw [m275] at w279 same279
  have eq283 (q) (hq : localArea e q) := (same279 q hq).trans (eq275 q hq)
  generalize st283 : step i283 s283 = s285
  obtain ⟨pc283,l283,fp283,df283,m283,x283,r283⟩ := exec283 h283.live st283.symm
  have p283 := single ha h283 i283 rfl (by decide) (by decide) st283.symm (xs := []) (rfl)
  have h285 : Ready e a s285 285 := h283.move pc283 l283 fp283 df283 m283 .rax r283 ((r283 _ (by decide)).trans h283.slot)
  have w := four he.outFit w256 w263 w271 w279
  refine ⟨_,h285,path.join ((((((((p253.join p256).join p259).join p263).join p267).join p271).join p275).join p279).join p283),?_,x283,?_⟩
  · rw [m283]
    exact h.saved.keep ha (fun q hq => eq283 q (localByte ha (by decide) hq))
  · rw [m283]
    exact (sameRoot _ _ _ _ w.first w.second w.third w.fourth).trans h.digest

end Lantern.X86_64.MerkleRoot
