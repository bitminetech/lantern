import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Range
import LanternProofs.X86_64.ComputeCommittee.Scalar4
import LanternProofs.X86_64.ComputeCommittee.Scalar5

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




def sizeLog (e : Env) := [entry e 105 i105,entry e 108 i108,entry e 111 i111,entry e 119 i119,entry e 122 i122]
theorem space (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 105) (v : Valid m a)
    (first : s.regs.get .r12 = addr (start m a)) (last : s.regs.get .r13 = addr (stop m a)) :
    ∃ t, Base e m a t (if 24+8*width m a ≤ a.outBytes then 124 else 234) ∧
      Segment e s t (sizeLog e) [rd a.out 8] ∧ t.regs.get .r12 = addr (start m a) ∧
      t.regs.get .r13 = addr (stop m a) ∧ t.regs.get .rax = addr (width m a) := by
  let s105 := s
  have h105 : Ready e a s105 105 := h.toReady
  generalize st105 : X86.step i105 s105 = s108
  obtain ⟨pc105,l105,fp105,df105,m105,x105,r105⟩ := exec105 h105.live st105.symm
  have p105 := single ha h105 i105 rfl (by decide) (by decide) st105.symm (xs := []) (rfl)
  have h108 : Ready e a s108 108 := h105.move pc105 l105 fp105 df105 m105 .rax r105 ((r105 _ (by decide)).trans h105.slot)
  generalize st108 : X86.step i108 s108 = s111
  obtain ⟨pc108,l108,fp108,df108,m108,x108,r108⟩ := exec108 h108.live st108.symm
  have p108 := single ha h108 i108 rfl (by decide) (by decide) st108.symm (xs := []) (rfl)
  have h111 : Ready e a s111 111 := h108.move pc108 l108 fp108 df108 m108 .rax r108 ((r108 _ (by decide)).trans h108.slot)
  generalize st111 : X86.step i111 s111 = s119
  obtain ⟨pc111,l111,fp111,df111,m111,x111,r111⟩ := exec111 h111.live st111.symm
  have p111 := single ha h111 i111 rfl (by decide) (by decide) st111.symm (xs := []) (rfl)
  have h119 : Ready e a s119 119 := h111.move pc111 l111 fp111 df111 m111 .rdx r111 ((r111 _ (by decide)).trans h111.slot)
  have fit : Fits a.out 8 := by
    have := he.outFit
    have := he.outHeader
    unfold Fits at *;omega
  have rd' (q) (hq : Within a.out 8 q) : Readable a q := .inr (.inr (.inr (.inr (.inr hq))))
  have ptr : s119.regs.get .r9 = addr a.out := by rw [r111 _ (by decide),r108 _ (by decide),r105 _ (by decide)];exact h.out
  generalize st119 : X86.step i119 s119 = s122
  obtain ⟨pc119,l119,fp119,df119,m119,cf119,r119⟩ := exec119 h119.live st119.symm
  have p119 := single ha h119 i119 rfl (by decide) (by decide) st119.symm (xs := [rd a.out 8]) (by simp [accessOf,dataAccesses,operandAccess,i119,Ea.addr,Ea.offset,ptr,rd,Size.bytes])
  have h122 : Ready e a s122 122 := h119.store pc119 l119 fp119 df119 r119 (by unfold Frame;rw [m119];exact h119.frame) rfl
  have val : (s119.mem.readSize .q (s119.regs.get .r9)).toNat = a.outBytes := by
    rw [ptr,m111,m108,m105,readSize_q_u64At _ _ _ (fun _ => rfl) fit,h.original.input ha fit rd',he.outSize]
  have len : s111.regs.get .rax = addr (width m a) := by
    rw [x108,x105,r105 _ (by decide),show s105.regs.get .r12 = _ from first,show s105.regs.get .r13 = _ from last,widthEq]
  have want : (s119.regs.get .rdx).toNat = 24+8*width m a := by
    have := requiredFits he v
    rw [x111,len,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
      show (8 : Val).toNat = 8 from rfl,show (24 : Val).toNat = 24 from rfl]
    omega
  obtain ⟨t,ht,p122,mt,rt⟩ := branch122 ha h122 (24+8*width m a ≤ a.outBytes) (by
    simp [Cc.eval,cf119,val,want])
  have mm : t.mem = s.mem := by rw [mt,m119,m111,m108,m105]
  have same (k) (u : k ≠ GPR.rax) (w : k ≠ GPR.rdx) : t.regs.get k = s.regs.get k := by
    rw [rt,r119,r111 _ w,r108 _ u,r105 _ u]
  refine ⟨_,h.carry ht mm ?_,((((p105.join p108).join p111).join p119).join p122),(same _ (by decide) (by decide)).trans first,
    (same _ (by decide) (by decide)).trans last,?_⟩
  · rintro k (rfl|rfl|rfl|rfl) <;> exact same _ (by decide) (by decide)
  · rw [rt,r119,r111 _ (by decide),len]

end Lantern.X86_64.ComputeCommittee
