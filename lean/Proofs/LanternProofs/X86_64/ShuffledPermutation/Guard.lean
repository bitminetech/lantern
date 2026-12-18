import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Read
import LanternProofs.X86_64.ShuffledPermutation.Scalar2
import LanternProofs.X86_64.ShuffledPermutation.Scalar3
import LanternProofs.X86_64.ShuffledPermutation.Scalar4

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




def countLog (e : Env) := [entry e 44 i44,entry e 51 i51,entry e 55 i55]
theorem countBuckets (ha : admitted e m a) (h : Base e m a s 44 n) (lim : n ≤ 2^40) :
    ∃ t, Base e m a t 59 n ∧ Segment e s t (countLog e) [wr (low e+8) 8] ∧
      u64At t.mem.read (low e+8) = buckets n ∧ t.regs.get .rax = addr (buckets n) := by
  let s44 := s
  have h44 : Ready e a s44 44 := h.toReady
  generalize st44 : X86.step i44 s44 = s51
  obtain ⟨pc44,l44,fp44,df44,m44,x44,r44⟩ := exec44 h44.live st44.symm
  have p44 := single ha h44 i44 rfl (by decide) (by decide) st44.symm (xs := []) (rfl)
  have h51 : Ready e a s51 51 := h44.move pc44 l44 fp44 df44 m44 .rax r44 ((r44 _ (by decide)).trans h44.slot)
  generalize st51 : X86.step i51 s51 = s55
  obtain ⟨pc51,l51,fp51,df51,m51,x51,r51⟩ := exec51 h51.live st51.symm
  have p51 := single ha h51 i51 rfl (by decide) (by decide) st51.symm (xs := []) (rfl)
  have h55 : Ready e a s55 55 := h51.move pc51 l51 fp51 df51 m51 .rax r51 ((r51 _ (by decide)).trans h51.slot)

  have val : s55.regs.get .rax = addr (buckets n) := by
    rw [x51,x44,h.count]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,buckets,show (255 : Val).toNat = 255 from rfl];omega
  have ptr : s55.regs.get .rsp = addr (low e+8) := h55.slot
  generalize st55 : X86.step i55 s55 = s59
  obtain ⟨pc55,l55,fp55,df55,m55,r55⟩ := exec55 h55.live st55.symm
  have p55 := single ha h55 i55 rfl (by decide) (by decide) st55.symm (xs := [wr (low e+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i55,Ea.addr,Ea.offset,ptr,wr,Size.bytes])

  rw [ptr,val] at m55
  obtain ⟨fr,w⟩ := stored (k := 8) ha h55.frame _ (by decide) m55
  have h59 : Ready e a s59 59 := h55.store pc55 l55 fp55 df55 r55 fr rfl
  have same (q) (hq : ¬Within (low e+8) 8 q) : s59.mem.read q = s.mem.read q := by
    rw [w.frame q hq,m51,m44]
  have keep (g) (ng : g ≠ GPR.rax) : s59.regs.get g = s.regs.get g := by
    rw [r55,r51 g ng,r44 g ng]
  refine ⟨_,⟨h59,h.saved.keep ha ?_,?_,(keep _ (by decide)).trans h.count,(keep _ (by decide)).trans h.seed,
    (keep _ (by decide)).trans h.work,(keep _ (by decide)).trans h.out⟩,(p44.join p51).join p55,?_,by rw [r55,val]⟩
  · intro q hq;exact same q (by unfold Within at *;omega)
  · intro q ns;exact (same q (fun z => ns (localByte ha (by decide : 8+8 ≤ 176) z))).trans (h.original q ns)
  · exact w.value.trans (Nat.mod_eq_of_lt (by unfold buckets;omega))

def checkWorkLog (e : Env) := [entry e 59 i59,entry e 63 i63,entry e 67 i67,entry e 71 i71]
theorem checkWork (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 59 n)
    (lim : n ≤ 2^40) (bc : s.regs.get .rax = addr (buckets n)) :
    ∃ t, Base e m a t (if 8+32*buckets n ≤ a.workBytes then 77 else 428) n ∧
      Segment e s t (checkWorkLog e) [rd a.work 8] ∧ t.mem = s.mem := by
  let s59 := s
  have h59 : Ready e a s59 59 := h.toReady
  generalize st59 : X86.step i59 s59 = s63
  obtain ⟨pc59,l59,fp59,df59,m59,x59,r59⟩ := exec59 h59.live st59.symm
  have p59 := single ha h59 i59 rfl (by decide) (by decide) st59.symm (xs := []) (rfl)
  have h63 : Ready e a s63 63 := h59.move pc59 l59 fp59 df59 m59 .rax r59 ((r59 _ (by decide)).trans h59.slot)
  generalize st63 : X86.step i63 s63 = s67
  obtain ⟨pc63,l63,fp63,df63,m63,x63,r63⟩ := exec63 h63.live st63.symm
  have p63 := single ha h63 i63 rfl (by decide) (by decide) st63.symm (xs := []) (rfl)
  have h67 : Ready e a s67 67 := h63.move pc63 l63 fp63 df63 m63 .rax r63 ((r63 _ (by decide)).trans h63.slot)
  have fit : Fits a.work 8 := by
    have f := he.workFit
    have := he.workHeader
    unfold Fits at *;omega
  have rd' (q) (hq : Within a.work 8 q) : Readable a q := .inr (.inr (.inl hq))
  have ptr : s67.regs.get .r12 = addr a.work := by rw [r63 _ (by decide),r59 _ (by decide),h.work]
  generalize st67 : X86.step i67 s67 = s71
  obtain ⟨pc67,l67,fp67,df67,m67,cf67,r67⟩ := exec67 h67.live st67.symm
  have p67 := single ha h67 i67 rfl (by decide) (by decide) st67.symm (xs := [rd a.work 8]) (by simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset,ptr,rd,Size.bytes])
  have h71 : Ready e a s71 71 := h67.store pc67 l67 fp67 df67 r67 (by unfold Frame;rw [m67];exact h67.frame) rfl
  have val : (s67.mem.readSize .q (s67.regs.get .r12)).toNat = a.workBytes := by
    rw [ptr,m63,m59,readSize_q_u64At _ _ _ (fun _ => rfl) fit,h.original.input ha fit rd',he.workSize]
  have want : (s67.regs.get .rax).toNat = 8+32*buckets n := by
    rw [x63,x59,bc,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,show (8 : Val).toNat = 8 from rfl]
    have bound : buckets n ≤ 2^32 := by unfold buckets;omega
    omega
  obtain ⟨t,ht,p71,mt,rt⟩ := branch71 ha h71 (8+32*buckets n ≤ a.workBytes) (by
    simp [Cc.eval,cf67,val,want])
  have mm : t.mem = s.mem := by rw [mt,m67,m63,m59]
  have same (g) (ng : g ≠ GPR.rax) : t.regs.get g = s.regs.get g := by
    rw [rt,r67,r63 g ng,r59 g ng]
  exact ⟨_,⟨ht,mm.symm ▸ h.saved,mm.symm ▸ h.original,(same _ (by decide)).trans h.count,
    (same _ (by decide)).trans h.seed,(same _ (by decide)).trans h.work,(same _ (by decide)).trans h.out⟩,
    (((p59.join p63).join p67).join p71),mm⟩

def checkOutLog (e : Env) := [entry e 77 i77,entry e 85 i85,entry e 89 i89]
theorem checkOut (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 77 n)
    (lim : n ≤ 2^40)  :
    ∃ t, Base e m a t (if 24+8*n ≤ a.outBytes then 95 else 428) n ∧
      Segment e s t (checkOutLog e) [rd a.out 8] ∧ t.mem = s.mem := by
  let s77 := s
  have h77 : Ready e a s77 77 := h.toReady
  generalize st77 : X86.step i77 s77 = s85
  obtain ⟨pc77,l77,fp77,df77,m77,x77,r77⟩ := exec77 h77.live st77.symm
  have p77 := single ha h77 i77 rfl (by decide) (by decide) st77.symm (xs := []) (rfl)
  have h85 : Ready e a s85 85 := h77.move pc77 l77 fp77 df77 m77 .rax r77 ((r77 _ (by decide)).trans h77.slot)
  have fit : Fits a.out 8 := by
    have f := he.outFit
    have := he.outHeader
    unfold Fits at *;omega
  have rd' (q) (hq : Within a.out 8 q) : Readable a q := .inr (.inr (.inr hq))
  have ptr : s85.regs.get .r13 = addr a.out := by rw [r77 _ (by decide),h.out]
  generalize st85 : X86.step i85 s85 = s89
  obtain ⟨pc85,l85,fp85,df85,m85,cf85,r85⟩ := exec85 h85.live st85.symm
  have p85 := single ha h85 i85 rfl (by decide) (by decide) st85.symm (xs := [rd a.out 8]) (by simp [accessOf,dataAccesses,operandAccess,i85,Ea.addr,Ea.offset,ptr,rd,Size.bytes])
  have h89 : Ready e a s89 89 := h85.store pc85 l85 fp85 df85 r85 (by unfold Frame;rw [m85];exact h85.frame) rfl
  have val : (s85.mem.readSize .q (s85.regs.get .r13)).toNat = a.outBytes := by
    rw [ptr,m77,readSize_q_u64At _ _ _ (fun _ => rfl) fit,h.original.input ha fit rd',he.outSize]
  have want : (s85.regs.get .rax).toNat = 24+8*n := by
    rw [x77,h.count,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,show (8 : Val).toNat = 8 from rfl,show (24 : Val).toNat = 24 from rfl]

    omega
  obtain ⟨t,ht,p89,mt,rt⟩ := branch89 ha h89 (24+8*n ≤ a.outBytes) (by
    simp [Cc.eval,cf85,val,want])
  have mm : t.mem = s.mem := by rw [mt,m85,m77]
  have same (g) (ng : g ≠ GPR.rax) : t.regs.get g = s.regs.get g := by
    rw [rt,r85,r77 g ng]
  exact ⟨_,⟨ht,mm.symm ▸ h.saved,mm.symm ▸ h.original,(same _ (by decide)).trans h.count,
    (same _ (by decide)).trans h.seed,(same _ (by decide)).trans h.work,(same _ (by decide)).trans h.out⟩,
    ((p77.join p85).join p89),mm⟩


end Lantern.X86_64.ShuffledPermutation
