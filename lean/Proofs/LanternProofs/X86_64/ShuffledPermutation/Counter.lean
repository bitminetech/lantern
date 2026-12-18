import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Flow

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




variable {j : Nat}
open Lantern.Reference.ForkDataRoot (Wrote)

theorem Round.counter (h : Round e m a s i n j) (l : Layout m a n) (ha : admitted e m a)
    (ht : Ready e a t k) (reg : ∀ g, g = .rbx ∨ g = .r13 ∨ g = .r12 ∨ g = .r14 →
      t.regs.get g = s.regs.get g) {x : Nat} (w : Wrote s.mem.read t.mem.read (low e+16) 8 x) :
    Round e m a t k n j ∧ ∀ q, Writable a q → t.mem.read q = s.mem.read q := by
  have same (q) (hw : Writable a q) := w.frame q (fun z =>
    (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) z))).2.2 hw)
  exact ⟨⟨ht,⟨h.saved.keep ha (fun q hq => w.frame q (by unfold Within at *;omega)),
    keepHeaders l h.heads same,
    (wordEq (lowFit ha (by decide)) (fun q hq => w.frame q (by unfold Within at *;omega))).trans h.bc,
    (reg _ (by decide)).trans h.count,(reg _ (by decide)).trans h.out,
    (reg _ (by decide)).trans h.data,(reg _ (by decide)).trans h.number,
    (preserveSeed (lowFit ha (i := 40) (by decide)) (fun q hq =>
      w.frame q (by unfold Within at *;omega))).trans h.seed⟩⟩,same⟩

def resetLog (e : Env) := [entry e 232 i232,entry e 235 i235]
theorem reset (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 232 n j) :
    ∃ t, Round e m a t 244 n j ∧ Segment e s t (resetLog e) [wr (low e+16) 8] ∧
      t.regs.get .r15 = s.regs.get .rdx ∧ u64At t.mem.read (low e+16) = 0 ∧
      ∀ q, Writable a q → t.mem.read q = s.mem.read q := by
  let s232 := s
  have h232 : Ready e a s232 232 := h.toReady
  generalize st232 : X86.step i232 s232 = s235
  obtain ⟨pc232,l232,fp232,df232,m232,x232,r232⟩ := exec232 h232.live st232.symm
  have p232 := single ha h232 i232 rfl (by decide) (by decide) st232.symm (xs := []) (rfl)
  have h235 : Ready e a s235 235 := h232.move pc232 l232 fp232 df232 m232 .r15 r232 ((r232 _ (by decide)).trans h232.slot)
  have loc235 : s235.regs.get .rsp + 8 = addr (low e+16) := by
    rw [h235.slot];exact (BitVec.ofNat_add (low e+8) 8).symm
  generalize st235 : X86.step i235 s235 = s244
  obtain ⟨pc235,l235,fp235,df235,m235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by decide) (by decide) st235.symm (xs := [wr (low e+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i235,Ea.addr,Ea.offset,wr,Size.bytes];exact loc235)
  rw [loc235] at m235
  obtain ⟨fr235,w235⟩ := stored (k := 16) ha h235.frame _ (by decide) m235
  have h244 : Ready e a s244 244 := h235.store pc235 l235 fp235 df235 r235 fr235 rfl

  have a235 := h.carry h235 m232 (by intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> exact r232 _ (by decide))
  obtain ⟨a244,same⟩ := a235.counter l ha h244 (by intro g _;rw [r235]) w235
  exact ⟨_,a244,p232.join p235,by rw [r235,x232],w235.value,by rw [← m232];exact same⟩

def checkLog (e : Env) := [entry e 244 i244,entry e 249 i249,entry e 253 i253]
def checkAcc (e : Env) := [rd (low e+16) 8,rd (low e+8) 8]
theorem bucketCheck (ha : admitted e m a) (h : Round e m a s 244 n j) (bound : n ≤ 2^40)
    (hk : k ≤ buckets n) (bc : u64At s.mem.read (low e+16) = k) :
    ∃ t, Round e m a t (if k < buckets n then 255 else 309) n j ∧
      Segment e s t (checkLog e) (checkAcc e) ∧ t.mem = s.mem ∧ t.regs.get .rax = addr k ∧
      t.regs.get .r15 = s.regs.get .r15 := by
  let s244 := s
  have h244 : Ready e a s244 244 := h.toReady
  have small : buckets n ≤ 2^32 := by unfold buckets;omega
  have loc : s244.regs.get .rsp + 8 = addr (low e+16) := by
    rw [h244.slot];exact (BitVec.ofNat_add (low e+8) 8).symm
  generalize st244 : X86.step i244 s244 = s249
  obtain ⟨pc244,l244,fp244,df244,m244,x244,r244⟩ := exec244 h244.live st244.symm
  have p244 := single ha h244 i244 rfl (by decide) (by decide) st244.symm (xs := [rd (low e+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i244,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  have h249 : Ready e a s249 249 := h244.move pc244 l244 fp244 df244 m244 .rax r244 ((r244 _ (by decide)).trans h244.slot)
  generalize st249 : X86.step i249 s249 = s253
  obtain ⟨pc249,l249,fp249,df249,m249,cf249,r249⟩ := exec249 h249.live st249.symm
  have p249 := single ha h249 i249 rfl (by decide) (by decide) st249.symm (xs := [rd (low e+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i249,Ea.addr,Ea.offset,rd,Size.bytes];exact h249.slot)
  have h253 : Ready e a s253 253 := h249.store pc249 l249 fp249 df249 r249 (by unfold Frame;rw [m249];exact h249.frame) rfl

  have ix : s249.regs.get .rax = addr k := by
    rw [x244,loc,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (lowFit ha (by decide)),bc]
  have total : (s249.mem.readSize .q (s249.regs.get .rsp)).toNat = buckets n := by
    rw [show s249.regs.get .rsp = addr (low e+8) from h249.slot,m244,readSize_q_u64At _ _ _ (fun _ => rfl) (lowFit ha (i := 8) (by decide)),h.bc]
  obtain ⟨t,ht,p253,mt,rt⟩ := branch253 ha h253 (k < buckets n) (by
    simp [Cc.eval,cf249,ix,total,BitVec.toNat_ofNat];omega)
  have mem : t.mem = s.mem := by rw [mt,m249,m244]
  refine ⟨_,h.carry ht mem ?_,(p244.join p249).join p253,mem,by rw [rt,r249,ix],
    by rw [rt,r249,r244 _ (by decide)]⟩
  intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [rt,r249,r244 _ (by decide)]

def packLog (e : Env) := [entry e 255 i255,entry e 258 i258,entry e 262 i262]
theorem packBucket (ha : admitted e m a) (h : Round e m a s 255 n j)
    (hj : j < 256) (hk : k < 2^32) (ix : s.regs.get .rax = addr k) :
    ∃ t, Round e m a t 265 n j ∧ Segment e s t (packLog e) [] ∧ t.mem = s.mem ∧
      t.regs.get .rcx = addr (j+256*k) ∧ t.regs.get .rax = addr k ∧ t.regs.get .r15 = s.regs.get .r15 := by
  let s255 := s
  have h255 : Ready e a s255 255 := h.toReady
  generalize st255 : X86.step i255 s255 = s258
  obtain ⟨pc255,l255,fp255,df255,m255,x255,r255⟩ := exec255 h255.live st255.symm
  have p255 := single ha h255 i255 rfl (by decide) (by decide) st255.symm (xs := []) (rfl)
  have h258 : Ready e a s258 258 := h255.move pc255 l255 fp255 df255 m255 .rcx r255 ((r255 _ (by decide)).trans h255.slot)
  generalize st258 : X86.step i258 s258 = s262
  obtain ⟨pc258,l258,fp258,df258,m258,x258,r258⟩ := exec258 h258.live st258.symm
  have p258 := single ha h258 i258 rfl (by decide) (by decide) st258.symm (xs := []) (rfl)
  have h262 : Ready e a s262 262 := h258.move pc258 l258 fp258 df258 m258 .rcx r258 ((r258 _ (by decide)).trans h258.slot)
  generalize st262 : X86.step i262 s262 = s265
  obtain ⟨pc262,l262,fp262,df262,m262,x262,r262⟩ := exec262 h262.live st262.symm
  have p262 := single ha h262 i262 rfl (by decide) (by decide) st262.symm (xs := []) (rfl)
  have h265 : Ready e a s265 265 := h262.move pc262 l262 fp262 df262 m262 .rcx r262 ((r262 _ (by decide)).trans h262.slot)

  have mem : s265.mem = s.mem := by rw [m262,m258,m255]
  refine ⟨_,h.carry h265 mem ?_,((p255.join p258).join p262),mem,?_,by rw [r262 _ (by decide),r258 _ (by decide),r255 _ (by decide),ix],by rw [r262 _ (by decide),r258 _ (by decide),r255 _ (by decide)]⟩
  · intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r262 _ (by decide),r258 _ (by decide),r255 _ (by decide)]
  · rw [x262,x258,x255,ix,r258 _ (by decide),r255 _ (by decide),h.number];exact packedValue hk hj

end Lantern.X86_64.ShuffledPermutation
