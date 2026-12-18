import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Resume
import LanternProofs.X86_64.ShuffledPermutation.Scalar6
import LanternProofs.X86_64.ShuffledPermutation.Scalar7
import LanternProofs.X86_64.ShuffledPermutation.Scalar8
import LanternProofs.X86_64.ShuffledPermutation.Scalar9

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




variable {x j v : Nat}
def moves37 (e : Env) := [entry e 265 i265,entry e 270 i270,entry e 275 i275,entry e 284 i284,entry e 289 i289,entry e 293 i293]
theorem prepare37 (l : Layout m a x) (ha : admitted e m a) (h : Round e m a s 265 x j)
    (val : s.regs.get .rcx = addr v) (small : v < 2^64)
    (idx : s.regs.get .rax = addr k) :
    ∃ t, Staged e m a t x j 37 v (digest a k) ∧ Segment e s t (moves37 e) (movesAcc e) ∧ Keep s t ∧
      (∀ q, Writable a q → t.mem.read q = s.mem.read q) ∧
      u64At t.mem.read (low e+16) = u64At s.mem.read (low e+16) := by
  let s265 := s
  have h265 : Ready e a s265 265 := h.toReady
  have val : s265.regs.get .rcx = addr v := val
  have loc265 : s265.regs.get .rsp + 64 = addr (low e+72) := by
    rw [h265.slot];exact (BitVec.ofNat_add (low e+8) 64).symm
  generalize st265 : X86.step i265 s265 = s270
  obtain ⟨pc265,l265,fp265,df265,m265,r265⟩ := exec265 h265.live st265.symm
  have p265 := single ha h265 i265 rfl (by decide) (by decide) st265.symm (xs := [wr (low e+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i265,Ea.addr,Ea.offset,wr,Size.bytes];exact loc265)
  rw [loc265,val] at m265
  obtain ⟨fr265,w265⟩ := stored (k := 72) ha h265.frame _ (by decide) m265
  have h270 : Ready e a s270 270 := h265.store pc265 l265 fp265 df265 r265 fr265 rfl
  generalize st270 : X86.step i270 s270 = s275
  obtain ⟨pc270,l270,fp270,df270,m270,x270,r270⟩ := exec270 h270.live st270.symm
  have p270 := single ha h270 i270 rfl (by decide) (by decide) st270.symm (xs := []) (rfl)
  have h275 : Ready e a s275 275 := h270.move pc270 l270 fp270 df270 m270 .rdi r270 ((r270 _ (by decide)).trans h270.slot)
  have loc275 : s275.regs.get .rsp + 104 = addr (low e+112) := by
    rw [h275.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  generalize st275 : X86.step i275 s275 = s284
  obtain ⟨pc275,l275,fp275,df275,m275,r275⟩ := exec275 h275.live st275.symm
  have p275 := single ha h275 i275 rfl (by decide) (by decide) st275.symm (xs := [wr (low e+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i275,Ea.addr,Ea.offset,wr,Size.bytes];exact loc275)
  rw [loc275] at m275
  obtain ⟨fr275,w275⟩ := stored (k := 112) ha h275.frame _ (by decide) m275
  have h284 : Ready e a s284 284 := h275.store pc275 l275 fp275 df275 r275 fr275 rfl
  generalize st284 : X86.step i284 s284 = s289
  obtain ⟨pc284,l284,fp284,df284,m284,x284,r284⟩ := exec284 h284.live st284.symm
  have p284 := single ha h284 i284 rfl (by decide) (by decide) st284.symm (xs := []) (rfl)
  have h289 : Ready e a s289 289 := h284.move pc284 l284 fp284 df284 m284 .rsi r284 ((r284 _ (by decide)).trans h284.slot)
  generalize st289 : X86.step i289 s289 = s293
  obtain ⟨pc289,l289,fp289,df289,m289,x289,r289⟩ := exec289 h289.live st289.symm
  have p289 := single ha h289 i289 rfl (by decide) (by decide) st289.symm (xs := []) (rfl)
  have h293 : Ready e a s293 293 := h289.move pc289 l289 fp289 df289 m289 .rax r289 ((r289 _ (by decide)).trans h289.slot)
  generalize st293 : X86.step i293 s293 = s297
  obtain ⟨pc293,l293,fp293,df293,m293,x293,r293⟩ := exec293 h293.live st293.symm
  have p293 := single ha h293 i293 rfl (by decide) (by decide) st293.symm (xs := []) (rfl)
  have h297 : Ready e a s297 297 := h293.move pc293 l293 fp293 df293 m293 .rdx r293 ((r293 _ (by decide)).trans h293.slot)

  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at w265
  have same (q) (ns : ¬Within (low e+72) 8 q) (ns' : ¬Within (low e+112) 8 q) :
      s297.mem.read q = s.mem.read q := by rw [m293,m289,m284,w275.frame q ns',m270,w265.frame q ns]
  have keep : Keep s s297 := by
    intro g hg
    have nerdi : g ≠ .rdi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have nersi : g ≠ .rsi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have nerdx : g ≠ .rdx := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have nerax : g ≠ .rax := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    rw [r293 _ nerdx,r289 _ nerax,r284 _ nersi,r275,r270 _ nerdi,r265]
  have untouched (q) (hw : Writable a q) := same q
    (fun z => (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) z))).2.2 hw)
    (fun z => (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) z))).2.2 hw)
  have lowWord (u : Nat) (hi : u+8 ≤ 32) : u64At s297.mem.read (low e+u) = u64At s.mem.read (low e+u) :=
    wordEq (lowFit ha (by omega)) (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))
  have sv := h.saved.keep ha (f := s297.mem.read)
    (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))
  have seed := (preserveSeed (lowFit ha (i := 40) (by decide)) (b := s.mem.read) (f := s297.mem.read)
    (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))).trans h.seed
  refine ⟨_,⟨⟨h297,⟨sv,keepHeaders l h.heads untouched,(lowWord 8 (by decide)).trans h.bc,
    (keep .rbx (by simp [sysvCalleeSaved])).trans h.count,(keep .r13 (by simp [sysvCalleeSaved])).trans h.out,
    (keep .r12 (by simp [sysvCalleeSaved])).trans h.data,(keep .r14 (by simp [sysvCalleeSaved])).trans h.number,
    seed⟩⟩,by decide,?_,?_,?_,?_,?_⟩,(((((p265.join p270).join p275).join p284).join p289).join p293),keep,untouched,lowWord 16 (by decide)⟩
  · rw [m293,m289,m284]
    refine Eq.trans (b := u64At s270.mem.read (low e+72)) ?_ w265.value
    apply wordEq (lowFit ha (i := 72) (by decide))
    intro q hq
    rw [w275.frame q (by unfold Within at *;omega),m270]
  · rw [m293,m289,m284];exact w275.value
  · rw [r293 _ (by decide),r289 _ (by decide),r284 _ (by decide),r275,x270,h270.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  · rw [r293 _ (by decide),r289 _ (by decide),x284,h284.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  · rw [x293,r289 _ (by decide),r284 _ (by decide),r275,r270 _ (by decide),r265,x289,r284 _ (by decide),r275,r270 _ (by decide),r265]
    rw [show s265.regs.get .r12 = addr (a.work+8) from h.data,show s265.regs.get .rax = addr k from idx]
    rw [digest,show addr k <<< 5 = addr (32*k) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod,Nat.mul_comm]]
    exact (BitVec.ofNat_add _ _).symm

end Lantern.X86_64.ShuffledPermutation
