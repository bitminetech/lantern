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
def moves33 (e : Env) := [entry e 188 i188,entry e 193 i193,entry e 198 i198,entry e 207 i207,entry e 212 i212]
theorem prepare33 (l : Layout m a x) (ha : admitted e m a) (h : Round e m a s 188 x j)
    (val : s.regs.get .r14 = addr v) (small : v < 2^64)
    :
    ∃ t, Staged e m a t x j 33 v (buf e+40) ∧ Segment e s t (moves33 e) (movesAcc e) ∧ Keep s t ∧
      (∀ q, Writable a q → t.mem.read q = s.mem.read q) ∧
      u64At t.mem.read (low e+16) = u64At s.mem.read (low e+16) := by
  let s188 := s
  have h188 : Ready e a s188 188 := h.toReady
  have val : s188.regs.get .r14 = addr v := val
  have loc188 : s188.regs.get .rsp + 64 = addr (low e+72) := by
    rw [h188.slot];exact (BitVec.ofNat_add (low e+8) 64).symm
  generalize st188 : X86.step i188 s188 = s193
  obtain ⟨pc188,l188,fp188,df188,m188,r188⟩ := exec188 h188.live st188.symm
  have p188 := single ha h188 i188 rfl (by decide) (by decide) st188.symm (xs := [wr (low e+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i188,Ea.addr,Ea.offset,wr,Size.bytes];exact loc188)
  rw [loc188,val] at m188
  obtain ⟨fr188,w188⟩ := stored (k := 72) ha h188.frame _ (by decide) m188
  have h193 : Ready e a s193 193 := h188.store pc188 l188 fp188 df188 r188 fr188 rfl
  generalize st193 : X86.step i193 s193 = s198
  obtain ⟨pc193,l193,fp193,df193,m193,x193,r193⟩ := exec193 h193.live st193.symm
  have p193 := single ha h193 i193 rfl (by decide) (by decide) st193.symm (xs := []) (rfl)
  have h198 : Ready e a s198 198 := h193.move pc193 l193 fp193 df193 m193 .rdi r193 ((r193 _ (by decide)).trans h193.slot)
  have loc198 : s198.regs.get .rsp + 104 = addr (low e+112) := by
    rw [h198.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  generalize st198 : X86.step i198 s198 = s207
  obtain ⟨pc198,l198,fp198,df198,m198,r198⟩ := exec198 h198.live st198.symm
  have p198 := single ha h198 i198 rfl (by decide) (by decide) st198.symm (xs := [wr (low e+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i198,Ea.addr,Ea.offset,wr,Size.bytes];exact loc198)
  rw [loc198] at m198
  obtain ⟨fr198,w198⟩ := stored (k := 112) ha h198.frame _ (by decide) m198
  have h207 : Ready e a s207 207 := h198.store pc198 l198 fp198 df198 r198 fr198 rfl
  generalize st207 : X86.step i207 s207 = s212
  obtain ⟨pc207,l207,fp207,df207,m207,x207,r207⟩ := exec207 h207.live st207.symm
  have p207 := single ha h207 i207 rfl (by decide) (by decide) st207.symm (xs := []) (rfl)
  have h212 : Ready e a s212 212 := h207.move pc207 l207 fp207 df207 m207 .rsi r207 ((r207 _ (by decide)).trans h207.slot)
  generalize st212 : X86.step i212 s212 = s217
  obtain ⟨pc212,l212,fp212,df212,m212,x212,r212⟩ := exec212 h212.live st212.symm
  have p212 := single ha h212 i212 rfl (by decide) (by decide) st212.symm (xs := []) (rfl)
  have h217 : Ready e a s217 217 := h212.move pc212 l212 fp212 df212 m212 .rdx r212 ((r212 _ (by decide)).trans h212.slot)

  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at w188
  have same (q) (ns : ¬Within (low e+72) 8 q) (ns' : ¬Within (low e+112) 8 q) :
      s217.mem.read q = s.mem.read q := by rw [m212,m207,w198.frame q ns',m193,w188.frame q ns]
  have keep : Keep s s217 := by
    intro g hg
    have nerdi : g ≠ .rdi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have nersi : g ≠ .rsi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have nerdx : g ≠ .rdx := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    rw [r212 _ nerdx,r207 _ nersi,r198,r193 _ nerdi,r188]
  have untouched (q) (hw : Writable a q) := same q
    (fun z => (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) z))).2.2 hw)
    (fun z => (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) z))).2.2 hw)
  have lowWord (u : Nat) (hi : u+8 ≤ 32) : u64At s217.mem.read (low e+u) = u64At s.mem.read (low e+u) :=
    wordEq (lowFit ha (by omega)) (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))
  have sv := h.saved.keep ha (f := s217.mem.read)
    (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))
  have seed := (preserveSeed (lowFit ha (i := 40) (by decide)) (b := s.mem.read) (f := s217.mem.read)
    (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))).trans h.seed
  refine ⟨_,⟨⟨h217,⟨sv,keepHeaders l h.heads untouched,(lowWord 8 (by decide)).trans h.bc,
    (keep .rbx (by simp [sysvCalleeSaved])).trans h.count,(keep .r13 (by simp [sysvCalleeSaved])).trans h.out,
    (keep .r12 (by simp [sysvCalleeSaved])).trans h.data,(keep .r14 (by simp [sysvCalleeSaved])).trans h.number,
    seed⟩⟩,by decide,?_,?_,?_,?_,?_⟩,((((p188.join p193).join p198).join p207).join p212),keep,untouched,lowWord 16 (by decide)⟩
  · rw [m212,m207]
    refine Eq.trans (b := u64At s193.mem.read (low e+72)) ?_ w188.value
    apply wordEq (lowFit ha (i := 72) (by decide))
    intro q hq
    rw [w198.frame q (by unfold Within at *;omega),m193]
  · rw [m212,m207];exact w198.value
  · rw [r212 _ (by decide),r207 _ (by decide),r198,x193,h193.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  · rw [r212 _ (by decide),x207,h207.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  · rw [x212,h212.slot];exact (BitVec.ofNat_add (low e+8) 72).symm

end Lantern.X86_64.ShuffledPermutation
