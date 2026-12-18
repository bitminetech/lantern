import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Byte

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




open EthLib.Consensus.Shuffle
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x j : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
def writeLog (e : Env) := [entry e 370 i370,entry e 375 i375,entry e 378 i378,entry e 381 i381]
theorem commitValue (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 370 n j)
    (hk : k < n) (ix : s.regs.get .r8 = addr k) (lt : x < n) (val : s.regs.get .rsi = addr x) :
    ∃ t, Round e m a t (if k+1 < n then 312 else 383) n j ∧ Segment e s t (writeLog e) [wr (slot a k) 8] ∧
      t.regs.get .r8 = addr (k+1) ∧ t.regs.get .r15 = s.regs.get .r15 ∧ Wrote s.mem.read t.mem.read (slot a k) 8 x := by
  let s370 := s
  have h370 : Ready e a s370 370 := h.toReady
  have small := l.limit
  have ptr := elemAddr h ix
  generalize st370 : X86.step i370 s370 = s375
  obtain ⟨pc370,l370,fp370,df370,m370,r370⟩ := exec370 h370.live st370.symm
  have p370 := single ha h370 i370 rfl (by decide) (by decide) st370.symm (xs := [wr (slot a k) 8]) (by simp [accessOf,dataAccesses,operandAccess,i370,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr)

  rw [ptr] at m370
  obtain ⟨fr,sv,wr⟩ := outputStore ha h370 h.saved (l.slotFit hk)
    (fun _ z => l.slotRange hk z) m370 (x := x)
    (by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  have h375 : Ready e a s375 375 := h370.store pc370 l370 fp370 df370 r370 fr rfl
  generalize st375 : X86.step i375 s375 = s378
  obtain ⟨pc375,l375,fp375,df375,m375,x375,r375⟩ := exec375 h375.live st375.symm
  have p375 := single ha h375 i375 rfl (by decide) (by decide) st375.symm (xs := []) (rfl)
  have h378 : Ready e a s378 378 := h375.move pc375 l375 fp375 df375 m375 .r8 r375 ((r375 _ (by decide)).trans h375.slot)
  generalize st378 : X86.step i378 s378 = s381
  obtain ⟨pc378,l378,fp378,df378,m378,cf378,r378⟩ := exec378 h378.live st378.symm
  have p378 := single ha h378 i378 rfl (by decide) (by decide) st378.symm (xs := []) (rfl)
  have h381 : Ready e a s381 381 := h378.store pc378 l378 fp378 df378 r378 (by unfold Frame;rw [m378];exact h378.frame) rfl

  have next : s378.regs.get .r8 = addr (k+1) := by
    rw [x375,r370,ix];exact (BitVec.ofNat_add _ 1).symm
  obtain ⟨t,ht,p381,mt,rt⟩ := branch381 ha h381 (¬ k+1 < n) (by
    simp [Cc.eval,cf378,next,r375 _ (by decide : GPR.rbx ≠ .r8),r370,s370,h.count,BitVec.toNat_ofNat];omega)
  rw [ite_not] at ht
  have same : t.mem = s375.mem := by rw [mt,m378,m375]
  have reg (g) (ng : g ≠ GPR.r8) : t.regs.get g = s.regs.get g := by rw [rt,r378,r375 g ng,r370]
  have lowSame (q) (hq : localArea e q) := wr.frame q (fun hw =>
      (ha.2.1.stackApart q (inStack ha hq)).2.2 (.inr (l.slotRange hk hw)))
  refine ⟨_,⟨ht,⟨by rw [same];exact sv,by rw [same];exact h.heads.write l hk wr,?_,
    (reg _ (by decide)).trans h.count,(reg _ (by decide)).trans h.out,(reg _ (by decide)).trans h.data,
    (reg _ (by decide)).trans h.number,?_⟩⟩,((p370.join p375).join p378).join p381,
    by rw [rt,r378,next],reg _ (by decide),by rw [same];exact wr⟩
  · rw [same];exact (wordEq (lowFit ha (by decide)) (fun q hq => lowSame q (localByte ha (by decide) hq))).trans h.bc
  · rw [same]
    exact (preserveSeed (lowFit ha (i := 40) (by decide)) (fun q hq =>
      lowSame q (localByte ha (by decide) hq))).trans h.seed

end Lantern.X86_64.ShuffledPermutation
