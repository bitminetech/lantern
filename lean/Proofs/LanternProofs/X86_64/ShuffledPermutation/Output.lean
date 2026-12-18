import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Guard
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




open Lantern.Reference.ForkDataRoot (Wrote)
variable {v : Val} {x : Nat}

theorem outputStore (ha : admitted e m a) (h : Ready e a s i)
    (save : Saved e s.mem.read) (fit : Fits p 8)
    (out : ∀ q, Within p 8 q → Within a.out a.outBytes q)
    (mem : t.mem = s.mem.writeSize .q (addr p) v) (val : v.toNat = x) :
    Frame e a t ∧ Saved e t.mem.read ∧ Wrote s.mem.read t.mem.read p 8 x := by
  have w : Wrote s.mem.read t.mem.read p 8 x := by
    rw [mem]
    exact ⟨(readLE_write8 s.mem _ _ fit).trans val,writeSize_q_unchanged _ _ _ fit⟩
  have intact (q) (nw : ¬Writable a q) : t.mem.read q = s.mem.read q :=
    w.frame q (fun z => nw (.inr (out q z)))
  exact ⟨fun q nw ns => (intact q nw).trans (h.frame q nw ns),
    save.keep ha fun q hq =>
      intact q (ha.2.1.stackApart _ (inStack ha (localByte ha (by decide) hq))).2.2,w⟩

structure Output (e : Env) (a : Args) (s : Cpu) (n : Nat) : Prop where
  saved : Saved e s.mem.read
  heads : Headers a s.mem.read n
  bc : u64At s.mem.read (low e+8) = buckets n
  count : s.regs.get .rbx = addr n
  seed : s.regs.get .rbp = addr a.seed
  work : s.regs.get .r12 = addr a.work

def headLog (e : Env) := [entry e 95 i95,entry e 103 i103,entry e 107 i107,entry e 110 i110]
def headAcc (a : Args) := [wr (a.out+8) 8,wr (a.out+16) 8]

theorem writeHeaders (l : Layout m a n) (ha : admitted e m a)
    (h : Base e m a s 95 n) (bc : u64At s.mem.read (low e+8) = buckets n) :
    ∃ t, Ready e a t (if n ≠ 0 then 116 else 391) ∧ Segment e s t (headLog e) (headAcc a) ∧
      Output e a t n ∧ t.regs.get .r13 = addr a.out := by
  let s95 := s
  have h95 : Ready e a s95 95 := h.toReady
  have lim := l.limit
  have ptr95 : s95.regs.get .r13 + 8 = addr (a.out+8) := by
    rw [h.out];exact (BitVec.ofNat_add a.out 8).symm
  generalize st95 : X86.step i95 s95 = s103
  obtain ⟨pc95,l95,fp95,df95,m95,r95⟩ := exec95 h95.live st95.symm
  have p95 := single ha h95 i95 rfl (by decide) (by decide) st95.symm (xs := [wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i95,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr95)
  rw [ptr95] at m95
  obtain ⟨fr95,sv95,wr95⟩ := outputStore ha h95 h.saved
    (l.outFit (i := 8) (by omega)) (fun _ z => l.outRange (by omega) z)
    m95 (x := 24) (by decide)
  have h103 : Ready e a s103 103 := h95.store pc95 l95 fp95 df95 r95 fr95 rfl
  have ptr103 : s103.regs.get .r13 + 16 = addr (a.out+16) := by
    rw [r95,h.out];exact (BitVec.ofNat_add a.out 16).symm
  generalize st103 : X86.step i103 s103 = s107
  obtain ⟨pc103,l103,fp103,df103,m103,r103⟩ := exec103 h103.live st103.symm
  have p103 := single ha h103 i103 rfl (by decide) (by decide) st103.symm (xs := [wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i103,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr103)
  rw [ptr103] at m103
  obtain ⟨fr103,sv103,wr103⟩ := outputStore ha h103 sv95
    (l.outFit (i := 16) (by omega)) (fun _ z => l.outRange (by omega) z)
    m103 (x := n) (by rw [r95,h.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  have h107 : Ready e a s107 107 := h103.store pc103 l103 fp103 df103 r103 fr103 rfl
  generalize st107 : X86.step i107 s107 = s110
  obtain ⟨pc107,l107,fp107,df107,m107,zf107,r107⟩ := exec107 h107.live st107.symm
  have p107 := single ha h107 i107 rfl (by decide) (by decide) st107.symm (xs := []) (rfl)
  have h110 : Ready e a s110 110 := h107.store pc107 l107 fp107 df107 r107 (by unfold Frame;rw [m107];exact h107.frame) rfl

  obtain ⟨t,ht,p110,mt,rt⟩ := branch110 ha h110 (n ≠ 0) (by
    have zero : addr n = 0#64 ↔ n = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)];rfl
    simp [Cc.eval,zf107,r103,r95,s95,h.count,zero])
  have heads := headers l (b := s.mem.read)
    (fun q hr => h.original q fun hs => (ha.2.1.stackApart q (inStack ha hs)).2.1 hr) wr95 wr103
  have eq : t.regs = s.regs := by rw [rt,r107,r103,r95]
  have mm : t.mem = s107.mem := mt.trans m107
  refine ⟨_,ht,((p95.join p103).join p107).join p110,
    ⟨by rw [mm];exact sv103,by rw [mm];exact heads,?_,by rw [eq,h.count],by rw [eq,h.seed],
     by rw [eq,h.work]⟩,by rw [eq,h.out]⟩
  rw [mm]
  refine Eq.trans (wordEq (lowFit ha (by decide)) ?_) bc
  intro q hq
  have no := (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) hq))).2.2
  rw [wr103.frame q (fun hw => no (.inr (l.outRange (by omega) hw))),
      wr95.frame q (fun hw => no (.inr (l.outRange (by omega) hw)))]

end Lantern.X86_64.ShuffledPermutation
