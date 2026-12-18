import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Space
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
    w.frame q (fun z => nw (out q z))
  exact ⟨fun q nw ns => (intact q nw).trans (h.frame q nw ns),
    save.keep ha fun q hq =>
      intact q (ha.2.1.stackApart _ (inStack ha (localByte ha (by decide) hq))).2.2,w⟩


structure Loop (e : Env) (m : Memory) (a : Args) (s : Cpu) (i j : Nat) : Prop
    extends Ready e a s i where
  savedData : Saved e s.mem.read
  count : u64At s.mem.read (buf e) = len m a
  list : Filled m a s.mem.read j
  input : s.regs.get .rbx = addr a.input
  seed : s.regs.get .rbp = addr a.seed
  work : s.regs.get .r14 = addr a.work
  cursor : s.regs.get .r12 = addr (start m a+j)
  last : s.regs.get .r13 = addr (stop m a)
  dest : s.regs.get .r15 = addr (Lantern.Reference.ComputeCommittee.slot a j)

def headLog (e : Env) := [entry e 124 i124,entry e 132 i132,entry e 136 i136]
def headAcc (a : Args) := [wr (a.out+8) 8,wr (a.out+16) 8]

theorem writeHeaders (l : Layout m a) (ha : admitted e m a) (h : Base e m a s 124)
    (first : s.regs.get .r12 = addr (start m a))
    (last : s.regs.get .r13 = addr (stop m a)) (sz : s.regs.get .rax = addr (width m a)) :
    ∃ t, Loop e m a t 140 0 ∧ Segment e s t (headLog e) (headAcc a) := by
  let s124 := s
  have h124 : Ready e a s124 124 := h.toReady
  have small := requiredFits l.entry l.valid
  have ptr124 : s124.regs.get .r9 + 8 = addr (a.out+8) := by
    rw [show s124.regs.get .r9 = _ from h.out];exact (BitVec.ofNat_add a.out 8).symm
  generalize st124 : X86.step i124 s124 = s132
  obtain ⟨pc124,l124,fp124,df124,m124,r124⟩ := exec124 h124.live st124.symm
  have p124 := single ha h124 i124 rfl (by decide) (by decide) st124.symm (xs := [wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i124,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr124)
  rw [ptr124] at m124
  obtain ⟨fr124,sv124,wr124⟩ := outputStore ha h124 h.saved
    (l.outFit (i := 8) (by omega)) (fun _ z => l.outRange (by omega) z) m124 (x := 24) (by decide)
  have h132 : Ready e a s132 132 := h124.store pc124 l124 fp124 df124 r124 fr124 rfl
  have ptr132 : s132.regs.get .r9 + 16 = addr (a.out+16) := by
    rw [r124,show s124.regs.get .r9 = _ from h.out];exact (BitVec.ofNat_add a.out 16).symm
  generalize st132 : X86.step i132 s132 = s136
  obtain ⟨pc132,l132,fp132,df132,m132,r132⟩ := exec132 h132.live st132.symm
  have p132 := single ha h132 i132 rfl (by decide) (by decide) st132.symm (xs := [wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr132)
  rw [ptr132] at m132
  obtain ⟨fr132,sv132,wr132⟩ := outputStore ha h132 sv124
    (l.outFit (i := 16) (by omega)) (fun _ z => l.outRange (by omega) z) m132 (x := width m a) (by rw [r124,show s124.regs.get .rax = _ from sz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  have h136 : Ready e a s136 136 := h132.store pc132 l132 fp132 df132 r132 fr132 rfl
  generalize st136 : X86.step i136 s136 = s140
  obtain ⟨pc136,l136,fp136,df136,m136,x136,r136⟩ := exec136 h136.live st136.symm
  have p136 := single ha h136 i136 rfl (by decide) (by decide) st136.symm (xs := []) (rfl)
  have h140 : Ready e a s140 140 := h136.move pc136 l136 fp136 df136 m136 .r15 r136 ((r136 _ (by decide)).trans h136.slot)
  have c : u64At s136.mem.read (buf e) = len m a := by
    refine (wordEq (lowFit ha (i := 40) (by decide)) ?_).trans h.count
    intro q hq
    have no := (ha.2.1.stackApart q (inStack ha (localByte ha (i := 40) (n := 8) (by decide) hq))).2.2
    rw [wr132.frame q (fun z => no (l.outRange (by omega) z)),wr124.frame q (fun z => no (l.outRange (by omega) z))]
  have list := beginList l (b := s124.mem.read) (fun q rd =>
    h.original q (fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.1 rd)) wr124 wr132
  refine ⟨_,⟨h140,by rw [m136];exact sv132,by rw [m136];exact c,
    by rw [m136];exact list,?_,?_,?_,?_,?_,?_⟩,((p124.join p132).join p136)⟩
  · rw [r136 _ (by decide),r132,r124];exact h.input
  · rw [r136 _ (by decide),r132,r124];exact h.seed
  · rw [r136 _ (by decide),r132,r124];exact h.work
  · rw [r136 _ (by decide),r132,r124];exact first
  · rw [r136 _ (by decide),r132,r124];exact last
  · rw [x136,r132,r124,show s124.regs.get .r9 = _ from h.out]
    exact (BitVec.ofNat_add a.out 24).symm

end Lantern.X86_64.ComputeCommittee
