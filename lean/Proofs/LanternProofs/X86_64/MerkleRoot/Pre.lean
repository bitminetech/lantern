import LanternProofs.X86_64.MerkleRoot.Copy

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

variable {idx cur : Nat} {v : Reference.MerkleRoot.Root}
def prepareLog (e : Env) (n idx : Nat) := choose e n idx ++ copies e
def prepareAcc (e : Env) (a : Args) (p idx n cur : Nat) := copyAcc e (lptr n idx cur p) (rptr a (low e+168) n idx cur p)

structure Prepared (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (p idx n : Nat) (v : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e a s 193
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  branch : s.regs.get .rbx = addr p
  depth : s.regs.get .rbp = addr n
  index : s.regs.get .r12 = addr idx
  root : s.regs.get .r13 = addr (a.z p)
  out : s.regs.get .r14 = addr a.out
  length : rootAt s.mem.read (low e+168) = countBytes a.position
  pair : PairReady s.mem.read (buf e) (lhs m p idx n v) (rhs m a p idx n v)

theorem Loop.sources (he : Entry m a) (h : Loop e m a s p idx n cur v) :
    Source e a (lptr n idx cur p) ∧ Source e a (rptr a (low e+168) n idx cur p) := by
  refine operandSources he h.range ?_ (.inr (.inr rfl)) (fun _ i => .inl i) idx
  rcases h.loc with loc | loc
  · rw [loc];exact .inl ⟨he.leafFit,he.leafRead⟩
  · exact .inr (.inl loc)

theorem prepare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a s p idx n cur v) :
    ∃ t, Prepared e m a t p idx n v ∧ Segment e s t (prepareLog e n idx) (prepareAcc e a p idx n cur) := by
  obtain ⟨u,hu,path,mem,x,y,kept⟩ := pick he ha h
  obtain ⟨l,r⟩ := h.sources he
  obtain ⟨t,ht,w,pair,frame,same⟩ := copyAll ha hu l r x y
  rw [mem] at pair frame
  have eq := kept.trans same
  refine ⟨t,⟨ht,h.saved.keep ha (fun q hq => frame q (by unfold buf Within at *;omega)),?_,
    (eq .rbx (by simp [sysvCalleeSaved])).trans h.branch,
    (eq .rbp (by simp [sysvCalleeSaved])).trans h.depth,
    (eq .r12 (by simp [sysvCalleeSaved])).trans h.index,
    (eq .r13 (by simp [sysvCalleeSaved])).trans h.root,
    (eq .r14 (by simp [sysvCalleeSaved])).trans h.out,
    ?_,?_⟩,path.join w⟩
  · intro q hq
    exact (frame q (fun z => hq (localByte ha (i := 64) (n := 72) (by decide) z))).trans (h.original q hq)
  · exact (preserveRoot (lowFit ha (i := 168) (by decide))
      (fun q hq => frame q (by unfold buf Within at *;omega))).trans h.length
  · obtain ⟨hl,hr⟩ := operandValues he h.range h.val h.length
      (fun _ z => h.original.root ha z.1 z.2) idx
    rw [hl,hr] at pair
    exact pair

end Lantern.X86_64.MerkleRoot
