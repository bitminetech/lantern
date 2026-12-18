import LanternProofs.X86_64.MerkleBranch.Copy

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}
def prepareLog (e : Env) (idx : Nat) := choose e idx ++ copies e
def prepareAcc (e : Env) (p idx cur : Nat) := copyAcc e (lptr idx cur p) (rptr idx cur p)

structure Prepared (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (p idx n : Nat) (v : Reference.MerkleBranch.Root) : Prop where
  ready : Ready e a s 144
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  branch : s.regs.get .rbx = addr p
  depth : s.regs.get .rbp = addr n
  index : s.regs.get .r12 = addr idx
  root : s.regs.get .r13 = addr a.root
  out : s.regs.get .r14 = addr a.out
  pair : PairReady s.mem.read (buf e) (left idx v (rootAt m p)) (right idx v (rootAt m p))

theorem Loop.sources (he : Entry m a) (h : Loop e m a s p idx (n+1) cur v) :
    Source e a (lptr idx cur p) ∧ Source e a (rptr idx cur p) ∧
      Fits p 32 ∧ (∀ q, Within p 32 q → Readable a q) := by
  have src : Source e a cur := h.loc.elim (fun z => z.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,fun _ hq => .inl hq⟩)) Or.inr
  have fit := he.branchFit
  have r := h.range
  have g : Fits p 32 ∧ (∀ q, Within p 32 q → Readable a q) := by
    refine ⟨by unfold Fits at *;omega,fun _ hq => .inr (.inl ?_)⟩
    unfold Within at *;omega
  have z : Source e a p := .inl g
  unfold lptr rptr
  split <;> exact ⟨by assumption,by assumption,g⟩

theorem prepare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a s p idx (n+1) cur v) :
    ∃ t, Prepared e m a t p idx (n+1) v ∧ Segment e s t (prepareLog e idx) (prepareAcc e p idx cur) := by
  obtain ⟨u,hu,path,mem,x,y,kept⟩ := pick he ha h
  obtain ⟨l,r,fit,rd⟩ := h.sources he
  obtain ⟨t,ht,w,pair,frame,same⟩ := copyAll ha hu l r x y
  rw [mem] at pair frame
  have eq := kept.trans same
  refine ⟨t,⟨ht,h.saved.keep ha (fun q hq => frame q (by unfold buf Within at *;omega)),?_,
    (eq .rbx (by simp [sysvCalleeSaved])).trans h.branch,
    (eq .rbp (by simp [sysvCalleeSaved])).trans h.depth,
    (eq .r12 (by simp [sysvCalleeSaved])).trans h.index,
    (eq .r13 (by simp [sysvCalleeSaved])).trans h.root,
    (eq .r14 (by simp [sysvCalleeSaved])).trans h.out,
    ?_⟩,path.join w⟩
  · intro q hq
    exact (frame q (fun z => hq (localByte ha (i := 64) (n := 72) (by decide) z))).trans (h.original q hq)
  · have root := h.original.root ha fit rd
    unfold left right
    unfold lptr rptr at pair
    split <;> rename_i b <;> simpa only [b,↓reduceIte,h.val,root] using pair

end Lantern.X86_64.MerkleBranch
