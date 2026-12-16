import LanternProofs.X86_64.CheckpointBlock.Frame


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open Lantern.Reference.Ancestor (index target)
variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : Val} {mem : Mem} {xs : List (Nat × Lantern.Reference.Address)}


theorem slotRead {base : Val} {cap d : Nat} {val : Val}
    (fit : Fits base.toNat cap) (hd : d+8 ≤ cap) (saved : Slots base mem.read xs)
    (slot : (d,val) ∈ xs) :
    mem.readSize .q (base + addr d) = val := by
  rw [← address]
  apply BitVec.eq_of_toNat_eq
  rw [BuilderPaymentQuorum.u64At_eq_readSize_q_toNat _ _ (location fit hd).2]
  exact saved _ slot

def saved (g : Bool) (e : Contract.Env) : List (Nat × Lantern.Reference.Address) := [(0,e.base + addr (resume g))]

def packed (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    List (Nat × Lantern.Reference.Address) :=
  [(0,e.base + addr (resume g)),(8,addr (scaled m a))]

theorem prepared (ok : high m a = 0) (h : Layout g e a c) (v : Valid e m a)
    (he : Entry m a) (f : Frame g e m mem (packed g e m a)) :
    Inputs m mem.read a (tmp g e) ∧ Ancestor.Entry mem.read (inner a (tmp g e)) := by
  have got : Inputs m mem.read a (tmp g e) := by
    apply inputs he (f.inputs h v)
    have eq := f.saved (8,addr (scaled m a)) (by simp [packed])
    change u64At mem.read (tmp g e) = (addr (scaled m a)).toNat at eq
    rwa [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lowLt ok)] at eq
  obtain ⟨fit,al,apart⟩ := localRoom h v he
  exact ⟨got,got.entry he fit al apart⟩

theorem readParent (_chosen : g = decide (a.preset = .minimal)) (h : Layout g e a c) (v : Valid e m a)
    {x : Lantern.Reference.Address} (hx : ¬stack e x)
    (r : Ancestor.Readable (inner a (tmp g e)) x) : Readable a x := by
  rcases r with st|nd|slot
  · exact .inl st
  · exact .inr (.inl nd)
  · exfalso
    apply hx
    apply lowStack h v
    simp only [Within,inner,depth,tmp,loc] at slot ⊢
    omega

theorem writeParent (_chosen : g = decide (a.preset = .minimal)) (_h : Layout g e a c) (_v : Valid e m a)
    {x : Lantern.Reference.Address} (_hx : ¬stack e x)
    (w : Within (inner a (tmp g e)).out 16 x) : Writable a x := w

theorem parentFrame (_chosen : g = decide (a.preset = .minimal)) (_h : Layout g e a c) (_v : Valid e m a)
    {n : Lantern.Reference.Memory} (f : Frame g e m mem (packed g e m a))
    (post : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → n x = mem.read x)
    (x : Lantern.Reference.Address) (nw : ¬Writable a x) (ns : ¬stack e x) : n x = m x :=
  (post x nw).trans (f.outside x ns)

end Lantern.Proofs.X86_64.CheckpointBlock
