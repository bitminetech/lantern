import LanternProofs.X86_64.GetAncestor.Frame


namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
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
  if g then saved g e else
    [(0,e.base + addr (resume false)),(24,addr (target m a)),(16,2),(8,addr (index m a)),(48,addr a.out)]

theorem prepared (chosen : g = decide (a.fork = .gloas)) (h : Layout g e a c) (v : Valid e m a)
    (he : Entry m a) (f : Frame g e m mem (packed g e m a)) :
    Inputs m mem.read a (tmp g e) ∧ Ancestor.Entry mem.read (inner a (tmp g e)) := by
  have ok : Inputs m mem.read a (tmp g e) := by
    cases g
    · have early : a.fork ≠ .gloas := by simpa using chosen.symm
      apply Inputs.pack early (fun q w => f.inputs h v _ (.inl w))
      · have eq := f.saved (8,addr (index m a)) (by simp [packed])
        change u64At mem.read (loc (low false e) 8) = (addr (index m a)).toNat at eq
        simp only [index,target] at eq
        rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] at eq
        exact eq
      · have eq := f.saved (16,2) (by simp [packed])
        change u64At mem.read (loc (low false e) 16) = 2 at eq
        exact eq
      · have eq := f.saved (24,addr (target m a)) (by simp [packed])
        change u64At mem.read (loc (low false e) 24) = (addr (target m a)).toNat at eq
        simp only [index,target] at eq
        rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] at eq
        exact eq
    · exact direct he (by simpa using chosen.symm) (f.inputs h v) _
  refine ⟨ok,ok.entry he ?_⟩
  intro ng
  have eq : g = false := by simp [chosen,ng]
  subst eq
  exact localRoom h v he

theorem readParent (chosen : g = decide (a.fork = .gloas)) (h : Layout g e a c) (v : Valid e m a)
    {x : Lantern.Reference.Address} (hx : ¬stack e x)
    (r : Ancestor.Readable (inner a (tmp g e)) x) : Readable a x := by
  apply readSpan _ r
  intro ng w
  have eq : g = false := by simp [chosen,ng]
  subst eq
  apply hx
  apply lowStack h v
  simp only [Within,depth,Bool.false_eq_true,↓reduceIte,tmp,loc] at w ⊢
  omega

theorem writeParent (chosen : g = decide (a.fork = .gloas)) (h : Layout g e a c) (v : Valid e m a)
    {x : Lantern.Reference.Address} (hx : ¬stack e x)
    (w : Within (inner a (tmp g e)).out 16 x) : Writable a x := by
  apply outSpan _ w
  intro ng wt
  have eq : g = false := by simp [chosen,ng]
  subst eq
  apply hx
  apply lowStack h v
  simp only [Within,depth,Bool.false_eq_true,↓reduceIte,tmp,loc] at wt ⊢
  omega

theorem parentFrame (chosen : g = decide (a.fork = .gloas)) (h : Layout g e a c) (v : Valid e m a)
    {n : Lantern.Reference.Memory} (f : Frame g e m mem (packed g e m a))
    (post : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → n x = mem.read x)
    (x : Lantern.Reference.Address) (nw : ¬Writable a x) (ns : ¬stack e x) : n x = m x :=
  (post x fun w => nw (writeParent chosen h v ns w)).trans (f.outside x ns)

end Lantern.Proofs.X86_64.GetAncestor
