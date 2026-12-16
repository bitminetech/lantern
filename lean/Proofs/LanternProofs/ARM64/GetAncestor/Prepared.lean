import LanternProofs.ARM64.GetAncestor.Frame


namespace Lantern.Proofs.ARM64.GetAncestor

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetAncestor Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open Lantern.Reference.Ancestor (index target)
variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}


theorem slotRead {base : BitVec 64} {cap d : Nat} {val : BitVec 64}
    (fit : Fits base.toNat cap) (hd : d+8 ≤ cap) (saved : Slots base mem.read8 xs)
    (slot : (d,val) ∈ xs) :
    mem.read64 (base + addr d) = val := by
  have _ := location fit hd
  rw [← address]
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ (fun _ => rfl)]
  exact saved _ slot

def saved (e : Contract.Env) : List (Nat × Lantern.Reference.Address) := [(8,e.state.readReg64 (argReg 30)),(0,e.state.readReg64 (argReg 29))]

def packed (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    List (Nat × Lantern.Reference.Address) :=
  if g then saved e else
    [(32,addr (target m a)),(24,2),(16,addr (index m a)),(56,addr a.out)] ++ saved e

theorem prepared (chosen : g = decide (a.fork = .gloas)) (v : Valid g e m a)
    (he : Entry m a) (f : Frame g e m mem (packed g e m a)) :
    Inputs m mem.read8 a (tmp g e) ∧ Ancestor.Entry mem.read8 (inner a (tmp g e)) := by
  have ok : Inputs m mem.read8 a (tmp g e) := by
    cases g
    · have early : a.fork ≠ .gloas := by simpa using chosen.symm
      apply Inputs.pack early (fun q w => f.inputs v _ (.inl w))
      · have eq := f.saved (16,addr (index m a)) (by simp [packed,saved])
        change u64At mem.read8 (loc (low false e) 16) = (addr (index m a)).toNat at eq
        simp only [index,target] at eq
        rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] at eq
        exact eq
      · have eq := f.saved (24,2) (by simp [packed,saved])
        change u64At mem.read8 (loc (low false e) 24) = 2 at eq
        exact eq
      · have eq := f.saved (32,addr (target m a)) (by simp [packed,saved])
        change u64At mem.read8 (loc (low false e) 32) = (addr (target m a)).toNat at eq
        simp only [index,target] at eq
        rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] at eq
        exact eq
    · exact direct he (by simpa using chosen.symm) (f.inputs v) _
  refine ⟨ok,ok.entry he ?_⟩
  intro ng
  have eq : g = false := by simp [chosen,ng]
  subst eq
  exact localRoom v he

theorem readParent (chosen : g = decide (a.fork = .gloas)) (v : Valid g e m a)
    {x : Lantern.Reference.Address} (hx : ¬stack e x)
    (r : Ancestor.Readable (inner a (tmp g e)) x) : Readable a x := by
  apply readSpan _ r
  intro ng w
  have eq : g = false := by simp [chosen,ng]
  subst eq
  apply hx
  apply lowStack v
  simp only [Within,depth,Bool.false_eq_true,↓reduceIte,tmp,loc] at w ⊢
  omega

theorem writeParent (chosen : g = decide (a.fork = .gloas)) (v : Valid g e m a)
    {x : Lantern.Reference.Address} (hx : ¬stack e x)
    (w : Within (inner a (tmp g e)).out 16 x) : Writable a x := by
  apply outSpan _ w
  intro ng wt
  have eq : g = false := by simp [chosen,ng]
  subst eq
  apply hx
  apply lowStack v
  simp only [Within,depth,Bool.false_eq_true,↓reduceIte,tmp,loc] at wt ⊢
  omega

theorem parentFrame (chosen : g = decide (a.fork = .gloas)) (v : Valid g e m a)
    {n : Lantern.Reference.Memory} (f : Frame g e m mem (packed g e m a))
    (post : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → n x = mem.read8 x)
    (x : Lantern.Reference.Address) (nw : ¬Writable a x) (ns : ¬stack e x) : n x = m x :=
  (post x fun w => nw (writeParent chosen v ns w)).trans (f.outside x ns)

end Lantern.Proofs.ARM64.GetAncestor
