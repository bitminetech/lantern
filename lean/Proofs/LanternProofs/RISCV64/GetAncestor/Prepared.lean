import LanternProofs.RISCV64.GetAncestor.Frame


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open Lantern.Reference.Ancestor (index target)
variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : Addr} {mem : Lantern.Reference.Memory} {xs : List (Nat × Lantern.Reference.Address)}


theorem slotRead {base : Addr} {cap d : Nat} {val : Addr}
    (fit : Fits base.toNat cap) (hd : d+8 ≤ cap) (saved : Slots base mem xs)
    (slot : (d,val) ∈ xs) :
    read64Mem mem (base + addr d) = val := by
  rw [← address]
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ (location fit hd).2]
  exact saved _ slot

def saved (e : Contract.Env) : List (Nat × Lantern.Reference.Address) := [(0,e.cpu.reg 1)]

def packed (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    List (Nat × Lantern.Reference.Address) :=
  if g then saved e else
    [(16,addr (target m a)),(8,2),(0,addr (index m a)),(40,addr a.out),(48,e.cpu.reg 1)]

theorem prepared (chosen : g = decide (a.fork = .gloas)) (v : Valid g e m a)
    (he : Entry m a) (f : Frame g e m mem (packed g e m a)) :
    Inputs m mem a (tmp g e) ∧ Ancestor.Entry mem (inner a (tmp g e)) := by
  have ok : Inputs m mem a (tmp g e) := by
    cases g
    · have early : a.fork ≠ .gloas := by simpa using chosen.symm
      apply Inputs.pack early (fun q w => f.inputs v _ (.inl w))
      · have eq := f.saved (0,addr (index m a)) (by simp [packed])
        change u64At mem (loc (low false e) 0) = (addr (index m a)).toNat at eq
        simp only [index,target] at eq
        rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] at eq
        exact eq
      · have eq := f.saved (8,2) (by simp [packed])
        change u64At mem (loc (low false e) 8) = 2 at eq
        exact eq
      · have eq := f.saved (16,addr (target m a)) (by simp [packed])
        change u64At mem (loc (low false e) 16) = (addr (target m a)).toNat at eq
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
    (post : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → n x = mem x)
    (x : Lantern.Reference.Address) (nw : ¬Writable a x) (ns : ¬stack e x) : n x = m x :=
  (post x fun w => nw (writeParent chosen v ns w)).trans (f.outside x ns)

end Lantern.Proofs.RISCV64.GetAncestor
