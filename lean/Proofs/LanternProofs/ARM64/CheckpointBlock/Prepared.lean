import LanternProofs.ARM64.CheckpointBlock.Frame


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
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

def packed (_g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    List (Nat × Lantern.Reference.Address) :=
  (16,addr (scaled m a)) :: saved e

theorem prepared (ok : high m a = 0) (v : Valid g e m a)
    (he : Entry m a) (f : Frame g e m mem (packed g e m a)) :
    Inputs m mem.read8 a (tmp g e) ∧ Ancestor.Entry mem.read8 (inner a (tmp g e)) := by
  have got : Inputs m mem.read8 a (tmp g e) := by
    apply inputs he (f.inputs v)
    have eq := f.saved (16,addr (scaled m a)) (by simp [packed])
    change u64At mem.read8 (tmp g e) = (addr (scaled m a)).toNat at eq
    rwa [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lowLt ok)] at eq
  obtain ⟨fit,al,apart⟩ := localRoom v he
  exact ⟨got,got.entry he fit al apart⟩

theorem readParent (_chosen : g = decide (a.preset = .minimal)) (v : Valid g e m a)
    {x : Lantern.Reference.Address} (hx : ¬stack e x)
    (r : Ancestor.Readable (inner a (tmp g e)) x) : Readable a x := by
  rcases r with st|nd|slot
  · exact .inl st
  · exact .inr (.inl nd)
  · exfalso
    apply hx
    apply lowStack v
    simp only [Within,inner,depth,tmp,loc] at slot ⊢
    omega

theorem writeParent (_chosen : g = decide (a.preset = .minimal)) (_v : Valid g e m a)
    {x : Lantern.Reference.Address} (_hx : ¬stack e x)
    (w : Within (inner a (tmp g e)).out 16 x) : Writable a x := w

theorem parentFrame (_chosen : g = decide (a.preset = .minimal)) (_v : Valid g e m a)
    {n : Lantern.Reference.Memory} (f : Frame g e m mem (packed g e m a))
    (post : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → n x = mem.read8 x)
    (x : Lantern.Reference.Address) (nw : ¬Writable a x) (ns : ¬stack e x) : n x = m x :=
  (post x nw).trans (f.outside x ns)

end Lantern.Proofs.ARM64.CheckpointBlock
