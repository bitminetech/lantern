import LanternProofs.RISCV64.CheckpointBlock.Frame


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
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

def saved (e : Contract.Env) : List (Nat × Lantern.Reference.Address) := [(16,e.cpu.reg 1)]

def packed (_g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    List (Nat × Lantern.Reference.Address) :=
  (0,addr (scaled m a)) :: saved e

theorem prepared (ok : high m a = 0) (v : Valid g e m a)
    (he : Entry m a) (f : Frame g e m mem (packed g e m a)) :
    Inputs m mem a (tmp g e) ∧ Ancestor.Entry mem (inner a (tmp g e)) := by
  have got : Inputs m mem a (tmp g e) := by
    apply inputs he (f.inputs v)
    have eq := f.saved (0,addr (scaled m a)) (by simp [packed])
    change u64At mem (tmp g e) = (addr (scaled m a)).toNat at eq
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
    (post : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → n x = mem x)
    (x : Lantern.Reference.Address) (nw : ¬Writable a x) (ns : ¬stack e x) : n x = m x :=
  (post x nw).trans (f.outside x ns)

end Lantern.Proofs.RISCV64.CheckpointBlock
