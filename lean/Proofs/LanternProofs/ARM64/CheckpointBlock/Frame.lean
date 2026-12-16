import LanternProofs.ARM64.CheckpointBlock.Program


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def low (g : Bool) (e : Contract.Env) := e.state.sp - addr (depth g)
def tmp (g : Bool) (e : Contract.Env) := loc (low g e) 16

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

theorem lowNat (v : Valid g e m a) :
    (low g e).toNat = (e.state.sp).toNat - depth g := by
  have hr := v.stackRoom
  cases g <;> simp only [low,depth,ite_true,Bool.false_eq_true,↓reduceIte,addr] at * <;> bv_omega

theorem lowFit (v : Valid g e m a) : Fits (low g e).toNat (depth g) := by
  have hr := v.stackRoom
  unfold Fits
  rw [lowNat v]
  cases g <;> simp [depth] at * <;> omega

theorem lowAligned (v : Valid g e m a) : (low g e).toNat % 16 = 0 := by
  have hr := v.stackRoom
  have ha := v.spAligned
  rw [lowNat v]
  cases g <;> simp [depth] at * <;> omega

theorem lowStack (v : Valid g e m a) {q : Lantern.Reference.Address}
    (w : Within (low g e).toNat (depth g) q) : stack e q := by
  unfold stack
  rw [v.stackBytes]
  unfold Within at w
  rw [lowNat v] at w
  have hr := v.stackRoom
  omega

theorem cellIn (v : Valid g e m a) (d : Nat) (hd : d+8 ≤ depth g) (j : Nat) (hj : j < 8) :
    stack e (low g e + addr d + addr j) := by
  apply lowStack v
  rw [← address (low g e) d]
  unfold addr
  rw [← BitVec.ofNat_add]
  apply byte (lowFit v) _ _ hj <;> unfold loc <;> omega

theorem localRoom (v : Valid g e m a) (he : Entry m a) :
    Fits (tmp g e) 8 ∧ tmp g e % 8 = 0 ∧ Apart a.out 16 (tmp g e) 8 := by
  have hf := lowFit v
  have al := lowAligned v
  change Fits _ 32 at hf
  have ff : Fits (tmp g e) 8 := by unfold Fits tmp loc at *; omega
  refine ⟨ff,by unfold tmp loc; omega,BuilderPaymentQuorum.apart_of_not_both_within he.outFits ff
    (by decide) (by decide) ?_⟩
  intro q hq hst
  apply (v.stackApart q (lowStack v ?_)).2.2 hq
  change Within _ 32 _
  unfold Within tmp loc at *
  omega

structure Frame (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory)
    (mem : Arm64.Memory) (xs : List (Nat × Lantern.Reference.Address)) : Prop where
  saved : Slots (low g e) mem.read8 xs
  perm : ∀ q, mem.perm q = e.state.mem.perm q
  lazy : ∀ q, e.state.mem.isLazyFree q = false → mem.isLazyFree q = false
  outside : ∀ q, ¬stack e q → mem.read8 q = m q

theorem Frame.start (v : Valid g e m a) : Frame g e m e.state.mem [] :=
  ⟨by intro x hx; contradiction,fun _ => rfl,fun _ h => h,fun q _ => v.memory q⟩

theorem Frame.write (v : Valid g e m a) (f : Frame g e m mem xs)
    (d : Nat) (hd : d+8 ≤ depth g) (val : BitVec 64)
    (sep : ∀ x ∈ xs, x.1+8 ≤ depth g ∧ (x.1+8 ≤ d ∨ d+8 ≤ x.1)) :
    Frame g e m (mem.write64 (low g e + addr d) val) ((d,val)::xs) := by
  have hf := lowFit v
  have fit := (location hf hd).2
  rw [← address]
  have w : Ancestor.Write mem.read8 (loc (low g e) d) val.toNat
      (mem.write64 (addr (loc (low g e) d)) val).read8 :=
    ⟨⟨val.isLt,readLE_write64 _ _ _ fit⟩,read8_write64_outside _ _ fit _⟩
  refine ⟨f.saved.cons hf hd sep w,fun q => (perm_write64 ..).trans (f.perm q),
    fun q hq => isLazyFree_write64_false _ _ _ _ (f.lazy q hq),?_⟩
  intro q hq
  refine (w.frame q (fun hw => hq (lowStack v ?_))).trans (f.outside q hq)
  unfold Within loc at *
  omega

theorem Frame.inputs (v : Valid g e m a) (f : Frame g e m mem xs) (q : Lantern.Reference.Address)
    (hq : Readable a q) : mem.read8 q = m q :=
  f.outside q fun hs => (v.stackApart _ hs).2.1 hq

end Lantern.Proofs.ARM64.CheckpointBlock
