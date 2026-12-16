import LanternProofs.X86_64.BuilderPaymentQuorum.Frame
import LanternProofs.X86_64.CheckpointBlock.Program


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

def low (g : Bool) (e : Contract.Env) := e.cpu.regs.get .rsp - addr (depth g - 8)
def tmp (g : Bool) (e : Contract.Env) := loc (low g e) 8

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : Val} {mem : Mem} {xs : List (Nat × Lantern.Reference.Address)}

theorem lowNat (h : Layout g e a c) (v : Valid e m a) :
    (low g e).toNat = (e.cpu.regs.get .rsp).toNat - (depth g - 8) := by
  have hr := v.stackFits
  rw [h.bound] at hr
  cases g <;> simp only [low,depth,ite_true,Bool.false_eq_true,↓reduceIte,addr] at * <;> bv_omega

theorem lowFit (h : Layout g e a c) (v : Valid e m a) : Fits (low g e).toNat (depth g) := by
  have hr := v.stackFits
  rw [h.bound] at hr
  unfold Fits
  rw [lowNat h v]
  cases g <;> simp [depth] at * <;> omega

theorem lowAligned (h : Layout g e a c) (v : Valid e m a) : (low g e).toNat % 16 = 8 := by
  have hr := v.stackFits
  have ha := v.aligned
  rw [h.bound] at hr
  rw [lowNat h v]
  cases g <;> simp [depth] at * <;> omega

theorem lowStack (h : Layout g e a c) (_v : Valid e m a) {q : Lantern.Reference.Address}
    (w : Within (low g e).toNat (depth g) q) : stack e q := by
  have eq : stackLow e = low g e := by
    unfold stackLow low addr; rw [h.bound]
    cases g <;> simp [depth] <;> bv_omega
  unfold stack
  rw [eq,h.bound,BitVec.toNat_sub_of_le w.1]
  unfold Within at w
  omega

theorem cellIn (h : Layout g e a c) (v : Valid e m a) (d : Nat) (hd : d+8 ≤ depth g) (j : Nat) (hj : j < 8) :
    stack e (low g e + addr d + addr j) := by
  apply lowStack h v
  rw [← address (low g e) d]
  unfold addr
  rw [← BitVec.ofNat_add]
  apply byte (lowFit h v) _ _ hj <;> unfold loc <;> omega

theorem localRoom (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) :
    Fits (tmp g e) 8 ∧ tmp g e % 8 = 0 ∧ Apart a.out 16 (tmp g e) 8 := by
  have hf := lowFit h v
  have al := lowAligned h v
  change Fits _ 40 at hf
  have ff : Fits (tmp g e) 8 := by unfold Fits tmp loc at *; omega
  refine ⟨ff,by unfold tmp loc; omega,BuilderPaymentQuorum.apart_of_not_both_within he.outFits ff
    (by decide) (by decide) ?_⟩
  intro q hq hst
  apply (v.stackApart q (lowStack h v ?_)).2.2 hq
  change Within _ 40 _
  unfold Within tmp loc at *
  omega

structure Frame (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory)
    (mem : Mem) (xs : List (Nat × Lantern.Reference.Address)) : Prop where
  saved : Slots (low g e) mem.read xs
  outer : ∀ q : Val, (low g e).toNat + depth g ≤ q.toNat + 8 → mem.read q = e.cpu.mem.read q
  outside : ∀ q, ¬stack e q → mem.read q = m q

theorem Frame.start (_h : Layout g e a c) (v : Valid e m a) : Frame g e m e.cpu.mem [] :=
  ⟨by intro x hx; contradiction,fun _ _ => rfl,fun q _ => v.memory q⟩

theorem Frame.write (h : Layout g e a c) (v : Valid e m a) (f : Frame g e m mem xs)
    (d : Nat) (space : d+16 ≤ depth g) (val : Val)
    (sep : ∀ x ∈ xs, x.1+8 ≤ depth g ∧ (x.1+8 ≤ d ∨ d+8 ≤ x.1)) :
    Frame g e m (mem.writeN (low g e + addr d) val 8) ((d,val)::xs) := by
  have hd : d+8 ≤ depth g := by omega
  have hf := lowFit h v
  have fit := (location hf hd).2
  rw [← address]
  have w : Ancestor.Write mem.read (loc (low g e) d) val.toNat
      (mem.writeN (addr (loc (low g e) d)) val 8).read :=
    ⟨⟨val.isLt,readLE_write8 _ _ _ fit⟩,writeSize_q_unchanged _ _ _ fit⟩
  refine ⟨f.saved.cons hf hd sep w,?_,?_⟩
  · intro q hq
    exact (w.frame _ (by unfold Within loc;omega)).trans (f.outer _ hq)
  intro q hq
  refine (w.frame q (fun hw => hq (lowStack h v ?_))).trans (f.outside q hq)
  unfold Within loc at *
  omega

theorem Frame.inputs (_h : Layout g e a c) (v : Valid e m a) (f : Frame g e m mem xs) (q : Lantern.Reference.Address)
    (hq : Readable a q) : mem.read q = m q :=
  f.outside q fun hs => (v.stackApart _ hs).2.1 hq

end Lantern.Proofs.X86_64.CheckpointBlock
