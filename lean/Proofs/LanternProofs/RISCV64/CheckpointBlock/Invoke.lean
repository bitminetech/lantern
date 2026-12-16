import LanternProofs.RISCV64.CheckpointBlock.Enter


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

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}


def subLog (g : Bool) (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  Ancestor.footprint (child e l a u s) s.mem (inner a (tmp g e))

def keptSlots (_g : Bool) (e : Env) (_a : Args) : List (Nat × Addr) :=
  saved e

structure Resume (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (s : CPU) (w : SailMachine) (t : CPU) : Prop where
  board : ScalarBoard w
  view : StateAgrees e.canRead w t
  pc : t.pc = e.base + addr (site g+8)
  sp : t.reg 2#5 = low g e
  kept : Saved e t
  slots : Slots (low g e) t.mem (keptSlots g e a)
  frame : ∀ p, ¬Writable a p → ¬stack e p → t.mem p = m p
  post : Ancestor.Post s.mem (inner a (tmp g e)) (t.reg 10#5).toNat t.mem

theorem restored (_h : Layout g e a l) (v : Valid g e m a)
    (pre : Pre g e m a l u s)
    (fr : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → t.mem x = s.mem x) :
    Slots (low g e) t.mem (keptSlots g e a) := by
  intro x hx
  have ix : x ∈ packed g e m a := List.mem_cons_of_mem _ hx
  have hd : x.1 + 8 ≤ depth g := by simp [keptSlots,saved] at hx;subst x;simp [depth]
  have hf := (location (lowFit v) hd).2
  refine Eq.trans (word hf (Nat.le_refl _) (Nat.le_refl _) ?_) (pre.cells.saved x ix)
  intro p hp
  apply fr
  intro bad
  have st := lowStack v (q := p) (by simp only [Within,loc] at hp ⊢;omega)
  apply (v.stackApart _ st).2.2
  exact bad

theorem invoke (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a) (test : high m a = 0)
    (pre : Pre g e m a l u s) :
    ∃ w t, Resume g e m a s w t ∧ Ancestor.SailWalk e.canRead u s w t (subLog g e a l u s) := by
  have ent := (prepared test v he pre.cells).2
  obtain ⟨r⟩ := Ancestor.replay _ _ _ (enter h v he test pre) ent
  have abi := r.returnAbi.1
  refine ⟨r.final.sail,r.final.cpu,⟨pre.board.of_system r.returnAbi.2,doneView r.walk,
    abi.1.trans pre.ra,(abi.2 2 (by decide)).trans pre.sp,
    fun j hj ne => (abi.2 j hj).trans (pre.kept j hj ne),restored h v pre r.frame,
    parentFrame h.chosen v pre.cells r.frame,r.written,r.frame⟩,r.walk⟩

theorem reload (h : Layout g e a l) (v : Valid g e m a)
    (fr : ∀ p, ¬Writable a p → ¬stack e p → s.mem p = m p) : Loaded g e l s :=
  reloadText h v fun p hp => (fr p (fun w => v.dataApart _ w hp)
    (fun st => (v.stackApart p st).1 hp)).trans (v.memory _).symm

end Lantern.Proofs.RISCV64.CheckpointBlock
