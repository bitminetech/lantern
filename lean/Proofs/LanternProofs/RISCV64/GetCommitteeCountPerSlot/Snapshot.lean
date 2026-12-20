import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Capacity


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

abbrev slot (e : Setup) (j : Nat) := frame e+240+8*j

def savedWord (e : Setup) : Nat → BitVec 64
  | 0 => e.cpu.reg 1
  | 1 => e.cpu.reg 9
  | 2 => e.cpu.reg 18
  | 3 => e.cpu.reg 19
  | 4 => e.cpu.reg 20
  | 5 => e.cpu.reg 21
  | 6 => e.cpu.reg 22
  | 7 => e.cpu.reg 23
  | 8 => e.cpu.reg 24
  | 9 => e.cpu.reg 25
  | 10 => e.cpu.reg 26
  | _ => 0

structure Snapshot (e : Setup) (m b : Lantern.Reference.Memory) (lo hi : Nat) : Prop where
  before : Before (stack e.env) m b
  word : ∀ j, lo ≤ j → j < hi → u64At b (slot e j) = (savedWord e j).toNat

variable {b₀ b₁ : Lantern.Reference.Memory} {lo hi : Nat}

theorem slotFit (ha : Admitted e m a) (lt : j < 11) : Fits (slot e j) 8 :=
  stackFit ha (by unfold slot;omega) (by unfold slot;omega)

theorem Snapshot.keep (ha : Admitted e m a) (snap : Snapshot e m b₀ lo hi)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (_lt : i < 11)
    (hj : lo ≤ j) (hj' : j < hi) (ne : i ≠ j) (bound : hi ≤ 11) :
    u64At b₁ (slot e j) = (savedWord e j).toNat := by
  have keep := w.kept (slotFit ha (j := j) (by omega)) (by unfold Apart slot;omega)
  exact (sameRead keep).trans (snap.word j hj hj')

theorem Snapshot.add (ha : Admitted e m a) (snap : Snapshot e m b₀ 0 i)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (lt : i < 11) :
    Snapshot e m b₁ 0 (i+1) := by
  refine ⟨w.before snap.before (stacked ha (by unfold slot;omega) (by unfold slot;omega)),?_⟩
  intro j hj hj'
  by_cases same : i = j
  · subst j;exact w.value
  exact snap.keep ha w lt (by omega) (by omega) same (by omega)

def Secured (e : Setup) (s : CPU) :=
  ∀ j, j < 11 → u64At s.mem (slot e j) = (savedWord e j).toNat

theorem Secured.keep (q : Secured e s) (h : Saved e s t) : Secured e t := by
  intro j hj
  exact (sameWord h (by unfold slot;omega) (by unfold slot;omega)).trans (q j hj)

theorem returnTop (ha : Admitted e m a) :
    e.cpu.reg 2 = addr (frame e+336) := by
  have sz := limits ha
  rw [show frame e+336 = (e.cpu.reg 2).toNat by unfold frame top at *;omega,addr,BitVec.ofNat_toNat];rfl


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
