import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Capacity

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

abbrev slot (e : Setup) (j : Nat) := frame e+280+8*j

def savedWord (e : Setup) : Nat → BitVec 64
  | 0 => e.cpu.regs.get .r15
  | 1 => e.cpu.regs.get .r14
  | 2 => e.cpu.regs.get .r13
  | 3 => e.cpu.regs.get .r12
  | 4 => e.cpu.regs.get .rbp
  | 5 => e.cpu.regs.get .rbx
  | 6 => e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  | _ => 0

structure Snapshot (e : Setup) (m b : Lantern.Reference.Memory) (lo hi : Nat) : Prop where
  before : Before (stack e.env) m b
  word : ∀ j, lo ≤ j → j < hi → u64At b (slot e j) = (savedWord e j).toNat

variable {b₀ b₁ : Lantern.Reference.Memory} {lo hi : Nat}

theorem slotFit (ha : Admitted e m a) (lt : j < 7) : Fits (slot e j) 8 :=
  stackFit ha (by unfold slot;omega) (by unfold slot;omega)

theorem Snapshot.keep (ha : Admitted e m a) (snap : Snapshot e m b₀ lo hi)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (_lt : i < 7)
    (hj : lo ≤ j) (hj' : j < hi) (ne : i ≠ j) (bound : hi ≤ 7) :
    u64At b₁ (slot e j) = (savedWord e j).toNat := by
  have keep := w.kept (slotFit ha (j := j) (by omega)) (by unfold Apart slot;omega)
  exact (sameRead keep).trans (snap.word j hj hj')

theorem Snapshot.add (ha : Admitted e m a) (snap : Snapshot e m b₀ (i+1) 7)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (lt : i < 7) :
    Snapshot e m b₁ i 7 := by
  refine ⟨w.before snap.before (stacked ha (by unfold slot;omega) (by unfold slot;omega)),?_⟩
  intro j hj hj'
  by_cases same : i = j
  · subst j;exact w.value
  exact snap.keep ha w lt (by omega) (by omega) same (by omega)

def Secured (e : Setup) (s : Cpu) :=
  ∀ j, j < 7 → u64At s.mem.read (slot e j) = (savedWord e j).toNat

theorem Secured.keep (q : Secured e s) (h : Saved e s t) : Secured e t := by
  intro j hj
  exact (sameWord h (by unfold slot;omega) (by unfold slot;omega)).trans (q j hj)

theorem returnTop (ha : Admitted e m a) :
    e.cpu.regs.get .rsp = addr (frame e+328) := by
  have sz := limits ha
  rw [show frame e+328 = (e.cpu.regs.get .rsp).toNat by unfold frame top at *;omega,addr,BitVec.ofNat_toNat];rfl


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
