import LanternProofs.RISCV64.lantern_committee_cache_size.Execution

namespace Lantern.RISCV64.lantern_committee_cache_size

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def isReturn : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx n)) => n == 1#5
  | _ => false

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
    [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
    [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx r, _, false, 8)) =>
    [⟨false, s.reg r + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx r, 8)) =>
    [⟨true, s.reg r + imm.signExtend 64, 8⟩]
  | _ => []

def mkEvent (s : CPU) (i : instruction) : Event := ⟨s.pc, s.reg 2#5, accesses s i, none⟩

inductive SailWalk : SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {s : CPU} {m f : SailMachine} {i : instruction} :
      stepScalar.run m = .ok (some i) f → isReturn i = true →
      StateAgrees ramWindowPred f (cpuStep s i) → SailWalk m s f (cpuStep s i) [mkEvent s i]
  | step {s t : CPU} {m m' f : SailMachine} {i : instruction} {events : List Event} :
      stepScalar.run m = .ok (some i) m' → isReturn i = false →
      StateAgrees ramWindowPred m' (cpuStep s i) → SailWalk m' (cpuStep s i) f t events →
      SailWalk m s f t (mkEvent s i :: events)

theorem SailWalk.unique {m f₁ f₂ : SailMachine} {s t₁ t₂ : CPU} {a₁ a₂ : List Event}
    (h₁ : SailWalk m s f₁ t₁ a₁) (h₂ : SailWalk m s f₂ t₂ a₂) :
    f₁ = f₂ ∧ t₁ = t₂ ∧ a₁ = a₂ := by
  induction h₁ generalizing f₂ t₂ a₂ with
  | last hx hy _ =>
    cases h₂ with
    | last hu hv _ => rw [hx] at hu; cases hu; exact ⟨rfl, rfl, rfl⟩
    | step hu hv _ _ => rw [hx] at hu; cases hu; simp [hy] at hv
  | step hx hy _ _ ih =>
    cases h₂ with
    | last hu hv _ => rw [hx] at hu; cases hu; simp [hy] at hv
    | step hu _ _ rest =>
      rw [hx] at hu; cases hu
      obtain ⟨rfl, rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl, rfl⟩

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Admissible (argsList a) 32 (readable m a) (writable m a) e m ∧
  ScalarBoard e.sail ∧ StateAgrees ramWindowPred e.sail e.cpu ∧
  CodePlaced e.base a.preset ∧ CodeLoaded e.base a.preset e.cpu.mem ∧
  e.base.toNat % 4 = 0 ∧ e.textBytes = fetchSize a.preset ∧ e.entryOffset = 0 ∧
  RAMWindow (addr a.validators) 8 ∧ RAMWindow (addr a.size) 8

def exec (e : Env) (f : Final) (run : Lantern.Contract.Run) : Prop :=
  ∃ es, SailWalk e.sail e.cpu f.sail f.cpu es ∧ run = project e f.cpu es

/-- The leaf preserves the link register and every modeled non-GPR register,
including LP64D floating-point registers and fcsr. -/
def returned (e : Env) (f : Final) : Prop :=
  Returned e f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail f.sail

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := exec
  returned := returned
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

end Lantern.RISCV64.lantern_committee_cache_size
