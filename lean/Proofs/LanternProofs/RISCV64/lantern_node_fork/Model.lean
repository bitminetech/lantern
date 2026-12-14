import LanternModels.RISCV64.lantern_node_forkImage
import LanternProofs.RISCV64.lantern_app_fork.Program
import LanternReference.NodeFork

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_fork

open Lantern.Reference Lantern.Reference.NodeFork
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_fork
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetRelocations : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

theorem branchRelocations (p : Preset) : presetRelocations p =
    [⟨12, ".local+0x24", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x24", "R_RISCV_BRANCH"⟩,
     ⟨32, ".local+0xc", "R_RISCV_JAL"⟩] := by cases p <;> decide

private def objectByte (p : Preset) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (((presetBytes p).data[i]?).getD 0).toNat

/-- Apply the 24-byte and 12-byte B-type displacements and −20-byte J-type
    displacement to the independently extracted common-object image. -/
def linkedWord (p : Preset) (i : Nat) : BitVec 32 :=
  let w := Lantern.Proofs.RISCV64.Helpers.wordAt (objectByte p) (4 * i)
  match i with
  | 3 => w ||| 0x00000c00
  | 6 => w ||| 0x00000600
  | 8 => w ||| 0xfedff000
  | _ => w

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  ((linkedWord p (i / 4)) >>> (8 * (i % 4))).truncate 8

theorem sameByte (p : Preset) (i : Fin 52) :
    linkedByte p i = lantern_app_fork.linkedByte p i := by cases p <;> decide +revert

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  lantern_app_fork.admitted e m a ∧ ∀ i < 52, e.cpu.mem (e.base + addr i) = linkedByte a.preset i

theorem admitted_iff (e : Env) (m : Memory) (a : Args) :
    admitted e m a ↔ lantern_app_fork.admitted e m a := by
  refine ⟨And.left, fun h => ⟨h, fun i hi => ?_⟩⟩
  have hplaced := h.2.1.placed
  rw [h.1.placed] at hplaced
  rw [sameByte a.preset ⟨i, hi⟩]
  exact hplaced.loaded i hi

def machine : Lantern.Contract.Machine Args :=
  { lantern_app_fork.machine with admissible := admitted }

theorem sameMachine : machine = lantern_app_fork.machine := by
  have h : admitted = (lantern_app_fork.machine.admissible :
      Env → Memory → Args → Prop) := by
    funext e m a
    exact propext (admitted_iff e m a)
  simp only [machine, h, lantern_app_fork.machine]

abbrev stepBound := lantern_app_fork.stepBound

end Lantern.Proofs.RISCV64.lantern_node_fork
