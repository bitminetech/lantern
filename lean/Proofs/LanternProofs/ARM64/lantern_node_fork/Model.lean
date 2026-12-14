import LanternModels.ARM64.lantern_node_forkImage
import LanternProofs.ARM64.lantern_app_fork.Equal
import LanternReference.NodeFork

noncomputable section

namespace Lantern.Proofs.ARM64.lantern_node_fork

open Lantern.Reference Lantern.Reference.NodeFork
open Arm64 Lantern.Models Lantern.Models.ARM64.lantern_node_fork
open Lantern.Proofs.ARM64.Contract

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem sameWords (p : Preset) : presetWords p = lantern_app_fork.presetWords p := by
  cases p <;> decide

def program (e : Env) (p : Preset) : Program := .ofWords e.base (presetWords p).toList

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  lantern_app_fork.machine.admissible e m a ∧ e.prog = program e a.preset

theorem admitted_iff (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    admitted e m a ↔ lantern_app_fork.machine.admissible e m a := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  unfold program
  rw [sameWords]
  exact h.1.1

def machine : Lantern.Contract.Machine Args :=
  { lantern_app_fork.machine with admissible := admitted }

theorem sameMachine : machine = lantern_app_fork.machine := by
  have h : admitted = (lantern_app_fork.machine.admissible :
      Env → Lantern.Reference.Memory → Args → Prop) := by
    funext e m a
    exact propext (admitted_iff e m a)
  simp only [machine, h, lantern_app_fork.machine]

abbrev stepBound := lantern_app_fork.stepBound

end Lantern.Proofs.ARM64.lantern_node_fork
