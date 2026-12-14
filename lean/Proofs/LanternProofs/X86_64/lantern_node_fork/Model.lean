import LanternModels.X86_64.lantern_node_forkImage
import LanternProofs.X86_64.lantern_app_fork.Program
import LanternReference.NodeFork

noncomputable section

namespace Lantern.Proofs.X86_64.lantern_node_fork

open Lantern.Reference Lantern.Reference.NodeFork
open X86 Lantern.Models Lantern.Models.X86_64.lantern_node_fork
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem sameBytes (p : Preset) : presetBytes p = lantern_app_fork.presetBytes p := by
  cases p <;> decide

theorem encodingMatches (p : Preset) :
    (lantern_app_fork.program p).flatMap (fun row => row.2.2) = (presetBytes p).data.toList := by
  rw [sameBytes]
  exact lantern_app_fork.encodingMatches p

theorem bytesSize (p : Preset) : (presetBytes p).size = 39 := by
  rw [sameBytes]
  exact lantern_app_fork.presetBytes_size p

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  lantern_app_fork.admitted e m a ∧
    e.loaded = bytesLoaded (presetBytes a.preset) e.base ∧
    e.fetch = fetchAt (presetBytes a.preset) (lantern_app_fork.instrAt a.preset) e.base

theorem admitted_iff (e : Env) (m : Memory) (a : Args) :
    admitted e m a ↔ lantern_app_fork.admitted e m a := by
  refine ⟨And.left, fun h => ⟨h, ?_, ?_⟩⟩
  · rw [sameBytes]; exact h.1.loaded
  · rw [sameBytes]; exact h.1.fetch

def machine : Lantern.Contract.Machine Args :=
  { lantern_app_fork.machine with admissible := admitted }

theorem sameMachine : machine = lantern_app_fork.machine := by
  have h : admitted = (lantern_app_fork.machine.admissible :
      Env → Memory → Args → Prop) := by
    funext e m a
    exact propext (admitted_iff e m a)
  simp only [machine, h, lantern_app_fork.machine]

abbrev stepBound := lantern_app_fork.stepBound

end Lantern.Proofs.X86_64.lantern_node_fork
