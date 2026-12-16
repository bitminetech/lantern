import LanternProofs.X86_64.BaseReward.Control
import LanternProofs.X86_64.BaseReward.Sample

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨en,v,h⟩ := witness
  exact ⟨sampleEnv,wMem.read,sample,en,v,site,h⟩

end Lantern.Proofs.X86_64.BaseReward
