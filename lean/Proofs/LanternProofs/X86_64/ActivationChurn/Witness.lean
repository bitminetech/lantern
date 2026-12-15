import LanternProofs.X86_64.ActivationChurn.Control
import LanternProofs.X86_64.ActivationChurn.Sample

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem nonVacuity (k : Kind) : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  obtain ⟨en,v,h⟩ := witness k
  exact ⟨sampleEnv k,(wMem k).read,sample,en,v,site,h⟩

end Lantern.Proofs.X86_64.ActivationChurn
