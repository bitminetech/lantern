import LanternProofs.X86_64.GloasConsolidation.Control
import LanternProofs.X86_64.GloasConsolidation.Sample

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem nonVacuity : ∃ e m, ∃ a : Args, (spec a.preset).entry m a ∧ (machine a.preset).admissible e m a := by
  let k := sample.preset
  obtain ⟨en,v,h⟩ := witness k
  exact ⟨sampleEnv k,(wMem k).read,sample,en,v,site,h⟩

end Lantern.Proofs.X86_64.GloasConsolidation
