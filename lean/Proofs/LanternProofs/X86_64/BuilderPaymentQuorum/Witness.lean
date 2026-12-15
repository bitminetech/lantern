import LanternProofs.X86_64.BuilderPaymentQuorum.Control
import LanternProofs.X86_64.BuilderPaymentQuorum.Sample

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let k := Preset.minimal
  obtain ⟨en,v,h⟩ := witness k rfl
  exact ⟨sampleEnv k,(wMem k).read,sample,en,v,site,h⟩

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
