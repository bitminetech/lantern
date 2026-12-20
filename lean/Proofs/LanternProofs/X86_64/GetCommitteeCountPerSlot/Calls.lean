import LanternProofs.X86_64.GetCommitteeCountPerSlot.Program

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



theorem callSites (pr : Preset) (c : Calls) :
    instrAt pr c (seedSite pr) = some ⟨.call (.rel c.seed),5⟩ ∧
    instrAt pr c (keySite pr) = some ⟨.call (.rel c.key),5⟩ ∧
    instrAt pr c (findSite pr) = some ⟨.call (.rel c.find),5⟩ := by
  cases pr <;> exact ⟨rfl,rfl,rfl⟩

theorem operandBytes (pr : Preset) (c : Calls) (j : Fin 4) :
    (linkedBytes pr c).data[106+j.val]! = UInt8.ofNat (c.seed.toNat >>> (8*j.val)) ∧
    (linkedBytes pr c).data[131+j.val]! = UInt8.ofNat (c.key.toNat >>> (8*j.val)) ∧
    (linkedBytes pr c).data[316+j.val]! = UInt8.ofNat (c.find.toNat >>> (8*j.val)) := by
  have size : 515 ≤ length pr := by cases pr <;> decide
  simp (disch := simp only [linkedBytes,Array.size_ofFn]; omega) only [getElem!_pos]
  simp only [linkedBytes, Array.getElem_ofFn]
  simp (disch := omega) only [ite_eq_left,ite_eq_right,
    show 106+j.val-106 = j.val by omega, show 131+j.val-131 = j.val by omega,
    show 316+j.val-316 = j.val by omega, and_self]

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
