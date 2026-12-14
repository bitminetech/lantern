import LanternProofs.RISCV64.lantern_node_store_slot.Placement
import LanternProofs.RISCV64.lantern_app_store_slot.Equal

namespace Lantern.Proofs.RISCV64.lantern_node_store_slot

open Lantern.Reference Lantern.Reference.NodeStoreSlot

abbrev controlExecution := lantern_app_store_slot.controlExecution

theorem equal : spec.Equal .riscv64 stepBound machine := by
  rw [sameMachine]
  exact equalOfApp lantern_app_store_slot.equal

theorem publicTrace : spec.PublicTrace machine := by
  rw [sameMachine]
  exact lantern_app_store_slot.publicTrace

theorem controlTrace : NodeStoreSlot.ControlTrace machine controlExecution :=
  fun e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂ =>
    lantern_app_store_slot.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁.1 ha₂.1 hp
      (fun p h => hm p h (fun f => f)) hx₁ hx₂

end Lantern.Proofs.RISCV64.lantern_node_store_slot

namespace Lantern.RISCV64.lantern_node_store_slot

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_store_slot.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_store_slot.stepBound

theorem equal : Lantern.Reference.NodeStoreSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_store_slot.equal

theorem publicTrace : Lantern.Reference.NodeStoreSlot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_store_slot.publicTrace

theorem controlTrace : Lantern.Reference.NodeStoreSlot.ControlTrace machine
    Lantern.Proofs.RISCV64.lantern_node_store_slot.controlExecution :=
  Lantern.Proofs.RISCV64.lantern_node_store_slot.controlTrace

end Lantern.RISCV64.lantern_node_store_slot
