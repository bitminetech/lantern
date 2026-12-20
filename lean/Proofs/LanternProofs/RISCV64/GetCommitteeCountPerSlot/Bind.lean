import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Reload


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


set_option maxHeartbeats 6000000
attribute [local irreducible] count seed answer total stride

theorem separateCalls (ha : Admitted e m a) :
    e.layout.key ≠ e.layout.seed ∧ e.layout.find ≠ e.layout.seed ∧ e.layout.find ≠ e.layout.key := by
  have fit := ha.layout.fit
  obtain ⟨_,_,_,x,y,z,k⟩ := ha.layout
  have a1 := Layout.atNat fit (by omega : e.layout.seedOffset < e.layout.size)
  have a2 := Layout.atNat fit (by omega : e.layout.keyOffset < e.layout.size)
  have a3 := Layout.atNat fit (by omega : e.layout.findOffset < e.layout.size)
  unfold Layout.seed Layout.key Layout.find
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have := congrArg BitVec.toNat h <;> omega

def Continuation (e : Setup) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (l : List Event) :=
  ∀ ⦃mf sf tail⦄, Walk e.layout v t mf sf tail →
    Walk e.layout u s mf sf (l++tail)

theorem Continuation.join {l k : List Event} (x : Continuation e u s v t l)
    (y : Continuation e v t w r k) : Continuation e u s w r (l++k) := by
  intro mf sf tail z
  rw [List.append_assoc];exact x (y z)

theorem childCall {l : List Event} (here : callee e.layout s.pc)
    (walk : Child e.layout u s v t l) : Continuation e u s v t l :=
  fun _ _ _ rest => .sub here walk rest

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
