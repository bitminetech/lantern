import LanternProofs.RISCV64.StorePrune.Backend
import LanternProofs.StorePrune.Access
import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Scalar

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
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
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}

theorem access0 {x : Addr} (h : x.toNat % 2 = 0) :
    Sail.BitVec.access x 0 = 0#1 := by
  have hb : x[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat,Nat.testBit_zero];simp [h]
  exact congrArg BitVec.ofBool hb


theorem branchEven (h : Ready e i u s) (hi : i < 452) (even : i%2 = 0)
    (off : BitVec 64) (ho : off.toNat % 2 = 0) :
    Sail.BitVec.access (s.pc + off) 0 = 0#1 := by
  apply access0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),h.pc,pcNat h.code hi]
  have := h.code.aligned
  omega

theorem readAllowed (h : Read a p) : Permitted e a ⟨false,addr p,8⟩ :=
  readPerm h.fit h.inside
theorem writeAllowed (h : Write a p) : Permitted e a ⟨true,addr p,8⟩ :=
  writePerm h.fit h.valid

end Lantern.Proofs.RISCV64.StorePrune
