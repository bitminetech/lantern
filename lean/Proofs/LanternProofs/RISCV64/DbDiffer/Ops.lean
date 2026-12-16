import LanternProofs.RISCV64.DbDiffer.Ready

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem readyAligned (ha : admitted e m a) {i : Nat} (h : Ready e i u s)
    (imm : BitVec 13) (j : Nat) (sum : addr i + imm.signExtend 64 = addr j)
    (lim : j < 104) (even : j%2=0) : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1 := by
  have pl := h.code ha
  have := pl.aligned
  apply access0_of_mod2
  rw [h.pc,pcAt,BitVec.add_assoc,sum,pcNat pl lim]
  omega

end Lantern.Proofs.RISCV64.DbDiffer
