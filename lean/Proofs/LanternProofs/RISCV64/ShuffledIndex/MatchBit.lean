import LanternProofs.RISCV64.ShuffledIndex.Seed

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem matchBit (b : UInt8) (p : Nat) :
    ((b.toBitVec.zeroExtend 64 >>> (p%8) &&& 1#64) = 0#64) ↔
      ((b >>> (p%8).toUInt8 &&& 1) == 1) = false := by
  have test (b : UInt8) (k : Fin 8) :
      ((b.toBitVec.zeroExtend 64 >>> k.val &&& 1#64) = 0#64) ↔
        ((b >>> k.val.toUInt8 &&& 1) == 1) = false := by
    decide +revert
  exact test b ⟨p%8,by omega⟩

end Lantern.Proofs.RISCV64.ShuffledIndex
