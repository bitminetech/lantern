import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Local

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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


def perItem (a : Args) := 130 + (600 + 2*(Crypto.RISCV64.callCode 33).length + 2*(Crypto.RISCV64.callCode 37).length)*rounds a.preset
theorem History.bounds {log : List Event} (l : Layout m a) (ha : admitted e m a)
    (h : History e m a j log) (hi : j ≤ width m a) :
    Safe e a log ∧ log.length ≤ perItem a*j := by
  induction h with
  | start =>
    refine ⟨⟨?_,?_,?_⟩,Nat.zero_le _⟩
    · simp [dataBytes]
    · simp
    · simp [calls]
  | @step v t log tail j prior tr ih =>
    obtain ⟨s,b⟩ := ih (by omega)
    refine ⟨s.join (((beforeSafe ha).join (tr.safe ha)).join (afterSafe ha l hi)),?_⟩
    have sub : log.length ≤ 90 + (600 + 2*(Crypto.RISCV64.callCode 33).length + 2*(Crypto.RISCV64.callCode 37).length)*rounds a.preset :=
      (ShuffledIndex.traceBounds tr.entry tr.adm tr.hist).2
    have pre : (beforeChild e).length = 9 := rfl
    have post (x : Nat) : (afterChild e a j x).length = 9 := rfl
    rw [List.length_append,pass,List.length_append,List.length_append,pre,post,Nat.mul_succ]
    unfold perItem at *
    omega


end Lantern.Proofs.RISCV64.ComputeCommittee
