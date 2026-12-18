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

structure Bounded (e : Env) (a : Args) (l : List Event) (n : Nat) : Prop where
  safe : Safe e a l
  size : l.length ≤ n
variable {xs ys : List Event} {b d : Nat}
theorem Bounded.join (h : Bounded e a xs b) (g : Bounded e a ys d) :
    Bounded e a (xs++ys) (b+d) :=
  ⟨h.safe.join g.safe,by rw [List.length_append];exact Nat.add_le_add h.size g.size⟩
theorem Bounded.relax (h : Bounded e a xs b) (le : b ≤ d) : Bounded e a xs d :=
  ⟨h.safe,h.size.trans le⟩
theorem Safe.bound {n : Nat} (h : Safe e a xs) (z : xs.length = n) : Bounded e a xs n := ⟨h,z.le⟩
theorem exitSafe0 (ha : admitted e m a) : Bounded e a (exit0 e) 14 :=
  ⟨(quietSafe ha 228).join (restoreSafe ha),le_rfl⟩
theorem exitSafe4 (ha : admitted e m a) : Bounded e a (exit4 e) 15 :=
  ⟨((quietSafe ha 284).join (quietSafe ha 288)).join (restoreSafe ha),le_rfl⟩
theorem exitSafe5 (ha : admitted e m a) : Bounded e a (exit5 e) 15 :=
  ⟨((quietSafe ha 292).join (quietSafe ha 296)).join (restoreSafe ha),le_rfl⟩
theorem exitSafe1 (ha : admitted e m a) : Bounded e a (exit1 e) 15 :=
  ⟨((quietSafe ha 300).join (quietSafe ha 304)).join (restoreSafe ha),le_rfl⟩


end Lantern.Proofs.RISCV64.ComputeCommittee
