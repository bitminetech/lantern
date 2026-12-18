import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Bounds
import LanternProofs.RISCV64.ComputeCommittee.Bounded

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


variable {xs : List Event}
theorem sizeBound (he : Entry m a) (ha : admitted e m a) (v : Valid m a)
    (hist : Layout m a → History e m a (width m a) xs) :
    Bounded e a (afterSize e m a xs) (32+perItem a*width m a) := by
  have hd := (sizeSafe ha he).bound (n := 5) rfl
  unfold afterSize
  split
  · rename_i cap
    have l : Layout m a := ⟨he,v,cap⟩
    have body : Bounded e a xs (perItem a*width m a) := ⟨(History.bounds l ha (hist l) le_rfl).1,
      (History.bounds l ha (hist l) le_rfl).2⟩
    have endLoop : Bounded e a (testEvents e) 1 := ⟨(quietSafe ha 156),le_rfl⟩
    have header := (headerSafe ha l).bound (n := 4) rfl
    exact (hd.join (header.join ((body.join endLoop).join (exitSafe0 ha)))).relax (by omega)
  · exact (hd.join (exitSafe1 ha)).relax (by omega)

theorem rangeBound (he : Entry m a) (ha : admitted e m a) (g : Good m a)
    (hist : Layout m a → History e m a (width m a) xs) :
    Bounded e a (afterDivide e m a xs) (42+perItem a*width m a) := by
  have hd := (((((quietSafe ha 96).join (quietSafe ha 100)).join (quietSafe ha 104)).join (quietSafe ha 108)).join (quietSafe ha 112)).bound (n := 5) rfl
  unfold afterDivide
  split
  · rename_i eq
    exact (hd.join (sizeBound he ha (validRange g (.inl eq)) hist)).relax (by omega)
  · have more := hd.join ((quietSafe ha 116).bound (n := 1) rfl)
    unfold afterRange
    split
    · exact (more.join (exitSafe5 ha)).relax (by omega)
    · rename_i le
      exact (more.join (sizeBound he ha (validRange g (.inr (Nat.le_of_not_lt le))) hist)).relax (by omega)

theorem traceBounds (he : Entry m a) (ha : admitted e m a)
    (hist : Layout m a → History e m a (width m a) xs) :
    Bounded e a (expected e m a xs) (stepBound m a) := by
  change Bounded _ _ _ (110+perItem a*width m a)
  have pre := ((preSafe ha he).join (quietSafe ha 76)).bound (n := 20) rfl
  unfold expected
  split
  · exact (pre.join (exitSafe5 ha)).relax (by omega)
  rename_i nz
  have pre2 := pre.join (((quietSafe ha 80).join (quietSafe ha 84)).bound (n := 2) rfl)
  unfold afterCount
  split
  · rename_i ix
    have pre3 := pre2.join (((quietSafe ha 88).join (quietSafe ha 92)).bound (n := 2) rfl)
    unfold afterIndex
    split
    · rename_i ok
      exact (pre3.join (rangeBound he ha ⟨nz,ix,ok⟩ hist)).relax (by omega)
    · exact (pre3.join (exitSafe4 ha)).relax (by omega)
  · exact (pre2.join (exitSafe4 ha)).relax (by omega)


end Lantern.Proofs.RISCV64.ComputeCommittee
