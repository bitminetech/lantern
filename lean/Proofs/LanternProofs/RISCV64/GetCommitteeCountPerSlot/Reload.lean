import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Admit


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


theorem subByte {base : Addr} (ft : Fits base.toNat n)
    (inc : ∀ p, Within base.toNat n p → image e.env p) (lt : i < n) :
    image e.env (base+addr i) := by
  apply inc
  unfold Within
  unfold Fits at ft
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem reload (ha : Admitted e m a) (s : CPU)
    (same : ∀ p, image e.env p → s.mem p = e.cpu.mem p) : Loaded e.layout e.pr s := by
  have ld : Loaded e.layout e.pr e.cpu := ha.entry.imageRead
  refine ⟨{ld.count with loaded := ?_},{ld.key with loaded := ?_},{ld.find with loaded := ?_},?_⟩
  · intro j hj
    exact (same _ (subByte (bodyFit ha) (fun _ => bodyInside ha) (Nat.lt_of_lt_of_le hj (extendsBody _)))).trans
      (ld.count.loaded j hj)
  · intro j hj
    exact (same _ (subByte (keyExtent ha).1 (keyExtent ha).2 hj)).trans (ld.key.loaded j hj)
  · intro j hj
    exact (same _ (subByte (findExtent ha).1 (findExtent ha).2 hj)).trans (ld.find.loaded j hj)
  · exact Lantern.RISCV64.lantern_get_seed.LoadedSeed.of_image_eq
      (e := seedEnv e.layout e.pr e.sail e.cpu) ha.linked ld.seed same

theorem restoreLoaded (ha : Admitted e m a) (before : Before (stack e.env) m s.mem) :
    Loaded e.layout e.pr s :=
  reload ha s fun p hp => (before.code (space ha) hp).trans (ha.entry.memory p).symm

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
