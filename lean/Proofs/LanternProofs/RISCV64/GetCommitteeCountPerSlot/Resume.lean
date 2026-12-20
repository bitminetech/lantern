import LanternProofs.RISCV64.lantern_get_seed.Equal
import LanternProofs.RISCV64.lantern_committee_key.Equal
import LanternProofs.RISCV64.lantern_committee_find.Equal
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Calls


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


theorem agreement {isRet : instruction → Bool}
    {ds : CPU → instruction → List DataAccess}
    {update : CPU → instruction → CPU}
    {canRead : Addr → Nat → Bool} {u v : SailMachine} {s t : CPU} {evs : List Event}
    (walk : GenericSailWalk isRet ds update canRead u s v t evs) :
    StateAgrees canRead v t := by
  induction walk with
  | last _ _ _ ag => exact ag
  | step _ _ _ _ _ ih => exact ih

theorem keyResume {e : Env} {m : Lantern.Reference.Memory} {a : Lantern.Reference.CommitteeKey.Args}
    {v : SailMachine} {t : CPU} {evs : List Event}
    (he : Lantern.Reference.CommitteeKey.Entry m a) (ha : Lantern.Proofs.RISCV64.lantern_committee_key.admitted e m a)
    (walk : Lantern.Proofs.RISCV64.lantern_committee_key.SailWalk e.canRead e.sail e.cpu v t evs) :
    ScalarBoard v ∧ StateAgrees e.canRead v t := by
  obtain ⟨r⟩ := Lantern.Proofs.RISCV64.lantern_committee_key.replay e m a ha he
  have bd : ScalarBoard e.sail := ha.1.board ▸ ha.2.1.board
  obtain ⟨h,_,_⟩ := GenericSailWalk.unique walk r.walk
  exact ⟨h.symm ▸ bd.of_system r.returnAbi.2,agreement walk⟩

theorem findResume {e : Env} {m : Lantern.Reference.Memory} {a : Lantern.Reference.CommitteeFind.Args}
    {v : SailMachine} {t : CPU} {evs : List Event}
    (he : Lantern.Reference.CommitteeFind.Entry m a) (ha : Lantern.Proofs.RISCV64.CommitteeFind.admitted e m a)
    (walk : Lantern.Proofs.RISCV64.CommitteeFind.SailWalk e.canRead e.sail e.cpu v t evs) :
    ScalarBoard v ∧ StateAgrees e.canRead v t := by
  obtain ⟨r⟩ := Lantern.Proofs.RISCV64.CommitteeFind.replay e m a ha he
  have bd : ScalarBoard e.sail := ha.1.board ▸ ha.2.1.board
  obtain ⟨h,_,_⟩ := GenericSailWalk.unique walk r.walk
  exact ⟨h.symm ▸ bd.of_system r.returnAbi.2,agreement walk⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
