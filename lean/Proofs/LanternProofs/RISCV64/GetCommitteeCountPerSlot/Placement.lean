import LanternProofs.GetCommitteeCountPerSlot.Layout
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Callees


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


abbrev Ordered (l : Layout) (pr : Preset) :=
  l.Ordered .riscv64 118 172 272 (fetchExtent pr)

def deltas (l : Layout) (pr : Preset) : Calls :=
  ⟨l.seed - (l.entry + addr (seedSite pr)),
   l.key - (l.entry + addr (keySite pr)),
   l.find - (l.entry + addr (findSite pr))⟩

structure Targets (l : Layout) (pr : Preset) : Prop where
  seedEven : l.seed.getLsbD 0 = false
  seedRange : Lantern.RISCV64.lantern_get_seed.signedDisplacement (deltas l pr).seed = (deltas l pr).seed
  keyEven : l.key.getLsbD 0 = false
  keyRange : Lantern.RISCV64.lantern_get_seed.signedDisplacement (deltas l pr).key = (deltas l pr).key
  findEven : l.find.getLsbD 0 = false
  findRange : Lantern.RISCV64.lantern_get_seed.signedDisplacement (deltas l pr).find = (deltas l pr).find

theorem seedTarget (l : Layout) (pr : Preset) (h : Targets l pr) :
    (l.entry + addr (seedSite pr) + Lantern.RISCV64.lantern_get_seed.signedDisplacement (deltas l pr).seed) &&&
      0xfffffffffffffffe#64 = l.seed :=
  reaches _ _ h.seedEven h.seedRange

theorem keyTarget (l : Layout) (pr : Preset) (h : Targets l pr) :
    (l.entry + addr (keySite pr) + Lantern.RISCV64.lantern_get_seed.signedDisplacement (deltas l pr).key) &&&
      0xfffffffffffffffe#64 = l.key :=
  reaches _ _ h.keyEven h.keyRange

theorem findTarget (l : Layout) (pr : Preset) (h : Targets l pr) :
    (l.entry + addr (findSite pr) + Lantern.RISCV64.lantern_get_seed.signedDisplacement (deltas l pr).find) &&&
      0xfffffffffffffffe#64 = l.find :=
  reaches _ _ h.findEven h.findRange

theorem inside (l : Layout) (pr : Preset) (h : Ordered l pr) :
    l.entry.toNat + (fetchExtent pr) + Layout.shaSize .riscv64 ≤ l.base.toNat + l.size := by
  have last := h.last
  have nz : 0 < (fetchExtent pr) := by cases pr <;> decide
  rw [Layout.entry,Layout.atNat h.fit (by omega)]
  omega

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
