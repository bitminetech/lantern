import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Placement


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


def seedLayout (l : Layout) : Lantern.RISCV64.lantern_get_seed.Layout :=
  ⟨l.base,l.shortOffset,l.seedOffset,l.size⟩

open Lantern.RISCV64.lantern_get_seed (LoadedSeed)

def seedEnv (l : Layout) (pr : Preset) (u : SailMachine) (s : CPU) :
    Lantern.RISCV64.lantern_get_seed.SeedEnv :=
  let sl := seedLayout l
  ⟨⟨u,s,l.base,l.size,l.seedOffset,736,
    fun a => if a == sl.mix then "lantern_get_randao_mix"
      else if a == sl.short then "lantern_sha256_short"
      else if a == sl.crypto then "crypto_sha256" else "",
    StateAgrees ramWindowPred u s,ScalarBoard u,RAMWindow l.base l.size,LoadedSeed sl pr s.mem,
    ramWindowPred,ramWindowPred,Lantern.RISCV64.lantern_get_seed.SailWalk sl⟩,l.shortOffset⟩

def keyEnv (l : Layout) (pr : Preset) (u : SailMachine) (s : CPU) : Env :=
  ⟨u,s,l.key,172,0,0,l.names .riscv64,StateAgrees ramWindowPred u s,ScalarBoard u,
    lantern_committee_key.Placed pr ramWindowPred l.key s.mem,
    ∀ p, Within l.key.toNat 172 p → ramWindowPred p 1 = true,
    ramWindowPred,ramWindowPred,lantern_committee_key.SailWalk ramWindowPred⟩
def findEnv (l : Layout) (u : SailMachine) (s : CPU) : Env :=
  ⟨u,s,l.find,272,0,0,l.names .riscv64,StateAgrees ramWindowPred u s,ScalarBoard u,
    Lantern.Proofs.RISCV64.CommitteeFind.Placed ramWindowPred l.find s.mem,
    ∀ p, Within l.find.toNat 272 p → ramWindowPred p 1 = true,
    ramWindowPred,ramWindowPred,Lantern.Proofs.RISCV64.CommitteeFind.SailWalk ramWindowPred⟩

structure Setup where
  layout : Layout
  pr : Preset
  cpu : CPU
  sail : SailMachine

structure Loaded (l : Layout) (pr : Preset) (s : CPU) : Prop where
  count : Placed pr (deltas l pr) ramWindowPred l.entry s.mem
  key : lantern_committee_key.Placed pr ramWindowPred l.key s.mem
  find : Lantern.Proofs.RISCV64.CommitteeFind.Placed ramWindowPred l.find s.mem
  seed : LoadedSeed (seedLayout l) pr s.mem

theorem seedImage {l : Layout} (pr : Preset) (u : SailMachine) (s : CPU)
    (h : Lantern.RISCV64.lantern_get_seed.Placement (seedLayout l)) :
    Lantern.RISCV64.lantern_get_seed.fixEnv (seedEnv l pr u s) pr :=
  ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
