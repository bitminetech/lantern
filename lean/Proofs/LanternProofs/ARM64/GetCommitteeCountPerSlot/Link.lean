import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Placement

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



def keyProgram (l : Layout) (pr : Preset) :=
  Program.ofWords l.key (lantern_committee_key.instWords pr).toList
def findProgram (l : Layout) :=
  Program.ofWords l.find Lantern.ARM64.CommitteeFind.words.toList
def countProgram (l : Layout) (pr : Preset) :=
  Program.ofWords l.entry (body pr (deltas l pr)).toList

def keyEnv (l : Layout) (pr : Preset) (s : State) : Env :=
  ⟨s,keyProgram l pr,l.key,180,l.names .arm64,event,0,0⟩
def findEnv (l : Layout) (s : State) : Env :=
  ⟨s,findProgram l,l.find,276,l.names .arm64,event,0,0⟩
def seedBase (l : Layout) (s : State) : lantern_get_seed.SeedEnv :=
  ⟨⟨s,Program.ofWords l.seed [],l.base,l.size,l.names .arm64,event,640,l.seedOffset⟩,
    l.shortOffset⟩
def seedEnv (l : Layout) (pr : Preset) (s : State) : lantern_get_seed.SeedEnv :=
  {seedBase l s with
    prog := Program.ofWords l.seed (lantern_get_seed.callerLinkedWords (seedBase l s) pr) [] Arm64.noSyscalls}

structure Setup where
  layout : Layout
  pr : Preset
  state : State

def Setup.env (e : Setup) : Env :=
  ⟨e.state,countProgram e.layout e.pr,e.layout.base,e.layout.size,
    e.layout.names .arm64,event,976,e.layout.entryOffset⟩

structure Loaded (l : Layout) (pr : Preset) (s : State) : Prop where
  count : (countProgram l pr).CodeLoaded s.mem
  key : (keyProgram l pr).CodeLoaded s.mem
  find : (findProgram l).CodeLoaded s.mem
  seed : (seedEnv l pr s).prog.CodeLoaded s.mem
  seedImage : lantern_get_seed.HasImage (seedEnv l pr s) pr

theorem keyImage (l : Layout) (pr : Preset) (s : State) :
    lantern_committee_key.Image (keyEnv l pr s) pr := ⟨rfl,rfl,rfl,rfl⟩

theorem findImage (l : Layout) (s : State) :
    Lantern.ARM64.CommitteeFind.Image (findEnv l s) := ⟨rfl,rfl,rfl,rfl⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
