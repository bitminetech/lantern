import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Placement

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



def keyFetch (l : Layout) (pr : Preset) :=
  fetchAt (lantern_committee_key.imageBytes pr) (lantern_committee_key.instrAt pr) l.key
def findFetch (l : Layout) :=
  fetchAt Lantern.X86_64.CommitteeFind.imageBytes Lantern.X86_64.CommitteeFind.instrAt l.find
def countFetch (l : Layout) (pr : Preset) :=
  fetchAt (linkedBytes pr (deltas l pr)) (instrAt pr (deltas l pr)) l.entry

def keyEnv (l : Layout) (pr : Preset) (s : Cpu) (au : Authority) : Env :=
  ⟨l.key,166,keyFetch l pr,bytesLoaded (lantern_committee_key.imageBytes pr) l.key,True,
    l.names .x86_64,s,au,8,0⟩
def findEnv (l : Layout) (s : Cpu) (au : Authority) : Env :=
  ⟨l.find,189,findFetch l,bytesLoaded Lantern.X86_64.CommitteeFind.imageBytes l.find,True,
    l.names .x86_64,s,au,8,0⟩
def seedBase (l : Layout) (s : Cpu) (au : Authority) : lantern_get_seed.SeedEnv :=
  ⟨⟨l.base,l.size,fun _ => none,fun _ => True,True,l.names .x86_64,s,au,736,l.seedOffset⟩,
    l.shortOffset⟩

open lantern_get_seed (combinedFetch dispMix dispSha mixBytes shaShortBytes dispCrypto)
def seedLoad (e : lantern_get_seed.SeedEnv) (pr : Preset) (mem : Mem) :=
  bytesLoaded (lantern_get_seed.linkedBytes pr (dispMix e) (dispSha e))
    (lantern_get_seed.caller e) mem ∧
  bytesLoaded (mixBytes pr) (lantern_get_seed.mix e) mem ∧
  bytesLoaded (shaShortBytes (dispCrypto e)) (lantern_get_seed.short e) mem ∧
  Crypto.X86_64.ImageLoaded (lantern_get_seed.crypto e) mem

def seedEnv (l : Layout) (pr : Preset) (s : Cpu) (au : Authority) : lantern_get_seed.SeedEnv :=
  {seedBase l s au with
    fetch := combinedFetch (seedBase l s au) pr
    loaded := seedLoad (seedBase l s au) pr}

structure Setup where
  layout : Layout
  pr : Preset
  cpu : Cpu
  authority : Authority

def fetch (e : Setup) (s : Cpu) :=
  match (seedEnv e.layout e.pr e.cpu e.authority).fetch s with
  | some i => some i
  | none =>
    match keyFetch e.layout e.pr s with
    | some i => some i
    | none =>
      match findFetch e.layout s with
      | some i => some i
      | none => countFetch e.layout e.pr s

structure Loaded (e : Setup) (mem : Mem) : Prop where
  count : bytesLoaded (linkedBytes e.pr (deltas e.layout e.pr)) e.layout.entry mem
  key : bytesLoaded (lantern_committee_key.imageBytes e.pr) e.layout.key mem
  find : bytesLoaded Lantern.X86_64.CommitteeFind.imageBytes e.layout.find mem
  seed : seedLoad (seedBase e.layout e.cpu e.authority) e.pr mem

def Setup.env (e : Setup) : Env :=
  ⟨e.layout.base,e.layout.size,fetch e,Loaded e,True,e.layout.names .x86_64,
    e.cpu,e.authority,1072,e.layout.entryOffset⟩

theorem keyImage (l : Layout) (pr : Preset) (s : Cpu) (au : Authority) :
    lantern_committee_key.Image (keyEnv l pr s au) pr :=
  ⟨rfl,by cases pr <;> rfl,rfl,rfl,rfl,rfl⟩
theorem findImage (l : Layout) (s : Cpu) (au : Authority) :
    Lantern.X86_64.CommitteeFind.Image (findEnv l s au) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
