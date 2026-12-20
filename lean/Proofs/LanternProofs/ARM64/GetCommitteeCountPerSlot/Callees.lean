import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Resume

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



variable {a : Args} {m b : Lantern.Reference.Memory} {q : Nat}

theorem callSeed {e : Lantern.Proofs.ARM64.lantern_get_seed.SeedEnv} (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8)
    (domain : u32At b (q+32) = 1)
    (ad : Lantern.ARM64.lantern_get_seed.machine.admissible e b (seedArgs a q)) :
    ∃ (f : State) (tr : List Event),
      DWalk e.prog e.mkEvent 0 e.state f tr ∧ f.status = .Running ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      Returned e f ∧
      Lantern.Reference.GetSeed.spec.Guarantees .arm64 Lantern.ARM64.lantern_get_seed.stepBound
        (stack e) b (seedArgs a q) (project e f tr) ∧
      (((f.readReg64 (argReg 0)).toNat = 0 ∧ Digest m f.mem.read8 a q) ∨
       ((f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have ent : Lantern.Reference.GetSeed.spec.entry b (seedArgs a q) := seedEntry (b := b) he l
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.ARM64.lantern_get_seed.equal e b (seedArgs a q) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  obtain ⟨tr,walk,rfl⟩ := hx
  have p := Lantern.Proofs.ARM64.lantern_get_seed.resume ent ad walk
  exact ⟨f,tr,walk,walk.alive,p.1,p.2,ret,g,digestOfSeed he hs ep domain g.result⟩

theorem callKey {e : Env} (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8)
    (d : Digest m b a q)
    (ad : Lantern.ARM64.lantern_committee_key.machine.admissible e b (keyArgs m a q)) :
    ∃ (f : State) (tr : List Event),
      DWalk e.prog e.mkEvent 0 e.state f tr ∧ f.status = .Running ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      Returned e f ∧
      Lantern.Reference.CommitteeKey.spec.Guarantees .arm64 Lantern.ARM64.lantern_committee_key.stepBound
        (stack e) b (keyArgs m a q) (project e f tr) ∧
      ((f.readReg64 (argReg 0)).toNat = 0 ∧ Key m f.mem.read8 a q) := by
  have ent : Lantern.Reference.CommitteeKey.spec.entry b (keyArgs m a q) := keyEntry he l hs ep
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.ARM64.lantern_committee_key.equal e b (keyArgs m a q) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  obtain ⟨tr,walk,rfl⟩ := hx
  have p := keyResume ent ad walk
  exact ⟨f,tr,walk,walk.alive,p.1,p.2,ret.1,g,keyComplete he hs d g.result⟩

theorem callFind {e : Env} (c : Cache m a) (l : Local a q)
    (query : Query m b a (q+96))
    (ad : Lantern.ARM64.lantern_committee_find.machine.admissible e b (probe a (q+96))) :
    ∃ (f : State) (tr : List Event),
      DWalk e.prog e.mkEvent 0 e.state f tr ∧ f.status = .Running ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      Returned e f ∧
      Lantern.Reference.CommitteeFind.spec.Guarantees .arm64 Lantern.ARM64.lantern_committee_find.stepBound
        (stack e) b (probe a (q+96)) (project e f tr) ∧
      ((f.readReg64 (argReg 0)).toNat = 0 ∧ HoldsU64 f.mem.read8 (q+96+128) (CommitteeFind.ref b (probe a (q+96)))) := by
  have ent : Lantern.Reference.CommitteeFind.spec.entry b (probe a (q+96)) := probeEntry c l query
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.ARM64.lantern_committee_find.equal e b (probe a (q+96)) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  obtain ⟨tr,walk,rfl⟩ := hx
  have p := Lantern.ARM64.CommitteeFind.resume ent ad walk
  exact ⟨f,tr,walk,walk.alive,p.1,p.2,ret.1,g,g.result⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
