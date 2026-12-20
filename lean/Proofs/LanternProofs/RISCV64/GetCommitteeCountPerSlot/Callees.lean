import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode0
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode1
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode2
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode3
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode4
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode5
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode6
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode7
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode8
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode9
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode10
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode11
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode12
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode13
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode14
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Decode15
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Resume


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


variable {a : Args} {m b : Lantern.Reference.Memory} {q : Nat}

theorem callSeed {e : Lantern.RISCV64.lantern_get_seed.SeedEnv} (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8)
    (domain : u32At b (q+32) = 1)
    (ad : Lantern.RISCV64.lantern_get_seed.machine.admissible e b (seedArgs a q)) :
    ∃ (v : SailMachine) (f : CPU) (tr : List Event),
      Lantern.RISCV64.lantern_get_seed.SailWalk e.layout e.sail e.cpu v f tr ∧
      ScalarBoard v ∧ StateAgrees ramWindowPred v f ∧
      Returned e ⟨v,f⟩ ∧
      Lantern.Reference.GetSeed.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_get_seed.stepBound
        (stack e) b (seedArgs a q) (project e f tr) ∧
      (((f.reg 10).toNat = 0 ∧ Digest m f.mem a q) ∨
       ((f.reg 10).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have ent : Lantern.Reference.GetSeed.spec.entry b (seedArgs a q) := seedEntry (b := b) he l
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.RISCV64.lantern_get_seed.equal e b (seedArgs a q) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  rcases f with ⟨v,f⟩
  obtain ⟨tr,walk,rfl⟩ := hx
  change e.execRun e.sail e.cpu v f tr at walk
  rw [ad.1.2.2.2.2.2.2.2.2] at walk
  have p := Lantern.RISCV64.lantern_get_seed.resume ent ad walk
  exact ⟨v,f,tr,walk,p.1,p.2,ret,g,digestOfSeed he hs ep domain g.result⟩

theorem callKey {e : Env} (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8)
    (d : Digest m b a q)
    (ad : Lantern.RISCV64.lantern_committee_key.machine.admissible e b (keyArgs m a q)) :
    ∃ (v : SailMachine) (f : CPU) (tr : List Event),
      Lantern.Proofs.RISCV64.lantern_committee_key.SailWalk e.canRead e.sail e.cpu v f tr ∧
      ScalarBoard v ∧ StateAgrees e.canRead v f ∧
      Returned e ⟨v,f⟩ ∧
      Lantern.Reference.CommitteeKey.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_committee_key.stepBound
        (stack e) b (keyArgs m a q) (project e f tr) ∧
      ((f.reg 10).toNat = 0 ∧ Key m f.mem a q) := by
  have ent : Lantern.Reference.CommitteeKey.spec.entry b (keyArgs m a q) := keyEntry he l hs ep
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.RISCV64.lantern_committee_key.equal e b (keyArgs m a q) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  rcases f with ⟨v,f⟩
  obtain ⟨tr,walk,rfl⟩ := hx
  change e.execRun e.sail e.cpu v f tr at walk
  rw [ad.1.execRun] at walk
  have p := keyResume ent ad walk
  exact ⟨v,f,tr,walk,p.1,p.2,ret.1,g,keyComplete he hs d g.result⟩

theorem callFind {e : Env} (c : Cache m a) (l : Local a q)
    (query : Query m b a (q+96))
    (ad : Lantern.RISCV64.lantern_committee_find.machine.admissible e b (probe a (q+96))) :
    ∃ (v : SailMachine) (f : CPU) (tr : List Event),
      Lantern.Proofs.RISCV64.CommitteeFind.SailWalk e.canRead e.sail e.cpu v f tr ∧
      ScalarBoard v ∧ StateAgrees e.canRead v f ∧
      Returned e ⟨v,f⟩ ∧
      Lantern.Reference.CommitteeFind.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_committee_find.stepBound
        (stack e) b (probe a (q+96)) (project e f tr) ∧
      ((f.reg 10).toNat = 0 ∧ HoldsU64 f.mem (q+96+128) (CommitteeFind.ref b (probe a (q+96)))) := by
  have ent : Lantern.Reference.CommitteeFind.spec.entry b (probe a (q+96)) := probeEntry c l query
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.RISCV64.lantern_committee_find.equal e b (probe a (q+96)) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  rcases f with ⟨v,f⟩
  obtain ⟨tr,walk,rfl⟩ := hx
  change e.execRun e.sail e.cpu v f tr at walk
  rw [ad.1.execRun] at walk
  have p := findResume ent ad walk
  exact ⟨v,f,tr,walk,p.1,p.2,ret.1,g,g.result⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
