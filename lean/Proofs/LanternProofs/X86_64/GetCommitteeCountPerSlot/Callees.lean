import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Resume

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



variable {a : Args} {m b : Lantern.Reference.Memory} {q : Nat}

theorem callSeed {e : Lantern.Proofs.X86_64.lantern_get_seed.SeedEnv} (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8)
    (domain : u32At b (q+32) = 1)
    (ad : Lantern.X86_64.lantern_get_seed.machine.admissible e b (seedArgs a q))
    (miss : ∀ s : Cpu, s.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) → e.fetch s = none) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ f.ms = none ∧
      Returned e f ∧
      Lantern.Reference.GetSeed.spec.Guarantees .x86_64 Lantern.X86_64.lantern_get_seed.stepBound
        (stack e) b (seedArgs a q) (Lantern.Proofs.X86_64.lantern_get_seed.fnProject e f tr) ∧
      (((f.regs.get .rax).toNat = 0 ∧ Digest m f.mem.read a q) ∨
       ((f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have ent : Lantern.Reference.GetSeed.spec.entry b (seedArgs a q) := seedEntry (b := b) he l
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.X86_64.lantern_get_seed.equal e b (seedArgs a q) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  obtain ⟨tr,run,cl,rfl⟩ := hx
  have ok : Returned e f := ret
  exact ⟨f,tr,run,cl,liveAfter miss run cl ok.1,ok,g,digestOfSeed he hs ep domain g.result⟩

theorem callKey {e : Env} (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8)
    (d : Digest m b a q)
    (ad : Lantern.X86_64.lantern_committee_key.machine.admissible e b (keyArgs m a q))
    (miss : ∀ s : Cpu, s.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) → e.fetch s = none) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ f.ms = none ∧
      Returned e f ∧
      Lantern.Reference.CommitteeKey.spec.Guarantees .x86_64 Lantern.X86_64.lantern_committee_key.stepBound
        (stack e) b (keyArgs m a q) (project e f tr) ∧
      ((f.regs.get .rax).toNat = 0 ∧ Key m f.mem.read a q) := by
  have ent : Lantern.Reference.CommitteeKey.spec.entry b (keyArgs m a q) := keyEntry he l hs ep
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.X86_64.lantern_committee_key.equal e b (keyArgs m a q) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  obtain ⟨tr,run,cl,rfl⟩ := hx
  have ok : Returned e f := ret.1
  exact ⟨f,tr,run,cl,liveAfter miss run cl ok.1,ok,g,keyComplete he hs d g.result⟩

theorem callFind {e : Env} (c : Cache m a) (l : Local a q)
    (query : Query m b a (q+96))
    (ad : Lantern.X86_64.lantern_committee_find.machine.admissible e b (probe a (q+96)))
    (miss : ∀ s : Cpu, s.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) → e.fetch s = none) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ f.ms = none ∧
      Returned e f ∧
      Lantern.Reference.CommitteeFind.spec.Guarantees .x86_64 Lantern.X86_64.lantern_committee_find.stepBound
        (stack e) b (probe a (q+96)) (project e f tr) ∧
      ((f.regs.get .rax).toNat = 0 ∧ HoldsU64 f.mem.read (q+96+128) (CommitteeFind.ref b (probe a (q+96)))) := by
  have ent : Lantern.Reference.CommitteeFind.spec.entry b (probe a (q+96)) := probeEntry c l query
  obtain ⟨⟨f,r,hx⟩,all⟩ := Lantern.X86_64.lantern_committee_find.equal e b (probe a (q+96)) ent ad
  obtain ⟨g,ret⟩ := all f r hx
  obtain ⟨tr,run,cl,rfl⟩ := hx
  have ok : Returned e f := ret.1
  exact ⟨f,tr,run,cl,liveAfter miss run cl ok.1,ok,g,g.result⟩


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
