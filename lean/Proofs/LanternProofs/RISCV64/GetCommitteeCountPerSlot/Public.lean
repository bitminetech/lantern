import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Agreement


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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem traceAgreement {e d : Setup} {m b : Lantern.Reference.Memory} {a : Args}
    {f g : Final} {l k : List Event}
    (he : Entry m a) (hf : Entry b a) (ha : Admitted e m a) (hb : Admitted d b a)
    (pub : machine.samePublic e d) (bytes : ∀ p, Readable a p → m p = b p)
    (runf : Walk e.layout e.sail e.cpu f.sail f.cpu l)
    (rung : Walk d.layout d.sail d.cpu g.sail g.cpu k) :
    Paired e d l k := by
  have eq : Related e d := ⟨pub.1,ha.preset.trans hb.preset.symm,pub.2.2.2.2.2.2.2.1⟩
  obtain ⟨_,_,w₁,x,_⟩ := executed ha he
  obtain ⟨_,_,w₂,y,_⟩ := executed hb hf
  rw [(Walk.unique (distinctMix ha) w₁ runf).2.2.symm,(Walk.unique (distinctMix hb) w₂ rung).2.2.symm]
  exact pairExecution ha hb he hf eq (shared he bytes) x y

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m b a f g r v he hf ha hb pub bytes ex ey
  obtain ⟨_,u,rfl⟩ := ex
  obtain ⟨_,w,rfl⟩ := ey
  have h := traceAgreement (e := e) (d := d) (f := f) (g := g) he hf ha hb pub
    (fun p hp => bytes p hp id) u w
  exact ⟨h.data false,h.data true,h.names,rfl,
    by simpa only [Contract.project,List.length_map] using congrArg List.length h.pc⟩

def controlExecution (e : Setup) (f : Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, Walk e.layout e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m b : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry b a →
      machine.admissible e m a → machine.admissible d b a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m b a f g xs ys he hf ha hb pub bytes ex ey
  obtain ⟨_,u,rfl⟩ := ex
  obtain ⟨_,w,rfl⟩ := ey
  exact (traceAgreement (e := e) (d := d) (f := f) (g := g) he hf ha hb pub
    (fun p hp => bytes p hp id) u w).pc

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
