import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Equal
import LanternProofs.GetCommitteeCountPerSlot.Shared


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

structure Related (e d : Setup) : Prop where
  base : e.layout = d.layout
  preset : e.pr = d.pr
  sp : e.cpu.reg 2 = d.cpu.reg 2

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}

theorem Related.topEq (h : Related e d) : top e = top d := by unfold top;rw [h.sp]
theorem Related.frameEq (h : Related e d) : frame e = frame d := by unfold frame;rw [h.topEq]
theorem Related.areaEq (h : Related e d) : area e = area d := by unfold area;rw [h.frameEq]

theorem relatedKey (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    {u1 u2 v1 v2 : SailMachine} {s1 s2 f1 f2 : CPU}
    (x : KeyVisit e m a u1 s1 v1 f1 l) (y : KeyVisit d b a u2 s2 v2 f2 k) :
    l = k := by

  have in1 := keyEntry he (room ha he) (x.before.state (space ha) he) (x.before.epoch (space ha) he)
  have in2 := keyEntry hf (room hb hf) (y.before.state (space hb) hf) (y.before.epoch (space hb) hf)
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq,data.argsEq he] at in2 ad2
  have same := Lantern.Proofs.RISCV64.lantern_committee_key.sameFootprintAt
    (e₁ := (keyEnv e.layout e.pr u1 s1)) (e₂ := (keyEnv d.layout d.pr u2 s2))
    (a := keyArgs m a (area e))
    (by change e.layout.key = d.layout.key;rw [eq.base])
    (x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm))
  obtain ⟨r1⟩ := Lantern.Proofs.RISCV64.lantern_committee_key.replay _ _ _ x.receipt.admitted in1
  obtain ⟨r2⟩ := Lantern.Proofs.RISCV64.lantern_committee_key.replay _ _ _ ad2 in2
  exact (GenericSailWalk.unique x.receipt.execution r1.walk).2.2.trans
    (same.trans (GenericSailWalk.unique y.receipt.execution r2.walk).2.2.symm)

theorem relatedFind (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a) (present : a.cache ≠ 0)
    {u1 u2 v1 v2 : SailMachine} {s1 s2 f1 f2 : CPU}
    (x : FindVisit e m a u1 s1 v1 f1 l) (y : FindVisit d b a u2 s2 v2 f2 k) :
    l = k ∧ CommitteeFind.ref s1.mem (probe a (area e+96)) =
      CommitteeFind.ref s2.mem (probe a (area d+96)) := by

  have c := he.cache
  have c' := hf.cache
  rw [ite_eq_right present] at c c'
  have in1 := probeEntry c (room ha he) x.input
  have in2 := probeEntry c' (room hb hf) y.input
  have input := y.input
  rw [← eq.areaEq] at input
  have agree := fun (j : Nat) (lt : j < (probe a (area e+96)).count) =>
    data.hit he c (x.before.cache (space ha) c) (y.before.cache (space hb) c') x.input input (i := j) lt
  refine ⟨?_,by rw [← eq.areaEq];exact resultOfHits agree⟩
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq] at in2 ad2
  have same := Lantern.Proofs.RISCV64.CommitteeFind.sameFootprintAt
    (e₁ := (findEnv e.layout u1 s1)) (e₂ := (findEnv d.layout u2 s2))
    (a := probe a (area e+96)) (m₁ := s1.mem) (m₂ := s2.mem)
    (by change e.layout.find = d.layout.find;rw [eq.base])
    (x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm)) agree
  obtain ⟨r1⟩ := Lantern.Proofs.RISCV64.CommitteeFind.replay _ _ _ x.receipt.admitted in1
  obtain ⟨r2⟩ := Lantern.Proofs.RISCV64.CommitteeFind.replay _ _ _ ad2 in2
  exact (GenericSailWalk.unique x.receipt.execution r1.walk).2.2.trans
    (same.trans (GenericSailWalk.unique y.receipt.execution r2.walk).2.2.symm)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
