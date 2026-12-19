import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Run

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def machine : Lantern.Contract.Machine Args where
  Env := Contract.Env
  Final := Contract.Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned := fun e f => Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1
  samePublic := SamePublic

attribute [local irreducible] trace

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 14*(6*a.validators+41*slots a+12)+1

set_option linter.constructorNameAsVariable false in
theorem rolled {b : Reference.Memory} {st : Nat} (res : Result m a st b)
    (bad : st ≠ 0) : ∀ q, Within a.state a.extent q → b q = m q := by
  unfold Result at res
  split at res
  · exact (bad res.1).elim
  · exact fun q _ => congrFun res.2 q

set_option maxHeartbeats 4500000 in
set_option linter.constructorNameAsVariable false in
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨last,path,sched⟩ := scheduleExists a
  obtain ⟨f,w,rt,res,fr⟩ := run ha he sched
  have ok := safe ha he sched
  refine ⟨⟨f,Contract.project e f.cpu (trace e a last path),trace e a last path,ha.1.exec.symm ▸ w,rfl⟩,?_⟩
  intro g r ex
  change Final at g
  obtain ⟨ys,other,rfl⟩ := ex
  rw [ha.1.exec] at other
  obtain ⟨z1,z2,rfl⟩ := w.unique other
  have same : g = f := by cases g;cases f;exact congr (congrArg Final.mk z1.symm) z2.symm
  subst g
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ _ => fr q nw
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := length e sched
    effects := rfl },rt⟩
  · dsimp only [spec,Contract.project]
    with_reducible exact res
  · dsimp only [spec,Contract.project]
    with_reducible exact rolled (m:=m) (a:=a) (st:=(f.cpu.reg 10).toNat) (b:=f.cpu.mem) res
  · dsimp only [Contract.project,spec]
    exact Nat.le_trans (stackUse_le_of_all e (trace e a last path) 0 ok.low) (Nat.le_refl _)




end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
