import LanternProofs.AddValidatorToRegistry.Post
import LanternProofs.RISCV64.AddValidatorToRegistry.Bounds
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

def machine : Lantern.Contract.Machine Args where
  Env := Contract.Env
  Final := Contract.Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned := fun e f => Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

attribute [local irreducible] routeLimitLog

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 112

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨f,w,rt,sys,res⟩ := execution ha he
  have fr := unchanged he res
  have ok := (boundLimit ha he).1
  refine ⟨⟨f,Contract.project e f.cpu (routeLimitLog e m a),routeLimitLog e m a,ha.1.exec.symm ▸ w,rfl⟩,?_⟩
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
    steps := (boundLimit ha he).2
    effects := rfl },rt,sys⟩
  · dsimp only [spec,Contract.project]
    with_reducible exact res
  · dsimp only [spec,Contract.project]
    with_reducible exact rolled (m:=m) (a:=a) (st:=(f.cpu.reg 10).toNat) (b:=f.cpu.mem) res
  · dsimp only [Contract.project,spec]
    exact Nat.le_trans (stackUse_le_of_all e (routeLimitLog e m a) 0 ok.low) (Nat.le_refl _)




end Lantern.Proofs.RISCV64.AddValidatorToRegistry
