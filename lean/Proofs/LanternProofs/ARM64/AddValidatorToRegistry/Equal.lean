import LanternProofs.AddValidatorToRegistry.Post
import LanternProofs.ARM64.AddValidatorToRegistry.Bounds
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

def machine : Machine Args where
  Env := Contract.Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

attribute [local irreducible] routeLimitLog

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 112

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨f,w,rt,res⟩ := execution ha he
  have fr := unchanged he res
  have ok := (boundLimit ha he).1
  refine ⟨⟨f,Contract.project e f (routeLimitLog e m a),routeLimitLog e m a,w,rfl⟩,?_⟩
  intro g r ex
  change State at g
  obtain ⟨xs,walk,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique walk w
  refine ⟨?_,rt⟩
  refine {
    result := ?_
    writes := fun p hp => .inl (ok.access true p hp)
    reads := ?_
    unchanged := fun p nw _ _ => fr p nw
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := (boundLimit ha he).2
    effects := rfl }
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact res
  · intro p hp
    exact Or.imp id Or.inl (ok.access false p hp)
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact rolled (m:=m) (a:=a) (st:=(get g 0).toNat) (b:=(show State from g).mem.read8) res
  · exact Nat.le_trans (stackUse_le_of_all e (routeLimitLog e m a) 0 ok.low) (Nat.le_refl _)




end Lantern.Proofs.ARM64.AddValidatorToRegistry
