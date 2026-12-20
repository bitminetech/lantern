import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Reload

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


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


set_option maxHeartbeats 6000000
attribute [local irreducible] count seed answer total stride

def Continuation (e : Setup) (s t : State) (l : List Event) :=
  ∀ ⦃f log⦄, DWalk e.env.prog e.env.mkEvent 0 t f log →
    DWalk e.env.prog e.env.mkEvent 1 s f (l++log)

theorem runningStep (p q : Program) (inst : Instr) (s : State) (noSvc : p.svc = noSyscalls)
    (live : (p.evalInst inst s).status = .Running) : p.evalInst inst s = q.evalInst inst s := by
  cases inst <;> try rfl
  rename_i halt imm
  simp only [Program.evalInst,execInstWithSvc,noSvc] at live
  split at live
  · split at live <;> contradiction
  · split at live <;> contradiction

theorem startsLive {p : Program} {d : Nat} {l : List Event}
    (w : DWalk p event d s t l) : s.status = .Running := by
  cases w <;> assumption

theorem liftSeed {b : BitVec 64} {words : List (BitVec 32)} {d : Nat} {l : List Event}
    (w : DWalk (Program.ofWords b words [] Arm64.noSyscalls) event d s t l) :
    DWalk e.env.prog e.env.mkEvent d s t l := by
  have fetchEq (s : State) : (Program.ofWords b words [] Arm64.noSyscalls).fetchMem s.mem s.pc =
      e.env.prog.fetchMem s.mem s.pc := by
    change _ = (Program.ofWords e.layout.entry _).fetchMem s.mem s.pc
    simp [Program.fetchMem,Program.externAt?,Program.hookAtOff?,Program.ofWords]
  induction w with
  | @last s i run fetched isret alive =>
    rw [fetchEq] at fetched
    have eq := runningStep _ e.env.prog i s rfl alive
    rw [eq] at alive ⊢
    exact .last run fetched isret alive
  | @step d s t i evs run fetched inner rest ih =>
    have alive : ((Program.ofWords b words [] Arm64.noSyscalls).evalInst i s).status = .Running :=
      startsLive rest
    rw [fetchEq] at fetched
    rw [runningStep _ e.env.prog i s rfl alive] at ih
    exact .step run fetched inner ih

theorem childCall {l : List Event} {b : BitVec 64} {words : List (BitVec 32)}
    (w : DWalk (Program.ofWords b words [] Arm64.noSyscalls) event 0 s t l) :
    Continuation e s t l := by
  intro f tail rest
  have run : DWalk e.env.prog e.env.mkEvent 0 s t l :=
    liftSeed w
  exact dwalk_shift_bind run rest

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
