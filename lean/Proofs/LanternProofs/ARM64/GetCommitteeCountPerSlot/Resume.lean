import LanternProofs.ARM64.lantern_get_seed.Equal
import LanternProofs.ARM64.lantern_committee_key.Equal
import LanternProofs.ARM64.lantern_committee_find.Equal
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Calls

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


theorem fetchMem_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls).fetchMem m pc =
      (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

theorem evalInst_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls).evalInst inst s =
      (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls).evalInst inst s := rfl

theorem dwalk_ofWords_lift {b1 b2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls) mkEv d s t evs) :
    DWalk (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls) mkEv d s t evs := by
  induction hw with
  | @last s i run fetched isret alive =>
    rw [fetchMem_ofWords_eq b1 b2 w1 w2] at fetched
    rw [evalInst_ofWords_eq b1 b2 w1 w2] at alive ⊢
    exact .last run fetched isret alive
  | @step d s t i evs run fetched inner rest ih =>
    rw [fetchMem_ofWords_eq b1 b2 w1 w2] at fetched
    rw [← evalInst_ofWords_eq b2 b1 w2 w1 i s] at ih
    exact .step run fetched inner ih

theorem dwalk_shift_bind {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d k : Nat} {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv d s m evs1) (w2 : DWalk prog mkEv k m f evs2) :
    DWalk prog mkEv (d + k + 1) s f (evs1 ++ evs2) := by
  induction w1 with
  | @last s i run fetched isret alive =>
    rw [List.singleton_append]
    have hdepth : depthAfter i (0 + k + 1) = k := by
      have hnc : isCall i = false := by cases i <;> simp_all [isReturn, isCall]
      simp [depthAfter, isret, hnc]
    exact .step run fetched (by omega) (by rw [hdepth]; exact w2)
  | @step d s mid i evs run fetched inner rest ih =>
    rw [List.cons_append]
    have hdepth : depthAfter i (d + k + 1) = depthAfter i d + k + 1 := by
      have hsh := depthAfter_shift i d (k + 1) inner
      omega
    exact .step run fetched (by omega) (by rw [hdepth]; exact ih w2)

theorem dwalk_bind0 {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv 0 s m evs1) (w2 : DWalk prog mkEv 0 m f evs2) :
    DWalk prog mkEv 1 s f (evs1 ++ evs2) :=
  dwalk_shift_bind w1 w2


theorem keyResume {e : Env} {m : Lantern.Reference.Memory} {a : CommitteeKey.Args}
    {f : State} {evs : List Event}
    (he : CommitteeKey.Entry m a) (ha : lantern_committee_key.admitted e m a)
    (walk : DWalk e.prog e.mkEvent 0 e.state f evs) :
    (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
    (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  obtain ⟨_,hw,ret,_⟩ := lantern_committee_key.execution e m a he ha
  obtain ⟨rfl,_⟩ := DWalk.unique hw walk
  exact ret.2.2

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
