import LanternProofs.ARM64.lantern_zero_deltas.Success

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1700000
attribute [local irreducible] count
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev afterInvalid (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (countBranch e m a) 0 70).advancePC

abbrev invalidJoin (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (afterInvalid e m a).setPC (pc e 21)

abbrev shortJoin (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (capacityBranch e m a) 0 1).advancePC

def invalidEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : List Event :=
  countEvents e m a c ++ [e.mkEvent (inst e c 18) (countBranch e m a),
    e.mkEvent (inst e c 19) (afterInvalid e m a)] ++ returnEvents e c (invalidJoin e m a)

def shortEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : List Event :=
  countEvents e m a c ++ (capacityEvents e m a c ++
    (e.mkEvent (inst e c 20) (capacityBranch e m a) :: returnEvents e c (shortJoin e m a)))

theorem invalidWalk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c)
    (hn : validatorLimit < count m a) :
    DWalk e.prog e.mkEvent 0 e.state (returnedState e (invalidJoin e m a)) (invalidEvents e m a c) := by
  have hl := frameCodeLoaded e m a ha ha.loaded (codeApart e m a ha c hm)
  have h18 : (countBranch e m a).pc = pc e 18 := by
    simp only [countBranch, ite_eq_left hn]
    rfl
  have h19 : (afterInvalid e m a).pc = pc e 19 := pcAdvance e h18
  have hmv : e.prog.evalInst (inst e c 18) (countBranch e m a) = afterInvalid e m a := by
    change e.prog.evalInst (.moveWide .W64 .MOVZ (r 0) 70 0) (countBranch e m a) = _
    rw [moveWide]
    rfl
  have hj : e.prog.evalInst (inst e c 19) (afterInvalid e m a) = invalidJoin e m a := by
    change e.prog.evalInst (.b 8) (afterInvalid e m a) = _
    rw [jumpStep, h19]
    rw [show pc e 19 + 8 = pc e 21 by simp only [pc, BitVec.add_assoc]; rfl]
  have hsuf := returnSuffix e m a ha hm (invalidJoin e m a) ha.running rfl rfl hl
    (frameMemoryCanRead e) (fun _ _ => rfl)
  have hf19 := fetch e hm (s := afterInvalid e m a) hl ⟨19, by decide⟩ h19
  have hf18 := fetch e hm (s := countBranch e m a) hl ⟨18, by decide⟩ h18
  have hr19 : (afterInvalid e m a).status = .Running := ha.running
  have hr18 : (countBranch e m a).status = .Running := ha.running
  have h19run : DWalk e.prog e.mkEvent 0 (afterInvalid e m a) (returnedState e (invalidJoin e m a))
      (e.mkEvent (inst e c 19) (afterInvalid e m a) :: returnEvents e c (invalidJoin e m a)) := by
    apply DWalk.step hr19 hf19 (fun h => Bool.noConfusion h.1)
    rw [hj]
    exact hsuf
  have h18run : DWalk e.prog e.mkEvent 0 (countBranch e m a) (returnedState e (invalidJoin e m a))
      (e.mkEvent (inst e c 18) (countBranch e m a) :: e.mkEvent (inst e c 19) (afterInvalid e m a) ::
        returnEvents e c (invalidJoin e m a)) := by
    apply DWalk.step hr18 hf18 (fun h => Bool.noConfusion h.1)
    rw [hmv]
    exact h19run
  simpa only [invalidEvents, List.append_assoc, List.cons_append, List.nil_append] using (countPrefix e m a ha he hm) 0 _ _ h18run

theorem shortWalk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c)
    (hn : count m a ≤ validatorLimit) (hc : a.extent < required m a) :
    DWalk e.prog e.mkEvent 0 e.state (returnedState e (shortJoin e m a)) (shortEvents e m a c) := by
  have hl := frameCodeLoaded e m a ha ha.loaded (codeApart e m a ha c hm)
  have h20 : (capacityBranch e m a).pc = pc e 20 := by
    simp only [capacityBranch, ite_eq_left hc]
    rfl
  have h21 : (shortJoin e m a).pc = pc e 21 := pcAdvance e h20
  have hmv : e.prog.evalInst (inst e c 20) (capacityBranch e m a) = shortJoin e m a := by
    change e.prog.evalInst (.moveWide .W64 .MOVZ (r 0) 1 0) (capacityBranch e m a) = _
    rw [moveWide]
    rfl
  have hsuf := returnSuffix e m a ha hm (shortJoin e m a) ha.running h21 rfl hl
    (frameMemoryCanRead e) (fun _ _ => rfl)
  have hf20 := fetch e hm (s := capacityBranch e m a) hl ⟨20, by decide⟩ h20
  have hr20 : (capacityBranch e m a).status = .Running := ha.running
  have h20run : DWalk e.prog e.mkEvent 0 (capacityBranch e m a) (returnedState e (shortJoin e m a))
      (e.mkEvent (inst e c 20) (capacityBranch e m a) :: returnEvents e c (shortJoin e m a)) := by
    apply DWalk.step hr20 hf20 (fun h => Bool.noConfusion h.1)
    rw [hmv]
    exact hsuf
  exact (countPrefix e m a ha he hm) 0 _ _ ((capacityPrefix e m a ha he hm hn) 0 _ _ h20run)

end Lantern.Proofs.ARM64.lantern_zero_deltas
