import LanternProofs.X86_64.lantern_checkpoint_is.Equal
import LanternModels.X86_64.lantern_finalized_is_ancestorImage
import LanternReference.FinalizedIsAncestor

namespace Lantern.X86_64.lantern_finalized_is_ancestor

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CheckpointIs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_checkpoint_is (imageBytes instrAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Both expansions of CHECKPOINT_TEST have identical code for each preset.
The two entry points are placed at independent bases. -/
theorem sameProgram :
  lantern_finalized_is_ancestor.bytes0 = lantern_checkpoint_is.bytes0 ∧
  lantern_finalized_is_ancestor.bytes1 = lantern_checkpoint_is.bytes1 ∧
  lantern_finalized_is_ancestor.relocations0 = lantern_checkpoint_is.relocations0 ∧
  lantern_finalized_is_ancestor.relocations1 = lantern_checkpoint_is.relocations1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

abbrev machine := Lantern.Proofs.X86_64.lantern_checkpoint_is.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_checkpoint_is.stepBound

theorem equal : FinalizedIsAncestor.spec.Equal .x86_64 stepBound machine :=
  FinalizedIsAncestor.liftEqual Lantern.Proofs.X86_64.lantern_checkpoint_is.equal

theorem publicTrace : FinalizedIsAncestor.spec.PublicTrace machine :=
  FinalizedIsAncestor.liftPublic Lantern.Proofs.X86_64.lantern_checkpoint_is.publicTrace

theorem controlTrace : FinalizedIsAncestor.ControlTrace machine Lantern.Proofs.X86_64.lantern_checkpoint_is.controlExecution := by
  intro a b m n args f g pcs qs he hf
  exact Lantern.Proofs.X86_64.lantern_checkpoint_is.controlTrace a b m n args f g pcs qs he.1 hf.1

private theorem bodySize (p : Shape) : (imageBytes p).size = 116 := by cases p <;> decide

theorem nonVacuity : ∃ e m a, FinalizedIsAncestor.spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal, .gloas, 0x20038, 0x24000, 0x20078, 0x30000, 2552, 1⟩
  let mem : Mem := (((((((((((((((mkCodeMem base (imageBytes .minimalG)).write 0x20038 248).write 0x20039 9).write 0x20140 176).write 0x20141 8).write 0x20148 1).write 0x20150 248).write 0x20151 9).write 0x20938 255).write 0x20939 255).write 0x2093a 255).write 0x2093b 255).write 0x2093c 255).write 0x2093d 255).write 0x2093e 255).write 0x2093f 255
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.store)).set .rsi (addr args.node)).set .rdx
      (addr args.slot)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalG).size, fetchAt (imageBytes .minimalG) (instrAt .minimalG) base, bytesLoaded (imageBytes .minimalG) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimalG) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ⟨ent,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 8 p ∨ Within 0x20078 40 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_finalized_is_ancestor
