import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Equal


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

open Lantern.X86_64.Ancestor (imageBytes)
set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x583950
  let dest : Val := 0x583900
  let bs := linkedBytes true (dest - (base + addr 32))
  let args : Args := ⟨.minimal, .gloas, 0x20038, 0x24000, 0x28000, 0x30000, 2552, 1⟩
  let mem : Mem := ((((((((((((((((({ bytes := (mkCodeMem base bs).bytes ++ (mkCodeMem dest (imageBytes .minimalG)).bytes } : Mem)).write 0x20038 248).write 0x20039 9).write 0x20140 176).write 0x20141 8).write 0x20148 1).write 0x20150 248).write 0x20151 9).write 0x20938 255).write 0x20939 255).write 0x2093a 255).write 0x2093b 255).write 0x2093c 255).write 0x2093d 255).write 0x2093e 255).write 0x2093f 255).write 0x24008 2
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.store)).set .rsi (addr args.node)).set .rdx
      (addr args.slot)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let aux : Contract.Env := ⟨base,47,fun _ => none,fun _ => True,
    True, fun _ => "lantern_ancestor", c, ⟨fun _ => True, fun q => ¬(q - dest).toNat < 69, fun _ => True⟩, 40, 0⟩
  let e : Contract.Env := {aux with
    fetch := fetch true aux args dest
    loaded := fun mem => bytesLoaded bs base mem ∧ bytesLoaded (imageBytes .minimalG) dest mem}
  have layout : Layout true e args dest := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl,by decide,?_,?_,rfl,rfl⟩
    · intro q hq
      exact ⟨trivial,trivial,fun q => q hq⟩
    · intro q hq
      change (q - 0x583950#64).toNat < 47 at hq
      change ¬(q - 0x583900#64).toNat < 69
      bv_omega
  have ent : Entry mem.read args := by
    refine ⟨?_,by decide +kernel⟩
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  have hload : e.loaded mem := by
    exact ⟨⟨by decide, by decide⟩,⟨by decide, by decide⟩⟩
  have hstack (q : Val) (h : stack e q) : 0xffe8 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 40#64)).toNat < 40 at h
    rw [show (0x10008#64 + 8 - 40#64 : Val) = 0xffe8#64 from rfl] at h
    bv_omega
  refine ⟨⟨e,dest⟩,mem.read,args,ent,true,layout,?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by rfl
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
             stackPerm := ?_
             readPerm := fun _ _ => trivial
             writePerm := ?_ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x583950#64).toNat < 47)
        bv_omega
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 16 p ∨ Within 0x28000 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 16 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 16 p at hp
      unfold Within at hp
      change ¬((p - 0x583950#64).toNat < 47)
      bv_omega


    · intro q hq
      have := hstack q hq
      refine ⟨trivial,?_⟩
      change ¬(q - 0x583900#64).toNat < 69
      bv_omega
    · intro q hq
      change Within 0x30000 16 q at hq
      unfold Within at hq
      refine ⟨trivial,?_⟩
      change ¬(q - 0x583900#64).toNat < 69
      bv_omega

end Lantern.Proofs.X86_64.CheckpointBlock
