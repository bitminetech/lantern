import LanternProofs.X86_64.ProduceSlashed.Equal
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038,0x20080,0x20100,0x30000,0,[]⟩
  let mem : Mem := { bytes := (mkCodeMem base imageBytes).bytes ++
    (mkCodeMem 0x1090 ProduceInSlashing.imageBytes).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.index)).set .rsi (addr args.records)).set .rdx
      (addr args.length)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let outer : Env := ⟨base,imageBytes.size,fun _ => none,bytesLoaded imageBytes base,
    True,fun _ => "lantern_produce_in_slashing",c,⟨fun _ => True, fun _ => True, fun _ => True⟩,104,0⟩
  let e : Env := {outer with fetch := linkedFetch outer}
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel) | trivial
  have hload : bytesLoaded imageBytes base mem := ⟨by decide, by decide⟩
  have inner : bytesLoaded ProduceInSlashing.imageBytes (target e) mem := ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0xffa8 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 104#64)).toNat < 104 at h
    bv_omega
  have apart : ∀ q, innerCode e q → ¬stack e q ∧ ¬Within args.out 8 q := by
    intro q h
    change (q - 0x1090#64).toNat < 95 at h
    have lo : q.toNat < 0x1100 := by bv_omega
    exact ⟨fun hs => by have := hstack q hs;omega,by change ¬Within 0x30000 8 q;unfold Within;omega⟩
  refine ⟨e,mem.read,args,ent,⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,inner,apart,fun _ _ => ⟨trivial,trivial⟩,rfl⟩,?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e,outer,c]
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20080 0 p ∨ Within 0x20100 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.ProduceSlashed
