import LanternProofs.X86_64.SeenIndex.Agreement

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal, 0x30000, 152⟩
  let stored := [(0, 152), (8, 120), (24, 152), (40, 152), (56, 152), (80, 112), (88, 2), (96, 152)]
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes ++ stored.map (fun (i, b) => (addr (args.seen+i), BitVec.ofNat 8 b)) }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (Regs.set default .rdi (addr args.seen)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    · constructor
      all_goals try unfold Fits
      all_goals decide +kernel
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
  · intro p hp
    change Within 0x30000 152 p at hp
    unfold Within at hp
    have low : p >>> 47 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      change p.toNat / 2^47 = 0
      omega
    simp [canonical,low]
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
      subst i;decide
    · intro i hi
      have h : i = 0 := by change i < 1 at hi; omega
      subst i;rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 134 from rfl]; bv_omega

      · change ¬Readable args p
        change ¬(Within 0x30000 152 p)
        unfold Within
        omega
      · change ¬Writable args p
        change ¬Within 0x30000 152 p
        unfold Within
        omega
    · intro p hp
      change Writable args p at hp
      change Within 0x30000 152 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 134 from rfl];bv_omega

end Lantern.X86_64.SeenIndex
