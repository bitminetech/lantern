import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Constructor

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev Row := Nat × Instr × List UInt8
def shiftPc (x : Row) : Row := (313 + x.1,x.2)

theorem table (pr : Profile) : program pr =
    (program pr).take 67 ++ ((lantern_get_validator_from_deposit.program (newCap pr)).map shiftPc ++ (program pr).drop 107) := by
  cases pr <;> rfl

theorem before (pr : Profile) : ((program pr).take 67).all (fun x => x.1 < 313) = true := by
  cases pr <;> rfl

theorem subInstr (pr : Profile) (off : Nat) (op : Instr)
    (h : lantern_get_validator_from_deposit.instrAt (newCap pr) off = some op) : instrAt pr (313+off) = some op := by
  let ok := fun x : Row => x.1 == 313+off
  have absent : ((program pr).take 67).find? ok = none := by
    rw [List.find?_eq_none]
    intro x hx
    have lt := List.all_eq_true.mp (before pr) x hx
    simp only [decide_eq_true_eq] at lt
    simp only [ok,beq_iff_eq];omega
  have pred : ok ∘ shiftPc = fun x : Row => x.1 == off := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [ok,shiftPc,Function.comp]
  unfold lantern_get_validator_from_deposit.instrAt at h
  obtain ⟨r,hr,eq⟩ := Option.map_eq_some_iff.mp h
  change ((program pr).find? ok).map (·.2.1) = _
  rw [table,List.find?_append,absent,List.find?_append,List.find?_map,pred,hr]
  exact congrArg some eq

theorem liftFetch {pr : Profile} {base : Val} {op : Instr}
    (h : fetchAt (lantern_get_validator_from_deposit.imageBytes (newCap pr)) (lantern_get_validator_from_deposit.instrAt (newCap pr))
      (base+addr 313) s = some op) :
    fetchAt (imageBytes pr) (instrAt pr) base s = some op := by
  let off := (s.rip - (base+addr 313)).toNat
  unfold fetchAt at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i i hi
    split at h
    · rename_i yes
      cases h
      obtain ⟨lim,hbytes⟩ := yes
      rw [subSize] at lim
      have delta : (s.rip-base).toNat = 313+off := by
        have eq : s.rip - base = (s.rip - (base+addr 313)) + addr 313 := by
          rw [← BitVec.sub_sub,BitVec.sub_add_cancel]
        rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 313 < 2^64)]
        unfold off;omega
      rw [delta,subInstr pr off _ hi]
      dsimp only
      apply ite_eq_left
      refine ⟨by rw [bodySize];unfold off;omega,?_⟩
      apply List.all_eq_true.mpr
      intro k hk
      have src := List.all_eq_true.mp hbytes k hk
      have sm := List.mem_range.mp hk
      have ok : off+k < 158 := by unfold off;omega
      have ok' : off+k < (lantern_get_validator_from_deposit.imageBytes (newCap pr)).size := by rw [subSize];exact ok
      have ok'' : 313+(off+k) < (imageBytes pr).size := by rw [bodySize];omega
      rw [Nat.add_assoc,getElem!_pos (imageBytes pr) _ ok'',subByte pr _ ok,← getElem!_pos (lantern_get_validator_from_deposit.imageBytes (newCap pr)) _ ok']
      exact src
    · contradiction
  · contradiction

theorem moveRun (ha : admitted e m a) {tr : Log} {f : Cpu}
    (w : Run (enter e s a).fetch t tr f) : Run e.fetch t tr f := by
  rw [ha.1.code]
  induction w with
  | nil => exact .nil _
  | step live got _ ih => exact .step live (liftFetch got) ih

end Lantern.Proofs.X86_64.AddValidatorToRegistry
