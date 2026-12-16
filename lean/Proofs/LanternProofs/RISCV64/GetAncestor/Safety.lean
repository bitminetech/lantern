import LanternProofs.RISCV64.GetAncestor.Access


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

theorem depthOK (g : Bool) (e : Env) (tr : List Event)
    (all : ∀ x ∈ tr, x.sp = e.cpu.reg 2 ∨ x.sp = low g e) : stackUse e tr ≤ depth g := by
  have sub : (e.cpu.reg 2 - low g e).toNat = depth g := by
    unfold low
    rw [show ∀ p d : Addr, p - (p-d) = d by intro p d;bv_omega]
    cases g <;> rfl
  have fold (xs : List Nat) (z : Nat) (hz : z ≤ depth g) (hx : ∀ x ∈ xs, x ≤ depth g) :
      xs.foldl max z ≤ depth g := by
    induction xs generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      exact ih _ (Nat.max_le.mpr ⟨hz, (hx x (List.mem_cons_self ..))⟩)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  apply fold _ _ (Nat.zero_le _)
  intro n hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  rcases all x hx with eq|eq
  · rw [eq,BitVec.sub_self];exact Nat.zero_le _
  · rw [eq,sub];exact Nat.le_refl _

theorem wrapperSP (g : Bool) (e : Env) (a : Args) (l : Site) (b : Bool) (x : Event)
    (hx : x ∈ preLog g e a l ∨ x ∈ afterLog g e a b) :
    x.sp = e.cpu.reg 2 ∨ x.sp = low g e := by
  cases g <;> cases b <;>
    simp only [preLog,afterLog,hitLog,missLog,lastLog,ite_true,Bool.false_eq_true,↓reduceIte,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    (rcases hx with hx|hx <;>
      repeat' first | (subst x; first | exact Or.inl rfl | exact Or.inr rfl)
                    | rcases hx with hx|hx)

theorem safety (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pr : Pre g e m a l u s) :
    calls e (trace g e m a l u s) = ["lantern_ancestor"] ∧
    stackUse e (trace g e m a l u s) ≤ depth g ∧
    (trace g e m a l u s).length ≤ stepBound m a := by
  have ent := (prepared h.chosen v he pr.cells).2
  have leaf := Ancestor.safety (child e l a u s) _ _ ent
  refine ⟨?_,?_,?_⟩
  · have silent : calls e (subLog g e a l u s) = [] := leaf.silent
    have pre : calls e (preLog g e a l) = ["lantern_ancestor"] := by
      cases g <;> simp [calls,preLog,h.name]
    have post : calls e (afterLog g e a (completed m a)) = [] := by
      cases g <;> cases hc : completed m a <;> rfl
    simp only [trace,calls,List.filterMap_append] at *
    rw [pre,silent,post];rfl
  · apply depthOK
    intro x hx
    simp only [trace,List.mem_append] at hx
    rcases hx with start|middle|last
    · exact wrapperSP g e a l (completed m a) x (.inl start)
    · exact Or.inr ((leaf.sp x middle).trans pr.sp)
    · exact wrapperSP g e a l (completed m a) x (.inr last)
  · have sub : (subLog g e a l u s).length ≤ 7 * (inner a (tmp g e)).size + 11 := leaf.steps
    rw [size] at sub
    have start : (preLog g e a l).length ≤ 14 := by cases g <;> simp [preLog]
    have last : (afterLog g e a (completed m a)).length ≤ 9 := by
      cases g <;> cases hc : completed m a <;> simp [afterLog,hitLog,missLog,lastLog]
    simp only [trace,List.length_append,stepBound]
    omega

end Lantern.Proofs.RISCV64.GetAncestor
