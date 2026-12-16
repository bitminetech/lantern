import LanternProofs.RISCV64.CheckpointBlock.Access


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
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

theorem wrapperSP (g : Bool) (e : Env) (a : Args) (l : Site) (x : Event)
    (hx : x ∈ preLog g e a l ∨ x ∈ early g e a ∨ x ∈ lastLog false g e ∨ x ∈ lastLog true g e) :
    x.sp = e.cpu.reg 2 ∨ x.sp = low g e := by
  simp only [preLog,early,lastLog,ite_true,Bool.false_eq_true,↓reduceIte,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  repeat' first | (subst x; first | exact Or.inl rfl | exact Or.inr rfl)
                | rcases hx with hx|hx

theorem safety (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pr : high m a = 0 → Pre g e m a l u s) :
    calls e (trace g e m a l u s) = names m a ∧
    stackUse e (trace g e m a l u s) ≤ depth g ∧
    (trace g e m a l u s).length ≤ stepBound m a := by
  unfold trace names
  split
  · rename_i test
    have pre := pr test
    have ent := (prepared test v he pre.cells).2
    have leaf := Ancestor.safety (child e l a u s) _ _ ent
    refine ⟨?_,?_,?_⟩
    · have silent : calls e (subLog g e a l u s) = [] := leaf.silent
      unfold calls at silent
      simp [calls,List.filterMap_append,preLog,lastLog,silent,h.name]
    · apply depthOK
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with start|middle|last
      · exact wrapperSP g e a l x (.inl start)
      · exact Or.inr ((leaf.sp x middle).trans pre.sp)
      · exact wrapperSP g e a l x (.inr (.inr (.inl last)))
    · have sub : (subLog g e a l u s).length ≤ 7 * a.size + 11 := leaf.steps
      simp [preLog,lastLog,stepBound];omega
  · refine ⟨rfl,?_,?_⟩
    · apply depthOK
      intro x hx
      rcases List.mem_append.mp hx with first|last
      · exact wrapperSP g e a l x (.inr (.inl first))
      · exact wrapperSP g e a l x (.inr (.inr (.inr last)))
    · simp [early,lastLog,stepBound];omega

end Lantern.Proofs.RISCV64.CheckpointBlock
