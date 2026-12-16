import LanternProofs.RISCV64.AppendPendingDeposit.Witness

noncomputable section
namespace Lantern.Proofs.RISCV64.AppendPendingDeposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)




variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}

private def Safe (e : Env) (a : Args) (ev : Event) : Prop :=
  ev.sp = e.cpu.reg 2 ∧ ev.target = none ∧
  ∀ x ∈ ev.accesses, ∀ p ∈ x.addresses, if x.write then Writable a p else Readable a p

private def SafeLog (e : Env) (a : Args) (es : List Event) : Prop :=
  ∀ ev ∈ es, Safe e a ev

theorem quietSafe (e : Env) (a : Args) (i : Nat) : Safe e a (quiet e i) :=
  ⟨rfl,rfl,by simp [quiet]⟩

theorem readSafe (e : Env) (a : Args) (i p : Nat) (fit : Fits p 8)
    (perm : ∀ q, Within p 8 q → Readable a q) : Safe e a (rd e i p) := by
  refine ⟨rfl,rfl,?_⟩
  intro x hx q hq
  change x ∈ [DataAccess.mk false (addr p) 8] at hx
  rw [List.mem_singleton] at hx;subst x
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact perm _ (addr_within_sub fit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

theorem writeSafe (e : Env) (a : Args) (i p : Nat) (fit : Fits p 8)
    (perm : ∀ q, Within p 8 q → Writable a q) : Safe e a (wr e i p) := by
  refine ⟨rfl,rfl,?_⟩
  intro x hx q hq
  change x ∈ [DataAccess.mk true (addr p) 8] at hx
  rw [List.mem_singleton] at hx;subst x
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact perm _ (addr_within_sub fit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

theorem copySafe (e : Env) (he : Entry m a) (ok : sufficient a)
    (n j : Nat) (bound : j+8*n ≤ 192) : SafeLog e a (copyLog e a j n) := by
  induction n generalizing j with
  | zero =>
    simp [SafeLog,copyLog,quietSafe]
  | succ n ih =>
    rw [copyLog]
    simp only [SafeLog,List.forall_mem_cons,quietSafe,true_and]
    refine ⟨readSafe e a _ _ ?_ ?_,writeSafe e a _ _ (he.storeFits ok (by omega))
      (fun _ => offsetWrite ok (by omega)),ih (j+8) (by omega)⟩
    · have := he.depositFit;unfold Fits at *;omega
    · intro q hq;right;unfold Within at *;omega

theorem allSafe (e : Env) (he : Entry m a) : SafeLog e a (footprint e a) := by
  have fail : SafeLog e a (failLog e a) := by
    simp [SafeLog,failLog,quietSafe]
  have full (valid : allowed a = true) : SafeLog e a (roomLog e a) := by
    simp only [SafeLog,roomLog,List.forall_mem_cons,quietSafe,true_and]
    split
    · rename_i space
      have ok : sufficient a := ⟨valid,space⟩
      simp only [publishLog,List.forall_mem_cons,quietSafe,true_and]
      exact ⟨writeSafe e a _ _ (he.headerFit (by decide : 8+8 ≤ 24)) (fun _ hw => ⟨ok,.inl hw⟩),
        copySafe e he ok 24 0 (by decide)⟩
    · exact fail
  have guards : SafeLog e a (guardLog e a) := by
    unfold guardLog
    split
    · simp only [SafeLog,List.forall_mem_cons,quietSafe,true_and]
      split
      · exact full ((shape_allowed a).mpr (.inr (by assumption)))
      · exact fail
    · exact full ((shape_allowed a).mpr (.inl (by simp [*])))
  simp only [SafeLog,footprint,headerLog,List.forall_mem_cons,quietSafe,true_and]
  exact ⟨readSafe e a _ _ (he.headerFit (by decide : 0+8 ≤ 24)) (fun _ => he.readHeader (by decide : 0+8 ≤ 24)),
    readSafe e a _ _ (he.headerFit (by decide : 8+8 ≤ 24)) (fun _ => he.readHeader (by decide : 8+8 ≤ 24)),
    readSafe e a _ _ (he.headerFit (by decide : 16+8 ≤ 24)) (fun _ => he.readHeader (by decide : 16+8 ≤ 24)),guards⟩

theorem access (e : Env) (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  obtain ⟨ev,hev,hx⟩ := List.mem_flatMap.mp hx
  rw [← beq_iff_eq.mp hw]
  exact (allSafe e he ev hev).2.2 x hx _ hq

theorem callFree (e : Env) (he : Entry m a) : calls e (footprint e a) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro ev hev
  rw [(allSafe e he ev hev).2.1];rfl

theorem stackZero (e : Env) (he : Entry m a) : stackUse e (footprint e a) = 0 := by
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons,List.foldl_cons,h ev (List.mem_cons_self ..),BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ (fun ev hev => (allSafe e he ev hev).1)

theorem lengthCopy (e : Env) (a : Args) (n j : Nat) :
    (copyLog e a j n).length = 6*n+2 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [copyLog,List.length_cons,ih]
    omega

theorem bound (e : Env) (a : Args) : (footprint e a).length ≤ 162 := by
  simp only [footprint,headerLog,guardLog,roomLog,publishLog,failLog,List.length_cons]
  split <;> repeat' first | split | (simp only [List.length_cons,List.length_nil,lengthCopy];decide)

theorem rollback {status : Nat} {f : Lantern.Reference.Memory} (res : result m a status f)
    (frame : ∀ q, ¬Writable a q → f q = m q) (bad : status ≠ Status.OK) (q : Lantern.Reference.Address) :
    f q = m q := by
  apply frame
  intro hw
  rw [result,ite_eq_left hw.1] at res
  exact bad res.1

theorem sameLog {e₁ e₂ : Env} (a : Args) (base : e₁.base = e₂.base)
    (stackEq : e₁.cpu.reg 2 = e₂.cpu.reg 2) : footprint e₁ a = footprint e₂ a := by
  have logs (n j : Nat) : copyLog e₁ a j n = copyLog e₂ a j n := by
    induction n generalizing j with
    | zero => simp only [copyLog,quiet,pcAt,base,stackEq]
    | succ n ih => simp only [copyLog,quiet,rd,wr,pcAt,base,stackEq,ih]
  simp only [footprint,headerLog,guardLog,roomLog,failLog,publishLog,logs,quiet,rd,wr,pcAt,base,stackEq]


end Lantern.Proofs.RISCV64.AppendPendingDeposit
