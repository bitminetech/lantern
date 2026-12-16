import LanternProofs.RISCV64.DbDiffer.Execute

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

inductive Allowed (a : Args) : DataAccess → Prop where
  | out : Allowed a ⟨true,addr a.out,8⟩
  | state (d w : Nat) (limit : d+w ≤ a.size) : Allowed a ⟨false,addr (a.state+d),w⟩
  | base (d w : Nat) (limit : d+w ≤ a.common) : Allowed a ⟨false,addr (a.base+d),w⟩
  | range (d w : Nat) (limit : d+w ≤ 24) : Allowed a ⟨false,addr (a.range+d),w⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)

theorem Safe.widen {l : List Event} {n k : Nat} (h : Safe e a l n) (le : n ≤ k) : Safe e a l k :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

theorem Safe.state1 {l : List Event} {n : Nat} (h : Safe e a l n) (i d : Nat) (le : d+1 ≤ a.size) :
    Safe e a (byteLog e i (a.state+d) :: l) (n+1) :=
  h.add i _ (fun x hx => by rw [List.mem_singleton.mp hx];exact .state d 1 le)

theorem Safe.state8 {l : List Event} {n : Nat} (h : Safe e a l n) (i d : Nat) (le : d+8 ≤ a.size) :
    Safe e a (readLog e i (a.state+d) :: l) (n+1) :=
  h.add i _ (fun x hx => by rw [List.mem_singleton.mp hx];exact .state d 8 le)

theorem Safe.base1 {l : List Event} {n : Nat} (h : Safe e a l n) (i d : Nat) (le : d+1 ≤ a.common) :
    Safe e a (byteLog e i (a.base+d) :: l) (n+1) :=
  h.add i _ (fun x hx => by rw [List.mem_singleton.mp hx];exact .base d 1 le)

theorem Safe.base8 {l : List Event} {n : Nat} (h : Safe e a l n) (i d : Nat) (le : d+8 ≤ a.common) :
    Safe e a (readLog e i (a.base+d) :: l) (n+1) :=
  h.add i _ (fun x hx => by rw [List.mem_singleton.mp hx];exact .base d 8 le)

theorem Safe.range8 {l : List Event} {n : Nat} (h : Safe e a l n) (i d : Nat) (le : d+8 ≤ 24) :
    Safe e a (readLog e i (a.range+d) :: l) (n+1) :=
  h.add i _ (fun x hx => by rw [List.mem_singleton.mp hx];exact .range d 8 le)

theorem safeFinish (e : Env) (a : Args) : Safe e a (resultLog e a) 5 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 102).skip 100
  have write := tail.add 96 [⟨true,addr a.out,8⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact .out)
  exact (write.skip 92).widen (by decide)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have bounds := he.bounds
  have := he.shorter
  have aux (n i : Nat) (hi : i+n = a.stop) : Safe e a (scan e a i n) (13*n+5) := by
    induction n generalizing i with
    | zero => exact safeFinish e a
    | succ n ih =>
      have tail := ih (i+1) (by omega)
      rw [scan]
      unfold roundLog mergeLog
      by_cases hb : i < a.common <;> by_cases hs : i+1 < a.size <;> simp only [hb,hs,ite_true,ite_false]
      · exact ((((((((((tail.skip 88).skip 84).skip 80).skip 76).skip 72).base1 68 i (by omega)).skip 64).skip 60).state1 56 i (by omega)).skip 52).widen (by omega)
      · exact (((((((((tail.skip 84).skip 80).skip 76).skip 72).base1 68 i (by omega)).skip 64).skip 60).state1 56 i (by omega)).skip 52).widen (by omega)
      · exact (((((((tail.skip 88).skip 84).skip 80).skip 76).skip 60).state1 56 i (by omega)).skip 52).widen (by omega)
      · exact ((((((tail.skip 84).skip 80).skip 76).skip 60).state1 56 i (by omega)).skip 52).widen (by omega)
  have tail := aux (a.stop-a.start) a.start (by omega)
  unfold footprint chooseLog stepBound
  split
  · exact (((((((tail.skip 48).skip 20).skip 16).skip 12).range8 8 16 (by decide)).range8 4 8 (by decide)).range8 0 0 (by decide)).widen (by omega)
  · exact (((((((((((((safeFinish e a).skip 44).skip 40).base8 36 a.start (by omega)).skip 32).state8 28 a.start (by omega)).skip 24).skip 20).skip 16).skip 12).range8 8 16 (by decide)).range8 4 8 (by decide)).range8 0 0 (by decide)).widen (by omega)

theorem subAccess {p n d w j : Nat} (hf : Fits p n) (hd : d+w ≤ n) (hj : j < w) :
    Within p n (addr (p+d) + BitVec.ofNat 64 j) := by
  unfold addr
  rw [← BitVec.ofNat_add,Nat.add_assoc]
  exact byteWithin hf (by omega)
theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  cases hs.accesses _ hx with
  | out => exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  | state d w limit => exact Or.inl (Or.inr (subAccess he.stateFit limit (List.mem_range.mp hj)))
  | base d w limit => exact Or.inl (Or.inl (subAccess he.baseFit limit (List.mem_range.mp hj)))
  | range d w limit => exact Or.inr (subAccess he.rangeFit limit (List.mem_range.mp hj))

theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have aux (n i : Nat) : scan e₁ a i n = scan e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,resultLog,finishLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih => simp only [scan,roundLog,mergeLog,quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,ih]
  simp only [footprint,chooseLog,fastLog,resultLog,finishLog,readLog,quiet,pcAt,aux,hp.1,hp.2.2.2.2.2.2.1]

theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) : stackUse e (footprint e m a) = 0 := by
  have allSp := (safety e m a he).sp
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

attribute [local irreducible] footprint

theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e m a) at hc
  rw [(safety e m a he).silent] at hc
  exact (List.not_mem_nil hc).elim

theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  have same := sameLog he₁ hpub hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,same,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,(safety e₁ m₁ a he₁).silent.trans (safety e₂ m₂ a he₂).silent.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.DbDiffer.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  exact congrArg (List.map Event.pc) (sameLog he₁ hpub hmem)

end Lantern.Proofs.RISCV64.DbDiffer
