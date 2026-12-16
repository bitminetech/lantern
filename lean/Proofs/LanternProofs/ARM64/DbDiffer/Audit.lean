import LanternProofs.ARM64.DbDiffer.Execute

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

inductive Allowed (a : Args) : DataAccess → Prop where
  | out : Allowed a ⟨true,addr a.out,8⟩
  | state (d w : Nat) (limit : d+w ≤ a.size) : Allowed a ⟨false,addr (a.state+d),w⟩
  | base (d w : Nat) (limit : d+w ≤ a.common) : Allowed a ⟨false,addr (a.base+d),w⟩
  | range (d w : Nat) (limit : d+w ≤ 24) : Allowed a ⟨false,addr (a.range+d),w⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
    Safe e a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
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
  have tail := (nil.skip 31).skip 30
  have write := tail.add 29 [⟨true,addr a.out,8⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact .out)
  exact ((write.skip 28).skip 27).widen (by decide)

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
      · exact (((((((((((((tail.skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).skip 20).base1 19 i (by omega)).skip 18).skip 17).skip 16).state1 15 i (by omega)).skip 14).widen (by omega)
      · exact (((((((((((tail.skip 24).skip 23).skip 22).skip 21).skip 20).base1 19 i (by omega)).skip 18).skip 17).skip 16).state1 15 i (by omega)).skip 14).widen (by omega)
      · exact ((((((((((tail.skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).skip 17).skip 16).state1 15 i (by omega)).skip 14).widen (by omega)
      · exact ((((((((tail.skip 24).skip 23).skip 22).skip 21).skip 17).skip 16).state1 15 i (by omega)).skip 14).widen (by omega)
  have tail := aux (a.stop-a.start) a.start (by omega)
  unfold footprint chooseLog stepBound
  split
  · exact ((((((((tail.skip 13).skip 6).skip 5).skip 4).skip 3).range8 2 16 (by decide)).range8 1 8 (by decide)).range8 0 0 (by decide)).widen (by omega)
  · exact ((((((((((((((safeFinish e a).skip 12).skip 11).base8 10 a.start (by omega)).skip 9).state8 8 a.start (by omega)).skip 7).skip 6).skip 5).skip 4).skip 3).range8 2 16 (by decide)).range8 1 8 (by decide)).range8 0 0 (by decide)).widen (by omega)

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

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨status,out⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)

theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have aux (n i : Nat) : scan e₁ a i n = scan e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,resultLog,finishLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => simp only [scan,roundLog,mergeLog,quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.1,ih]
  simp only [footprint,chooseLog,fastLog,resultLog,finishLog,readLog,quiet,pcAt,aux,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.DbDiffer.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

end Lantern.ARM64.DbDiffer
