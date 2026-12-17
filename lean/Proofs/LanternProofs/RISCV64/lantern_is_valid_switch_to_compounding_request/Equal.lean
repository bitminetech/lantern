import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_is_valid_switch_to_compounding_request.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsValidSwitchToCompoundingRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option linter.unusedSimpArgs false

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)) :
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

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x + i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem Safe.io {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (w : Bool) (p n : Nat)
    (perm : ∀ j, j < n → if w then Writable a (addr p + addr j) else Readable a (addr p + addr j)) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,[⟨w,addr p,n⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  cases w
  · exact .inr ⟨p,n,perm,rfl⟩
  · exact .inl ⟨p,n,perm,rfl⟩
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



private theorem compareSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    {yes no : List Event} {fuel : Nat} (n k x y : Nat)
    (px : ∀ j < 4*n, Readable a (addr x+addr j)) (py : ∀ j < 4*n, Readable a (addr y+addr j))
    (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (compareLog e m yes no n k x y) (fuel+3*n) := by
  induction n generalizing k x y with
  | zero => exact hy
  | succ n ih =>
    have cont := ih (k+12) (x+4) (y+4)
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact px _ (by omega))
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact py _ (by omega))
    have tail : Safe e a (if u32At m x = u32At m y then
        compareLog e m yes no n (k+12) (x+4) (y+4) else no) (fuel+3*n) := by
      split
      · exact cont
      · exact hn.raise (by omega)
    rw [compareLog]
    exact ((((tail.skip (k+8)).io (k+4) false y 4
      (fun j hj => py j (by omega))).io k false x 4 (fun j hj => px j (by omega))).raise (by omega))

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have stop : Safe e a (noLog e a) 4 := ((((nil.skip 468).skip 464).io 460 true (a.out) 8 (fun j hj => (by rw [← BitVec.ofNat_add];exact addrIn he.outFit hj))).skip 456)
  have accept : Safe e a (yesLog e a) 4 := ((((nil.skip 440).skip 436).io 432 true (a.out) 8 (fun j hj => (by rw [← BitVec.ofNat_add];exact addrIn he.outFit hj))).skip 428)
  have check (i : Nat) (hi : i < a.count) : Safe e a (checkLog e m a i) 31 := by
    have hc := he.range hi
    have ex : Safe e a (exitLog e m a i) 7 := by
      unfold exitLog
      split
      · exact (((accept.skip 424).skip 420).io 416 false (cursor a i+112) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      · exact (((stop.skip 424).skip 420).io 416 false (cursor a i+112) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have act : Safe e a (activeLog e m a i) 11 := by
      unfold activeLog
      split
      · exact ((((stop.skip 412).io 408 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 404).io 400 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by decide)
      · exact ((((ex.skip 412).io 408 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 404).io 400 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have ad : Safe e a (compareLog e m (activeLog e m a i) (noLog e a) 5 340 a.request (cursor a i+60)) 26 :=
      compareSafe 5 340 _ _ (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) act (stop.raise (by decide))
    unfold checkLog
    split
    · exact (((((ad.skip 336).skip 332).skip 328).skip 324).io 320 false (cursor a i+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    · exact (((((stop.skip 336).skip 332).skip 328).skip 324).io 320 false (cursor a i+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by decide)
  have iter (n i : Nat) (ct : i+n = a.count) : Safe e a (loopLog e m a i n) (39+40*n) := by
    induction n generalizing i with
    | zero => exact (stop.skip 172).raise (by decide)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have tail := ih (i+1) (by omega)
      have adv : Safe e a (advanceLog e (loopLog e m a (i+1) n)) (39+40*n+3) :=
        (((tail.skip 452).skip 448).skip 444)
      have cmp := compareSafe (m := m) 12 176 (a.request+20) (cursor a i)
        (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
        ((check i hi).raise (v := 39+40*n+3) (by omega)) adv
      exact (cmp.skip 172).raise (by omega)
  have tail := iter a.count 0 (by omega)
  have start : Safe e a (startLog e m a) (39+40*a.count+7) :=
    (((((((tail.skip 168).io 164 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 160).io 156 false (headAt a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 152).skip 148).skip 144)
  exact (compareSafe (m := m) 12 0 (a.request+20) (a.request+68)
    (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    start (stop.raise (by omega))).raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd _ (List.mem_range.mp hj)
  · exact hd _ (List.mem_range.mp hj)



private theorem compareSame {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p)
    (n k x y : Nat) (px : ∀ j < 4*n, Readable a (addr x+addr j))
    (py : ∀ j < 4*n, Readable a (addr y+addr j))
    {yes no yes' no' : List Event} (hy : yes = yes') (hn : no = no') :
    compareLog e₁ m₁ yes no n k x y = compareLog e₂ m₂ yes' no' n k x y := by
  induction n generalizing k x y with
  | zero => exact hy
  | succ n ih =>
    have cont := ih (k+12) (x+4) (y+4)
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact px _ (by omega))
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact py _ (by omega))
    have eq (p : Nat) (per : ∀ j < 4*(n+1), Readable a (addr p+addr j)) :
        u32At m₁ p = u32At m₂ p := by
      apply readCongr
      intro j hj
      exact hm _ (by have h := per j (by omega);rw [← BitVec.ofNat_add] at h;exact h) (fun h => h)
    rw [compareLog,compareLog,cont,eq x px,eq y py,hn]
    simp only [quiet,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by


  have hb := he.bounds
  have no : noLog e₁ a = noLog e₂ a := by simp only [noLog,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have check (i : Nat) (hi : i < a.count) : checkLog e₁ m₁ a i = checkLog e₂ m₂ a i := by
    have hc := he.range hi
    have eq (p w : Nat) (bound : a.state ≤ p ∧ p+w ≤ a.state+a.extent) :
        readLE m₁ p w = readLE m₂ p w := by
      apply readCongr
      intro j hj
      exact hm _ (Or.inl (by unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun h => h)
    have pre : u8At m₁ (cursor a i+48) = u8At m₂ (cursor a i+48) := by
      rw [← low,← low,u64At,u64At,eq _ _ (by omega)]
    have act : activeLog e₁ m₁ a i = activeLog e₂ m₂ a i := by
      simp only [activeLog,exitLog,yesLog,noLog,u64At,eq (cursor a i+104) 8 (by omega),
        eq (cursor a i+112) 8 (by omega),quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1] <;> rfl
    have cmp := compareSame hp hm 5 340 a.request (cursor a i+60)
      (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) act no
    rw [checkLog,checkLog,cmp,pre,no]
    simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have loop (n i : Nat) (ct : i+n = a.count) : loopLog e₁ m₁ a i n = loopLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,no,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have adv : advanceLog e₁ (loopLog e₁ m₁ a (i+1) n) = advanceLog e₂ (loopLog e₂ m₂ a (i+1) n) := by
        rw [advanceLog,advanceLog,ih (i+1) (by omega)]
        simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
      have cmp := compareSame hp hm 12 176 (a.request+20) (cursor a i)
        (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (check i hi) adv
      rw [loopLog,loopLog,cmp]
      simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have start : startLog e₁ m₁ a = startLog e₂ m₂ a := by
    rw [startLog,startLog,loop _ _ (by omega)]
    simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  exact compareSame hp hm 12 0 (a.request+20) (a.request+68)
    (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) start no

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) : stackUse e (footprint e m a) = 0 := by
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

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => False.elim h, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e m a) at hc
  rw [(safety e m a he).silent] at hc
  exact (List.not_mem_nil hc).elim

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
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
abbrev ControlTrace := Lantern.Reference.IsValidSwitchToCompoundingRequest.ControlTrace machine controlExecution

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

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.minimal,.electra,0x80190000,0x80198100,0x80198000,0x8000,0x8000,0,#[]⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 472 then linkedByte .minimal (p.toNat - 0x8018f280)
  else
  if p = 0x80190001 then 128 else
  if p = 0x80191129 then 128 else
  0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.request else if i = 12 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 472
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 472 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 472 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 472 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 472, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 472 by omega]
  have ent : Entry wMemory wArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  refine ⟨(wEnv), (wMemory), wArgs, ent, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change Writable wArgs q at hq
      have hw : Within 0x80198000 8 q := hq
      unfold Within at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 472 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x8000 q ∨ Within 0x80198100 116 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw : Within 0x80198000 8 q := hq
      unfold Within at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request

namespace Lantern.RISCV64.lantern_is_valid_switch_to_compounding_request

abbrev machine := Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.stepBound

theorem equal : Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.equal

theorem publicTrace : Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request.controlTrace

end Lantern.RISCV64.lantern_is_valid_switch_to_compounding_request
