import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_apply_withdrawals.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_apply_withdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApplyWithdrawals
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

namespace Legacy
theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (trace e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have done : Safe e a (payLog e m a 0 0) 2 := ((nil.skip 108).skip 104)
  have paySafe (all : allValid a) (n i : Nat) (ct : i+n = a.count) :
      Safe e a (payLog e m a i n) (2+20*n) := by
    induction n generalizing i with
    | zero => exact ((nil.skip 108).skip 104)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have ok := all i hi
      have hc := he.cellBounds ok
      have rest := ih (i+1) (by omega)
      have paid := ((((rest.skip 100).skip 96).skip 92).io 88 true (cell a i) 8 (fun j hj => (by refine ⟨i,hi,ok,?_⟩;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      have deb : Safe e a (readLog e 68 (cell a i) :: readLog e 72 (cursor a i+64) :: quiet e 76 :: quiet e 80 :: (if amount a i ≤ remaining m a i i then writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n else quiet e 84 :: writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n)) (2+20*n+9) := by
        split
        · exact ((((paid.skip 80).skip 76).io 72 false (cursor a i+64) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 68 false (cell a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact (((((paid.skip 84).skip 80).skip 76).io 72 false (cursor a i+64) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 68 false (cell a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      rw [payLog]
      exact (((deb.skip 64).skip 60).io 56 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  have bad : Safe e a (badLog e) 2 := ((nil.skip 116).skip 112)
  have scanSafe (n i : Nat) (ct : i+n = a.count) (checked : validThrough a i) :
      Safe e a (checkLog e m a i n) (3+20*a.count+12*n) := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      have paid := paySafe checked a.count 0 (by omega)
      exact (paid.io 52 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      rw [checkLog]
      by_cases ok : valid a i
      · have rest := ih (i+1) (by omega) (checkedNext checked ok)
        simp only [ite_eq_left ok]
        exact (((((rest.skip 48).skip 44).skip 40).skip 36).io 32 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · simp only [ite_eq_right ok]
        exact ((bad.skip 36).io 32 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  unfold trace stepBound
  split
  · exact ((done.skip 4).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  · have path := scanSafe a.count 0 (by omega) (by intro i hi;omega)
    exact ((((((((path.skip 28).skip 24).io 20 false (balHead a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 16 false (balHead a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 12).skip 8).skip 4).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)

theorem same {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, Readable a p → m₁ p = m₂ p) : trace e₁ m₁ a = trace e₂ m₂ a := by
  have p (n i : Nat) (all : allValid a) (ct : i+n = a.count) : payLog e₁ m₁ a i n = payLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      have eq := sameRemaining he hm (all i (by omega)) i
      rw [payLog,payLog]
      simp only [eq,ih (i+1) (by omega),quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have c (n i : Nat) (checked : validThrough a i) (ct : i+n = a.count) :
      checkLog e₁ m₁ a i n = checkLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      simp only [checkLog,p a.count 0 checked (by omega),readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [checkLog,checkLog]
      by_cases ok : valid a i
      · simp only [ite_eq_left ok,ih (i+1) (checkedNext checked ok) (by omega),quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
      · simp only [ite_eq_right ok,badLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have scan := c a.count 0 (by intro i hi;omega) (by omega)
  simp only [trace,scan,payLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
end Legacy
namespace Gloas
theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (hg : active a) (he : Entry m a) :
    Safe e a (trace e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have hd := he.bBounds hg
  have done : Safe e a (payLog e m a 0 0) 2 := ((nil.skip 156).skip 152)
  have paySafe (all : allValid a) (n i : Nat) (ct : i+n = a.count) :
      Safe e a (payLog e m a i n) (2+20*n) := by
    induction n generalizing i with
    | zero => exact ((nil.skip 156).skip 152)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have ok := all i hi
      have hc := he.cellBounds ok
      have rest := ih (i+1) (by omega)
      have paid := ((((rest.skip 148).skip 144).skip 140).io 136 true (cell a i) 8 (fun j hj => (by refine ⟨i,hi,ok,?_⟩;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      have deb : Safe e a (readLog e 116 (cell a i) :: readLog e 120 (cursor a i+64) :: quiet e 124 :: quiet e 128 :: (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n)) (2+20*n+9) := by
        split
        · exact ((((paid.skip 128).skip 124).io 120 false (cursor a i+64) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 116 false (cell a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact (((((paid.skip 132).skip 128).skip 124).io 120 false (cursor a i+64) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 116 false (cell a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      rw [payLog]
      split
      · exact ((((((((deb.skip 196).skip 192).skip 188).skip 184).skip 180).skip 104).skip 100).io 96 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · exact (((((deb.skip 112).skip 108).skip 104).skip 100).io 96 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  have bad : Safe e a (badLog e) 2 := ((nil.skip 164).skip 160)
  have scanSafe (n i : Nat) (ct : i+n = a.count) (checked : validThrough a i) :
      Safe e a (checkLog e m a i n) (3+20*a.count+12*n) := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      have paid := paySafe checked a.count 0 (by omega)
      exact (paid.io 92 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      rw [checkLog]
      by_cases ok : valid a i
      · have rest := ih (i+1) (by omega) (checkedNext checked ok)
        simp only [ite_eq_left ok]
        split
        · exact ((((((((rest.skip 88).skip 84).skip 80).skip 172).skip 168).skip 72).skip 68).io 64 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact (((((((rest.skip 88).skip 84).skip 80).skip 76).skip 72).skip 68).io 64 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · simp only [ite_eq_right ok]
        split
        · exact ((((((bad.skip 176).skip 172).skip 168).skip 72).skip 68).io 64 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((bad.skip 76).skip 72).skip 68).io 64 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  unfold trace stepBound
  split
  · exact ((done.skip 4).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  · have path := scanSafe a.count 0 (by omega) (by intro i hi;omega)
    exact ((((((((((((((((path.skip 60).skip 56).skip 52).skip 48).skip 44).io 40 false (buildHead a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 36 false (buildHead a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 32).skip 28).skip 24).io 20 false (balHead a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 16 false (balHead a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 12).skip 8).skip 4).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)

theorem same {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, Readable a p → m₁ p = m₂ p) : trace e₁ m₁ a = trace e₂ m₂ a := by
  have p (n i : Nat) (all : allValid a) (ct : i+n = a.count) : payLog e₁ m₁ a i n = payLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      have eq := sameRemaining he hm (all i (by omega)) i
      rw [payLog,payLog]
      simp only [eq,ih (i+1) (by omega),quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have c (n i : Nat) (checked : validThrough a i) (ct : i+n = a.count) :
      checkLog e₁ m₁ a i n = checkLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      simp only [checkLog,p a.count 0 checked (by omega),readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [checkLog,checkLog]
      by_cases ok : valid a i
      · simp only [ite_eq_left ok,ih (i+1) (checkedNext checked ok) (by omega),quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
      · simp only [ite_eq_right ok,badLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have scan := c a.count 0 (by intro i hi;omega) (by omega)
  simp only [trace,scan,payLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
end Gloas
theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint;split
  · next hg => exact Gloas.safe e m a hg he
  · exact Legacy.safe e m a he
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

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  unfold footprint;split
  · exact Gloas.same _he hp (fun q h => _hm q h (fun h => h))
  · exact Legacy.same _he hp (fun q h => _hm q h (fun h => h))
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
    rollback ⟨r.written,r.frame⟩, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.ApplyWithdrawals.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal,.capella,0x80190000,0x80198000,0x8000,24,0x4000,0,0,0,#[]⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 120 then linkedByte .minimalE (p.toNat - 0x8018f280)
  else
  if p = 0x80190001 then 128 else
  if p = 0x80191139 then 64 else
  if p = 0x80198000 then 24 else
  if p = 0x80198008 then 24 else
  0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.list else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 120
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimalE wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 120 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 120 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 120 at hq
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
  have hcode : ∀ i < 120, (wMemory) (base + addr i) = linkedByte .minimalE i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 120 by omega]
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
        writePerm := ?_ }, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change Writable wArgs q at hq
      have hw := ent.written hq
      change Within 0x80190000 0x8000 q at hw
      unfold Within at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 120 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x8000 q ∨ Within 0x80198000 24 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw := ent.written hq
      change Within 0x80190000 0x8000 q at hw
      unfold Within at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_apply_withdrawals

namespace Lantern.RISCV64.lantern_apply_withdrawals

abbrev machine := Lantern.Proofs.RISCV64.lantern_apply_withdrawals.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_apply_withdrawals.stepBound

theorem equal : Lantern.Reference.ApplyWithdrawals.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_apply_withdrawals.equal

theorem publicTrace : Lantern.Reference.ApplyWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_apply_withdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ApplyWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_apply_withdrawals.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_apply_withdrawals.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_apply_withdrawals.controlTrace

end Lantern.RISCV64.lantern_apply_withdrawals
