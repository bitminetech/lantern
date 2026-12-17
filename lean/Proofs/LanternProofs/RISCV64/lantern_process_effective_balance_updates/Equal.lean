import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_process_effective_balance_updates.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessEffectiveBalanceUpdates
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

namespace PreFork
theorem safeTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  have done : Safe e a (success e a) 3 := (((nil.skip 196).skip 192).io 188 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
  have err : Safe e a (stop e a) 4 := ((((nil.skip 212).skip 208).io 204 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 200)
  have calcSafe (i : Nat) (hi : i < a.count) (tail : List Event) (k : Nat) (h : Safe e a tail k) :
      Safe e a (changeLog e a i tail) (k+12) := by
    have hr := he.row hi
    have st := (h.io 168 true (cell a i) 8 (fun j hj => (by right;refine ⟨i,hi,?_⟩;rw [← BitVec.ofNat_add];unfold Within cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have wr : Safe e a (writeBack e a i tail) (k+3) := by
      unfold writeBack
      split
      · exact ((st.skip 164).skip 160)
      · exact (st.skip 160).raise (by omega)
    unfold changeLog
    exact (((wr.skip 156).skip 152).skip 148).raise (by omega)
  have pay (n i : Nat) (ct : i+n = a.count) : Safe e a (payLog e a i n) (4+23*n) := by
    induction n generalizing i with
    | zero => exact done.skip 120
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 184).skip 180).skip 176).skip 172)
      have step := calcSafe i hi _ _ tail
      rw [payLog]
      split
      · exact (((((step.skip 136).skip 132).io 128 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 124 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 120).raise (by omega)
      · split
        · exact (((((((step.skip 144).skip 140).skip 136).skip 132).io 128 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 124 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 120).raise (by omega)
        · exact (((((((tail.skip 144).skip 140).skip 136).skip 132).io 128 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 124 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 120).raise (by omega)
  have check (n i : Nat) (ct : i+n = a.count) :
      Safe e a (checkLog e a i n) (8+23*a.count+12*n) := by
    induction n generalizing i with
    | zero => exact (((((pay a.count 0 (by omega)).skip 116).skip 112).skip 108).skip 60).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 104).skip 100).skip 96).skip 92)
      rw [checkLog]
      split
      · split
        · exact ((((((tail.skip 80).skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
        · split
          · exact ((((((((tail.skip 88).skip 84).skip 80).skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
          · exact ((((((((err.skip 88).skip 84).skip 80).skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
      · exact (((((err.skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
  have path := check a.count 0 (by omega)
  unfold stepBound trace
  exact (((((((((((((((path.skip 56).skip 52).skip 48).skip 44).skip 40).skip 36).skip 32).io 28 false (headAt a+8) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 24).io 20 false (headAt a+16) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 16).io 12 false (headAt a) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 8).skip 4).skip 0).raise (by omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : trace e₁ a = trace e₂ a := by
  have p (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,success,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [payLog,payLog,ih]
      simp only [changeLog,writeBack,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have chk (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,p,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [checkLog,checkLog,ih]
      simp only [stop,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [trace,chk,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]

end PreFork
namespace PostFork
theorem safeTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  have done : Safe e a (success e a) 3 := (((nil.skip 220).skip 216).io 212 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
  have err : Safe e a (stop e a) 4 := ((((nil.skip 236).skip 232).io 228 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 224)
  have calcSafe (i : Nat) (hi : i < a.count) (tail : List Event) (k : Nat) (h : Safe e a tail k) :
      Safe e a (changeLog e a i tail) (k+12) := by
    have hr := he.row hi
    have st := (h.io 192 true (cell a i) 8 (fun j hj => (by right;refine ⟨i,hi,?_⟩;rw [← BitVec.ofNat_add];unfold Within cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have wr : Safe e a (writeBack e a i tail) (k+3) := by
      unfold writeBack
      split
      · exact ((st.skip 188).skip 184)
      · exact (st.skip 184).raise (by omega)
    unfold changeLog
    split
    · exact (((((((((wr.skip 180).skip 176).skip 172).skip 168).skip 164).io 160 false (cursor a i+48) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 156).skip 152).skip 148)
    · exact ((((((((wr.skip 176).skip 172).skip 168).skip 164).io 160 false (cursor a i+48) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 156).skip 152).skip 148).raise (by omega)
  have pay (n i : Nat) (ct : i+n = a.count) : Safe e a (payLog e a i n) (4+23*n) := by
    induction n generalizing i with
    | zero => exact done.skip 120
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 208).skip 204).skip 200).skip 196)
      have step := calcSafe i hi _ _ tail
      rw [payLog]
      split
      · exact (((((step.skip 136).skip 132).io 128 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 124 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 120).raise (by omega)
      · split
        · exact (((((((step.skip 144).skip 140).skip 136).skip 132).io 128 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 124 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 120).raise (by omega)
        · exact (((((((tail.skip 144).skip 140).skip 136).skip 132).io 128 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 124 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 120).raise (by omega)
  have check (n i : Nat) (ct : i+n = a.count) :
      Safe e a (checkLog e a i n) (8+23*a.count+12*n) := by
    induction n generalizing i with
    | zero => exact (((((pay a.count 0 (by omega)).skip 116).skip 112).skip 108).skip 60).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 104).skip 100).skip 96).skip 92)
      rw [checkLog]
      split
      · split
        · exact ((((((tail.skip 80).skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
        · split
          · exact ((((((((tail.skip 88).skip 84).skip 80).skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
          · exact ((((((((err.skip 88).skip 84).skip 80).skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
      · exact (((((err.skip 76).skip 72).io 68 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 64 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 60).raise (by omega)
  have path := check a.count 0 (by omega)
  unfold stepBound trace
  exact (((((((((((((((path.skip 56).skip 52).skip 48).skip 44).skip 40).skip 36).skip 32).io 28 false (headAt a+8) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 24).io 20 false (headAt a+16) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 16).io 12 false (headAt a) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 8).skip 4).skip 0).raise (by omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : trace e₁ a = trace e₂ a := by
  have p (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,success,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [payLog,payLog,ih]
      simp only [changeLog,writeBack,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have chk (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,p,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [checkLog,checkLog,ih]
      simp only [stop,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [trace,chk,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]

end PostFork
theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint;split
  · exact PostFork.safeTrace e m a he
  · exact PreFork.safeTrace e m a he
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
  · exact PostFork.same hp a
  · exact PreFork.same hp a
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
    fun bad => (bad r.written.1).elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.ProcessEffectiveBalanceUpdates.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal,.capella,0x80190000,0x80198000,0x80198800,0x80198808,0x8000,8,0x4000,0x4000,0,fun _ => 0,fun _ => 0,fun _ => 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 216 then linkedByte .minimalPre (p.toNat - 0x8018f280)
  else
  if p = 0x80190001 then 128 else
  if p = 0x80191139 then 64 else
  if p = 0x80191129 then 64 else
  if p = 0x80198800 then 8 else
  0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.config
    else if i = 12 then addr wArgs.scratch else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 216
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimalPre wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 216 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 216 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 216 at hq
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
  have hcode : ∀ i < 216, (wMemory) (base + addr i) = linkedByte .minimalPre i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 216 by omega]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change Writable wArgs q at hq
      have hw : Within 0x80198808 8 q := by
        rcases hq with h|⟨i,hi,_⟩
        · exact h
        · change i < 0 at hi;omega
      unfold Within at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 216 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x8000 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw : Within 0x80198808 8 q := by
        rcases hq with h|⟨i,hi,_⟩
        · exact h
        · change i < 0 at hi;omega
      unfold Within at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates

namespace Lantern.RISCV64.lantern_process_effective_balance_updates

abbrev machine := Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.stepBound

theorem equal : Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.equal

theorem publicTrace : Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates.controlTrace

end Lantern.RISCV64.lantern_process_effective_balance_updates
