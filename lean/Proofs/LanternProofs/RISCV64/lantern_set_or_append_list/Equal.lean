import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_set_or_append_list.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_set_or_append_list

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SetOrAppendList
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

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

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have src (j n : Nat) (lim : j+n ≤ a.stride) (i : Nat) (hi : i < n) :
      Readable a (addr (a.value+j) + addr i) := by
    right;right;right
    rw [← BitVec.ofNat_add,Nat.add_assoc]
    exact addrIn he.valueFit (by omega)
  have dest (ok : sufficient a) (j n : Nat) (lim : j+n ≤ a.stride) (i : Nat) (hi : i < n) :
      Writable a (addr (dst a+j) + addr i) := by
    rw [← BitVec.ofNat_add,Nat.add_assoc]
    exact ⟨ok,.inr (addrIn (he.dstFit ok) (by omega))⟩
  have cnt (ok : sufficient a) (last : a.pos = a.count) (i : Nat) (hi : i < 8) :
      Writable a (addr (header a+8) + addr i) := by
    rw [← BitVec.ofNat_add]
    have := he.bounds
    exact ⟨ok,.inl ⟨last,addrIn (by unfold Fits header;omega) hi⟩⟩
  have r0 (j : Nat) (hj : j < 8) : Readable a (addr (a.index) + addr j) := by rw [← BitVec.ofNat_add];exact .inr (.inr (.inl (addrIn he.indexFit hj)))
  have r4 (j : Nat) (hj : j < 8) : Readable a (addr (a.part) + addr j) := by right;left;rw [← BitVec.ofNat_add];exact addrIn he.partFit (by omega)
  have r12 (j : Nat) (hj : j < 8) : Readable a (addr (header a) + addr j) := by left;have := he.bounds;unfold header;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega)
  have r16 (j : Nat) (hj : j < 8) : Readable a (addr (header a+8) + addr j) := by left;have := he.bounds;unfold header;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega)
  have r20 (j : Nat) (hj : j < 8) : Readable a (addr (a.part+16) + addr j) := by right;left;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.partFit (by omega)
  have r48 (j : Nat) (hj : j < 8) : Readable a (addr (a.part+8) + addr j) := by right;left;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.partFit (by omega)
  have r56 (j : Nat) (hj : j < 8) : Readable a (addr (endRef a) + addr j) := by left;have := he.bounds;unfold endRef;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega)
  have copySafe (ok : sufficient a) : Safe e a (copyLog e a) (7+a.stride) := by
    have loop (j n : Nat) (lim : j+8*n ≤ a.stride) : Safe e a (loopLog e a j n) (2+6*n) := by
      induction n generalizing j with
      | zero => exact (nil.skip 116).skip 112
      | succ n ih =>
        have more := ((((ih (j+8) (by omega)).skip 108).skip 104).skip 100).skip 96
        exact ((more.io 92 true (dst a+j) 8 (dest ok j 8 (by omega))).io 88 false
          (a.value+j) 8 (src j 8 (by omega))).raise (by omega)
    unfold copyLog
    split
    · have byte := (((nil.skip 132).skip 128).io 124 true (dst a) 1 (dest ok 0 1 (by omega))).io 120 false
        a.value 1 (src 0 1 (by omega))
      exact (((byte.skip 84).skip 80).skip 76).raise (by omega)
    · exact ((((loop 0 (a.stride/8) (by omega)).skip 84).skip 80).skip 76).raise (by omega)
  have miss : Safe e a (missLog e) 2 := (nil.skip 140).skip 136
  have space (last : a.pos = a.count) (lt : a.pos < bound (capped a)) :
      Safe e a (spaceLog e a) (15+a.stride) := by
    unfold spaceLog
    split
    · exact (((((miss.skip 64).skip 60).io 56 false (endRef a) 8 r56).skip 52).io 48 false (a.part+8) 8 r48).raise (by omega)
    · have ok : sufficient a := .inr ⟨lt,by omega⟩
      have pub := (((copySafe ok).io 72 true (header a+8) 8 (cnt ok last)).skip 68)
      exact (((((pub.skip 64).skip 60).io 56 false (endRef a) 8 r56).skip 52).io 48 false (a.part+8) 8 r48).raise (by omega)
  have appendSafe (last : a.pos = a.count) : Safe e a (appendLog e a) (18+a.stride) := by
    unfold appendLog
    split
    · exact (((miss.skip 44).skip 40).skip 36).raise (by omega)
    · exact ((((space last (by omega)).skip 44).skip 40).skip 36).raise (by omega)
  unfold footprint stepBound
  split
  · exact ((((((((((copySafe (.inl (by assumption))).skip 32).skip 28).skip 24).io 20 false (a.part+16) 8 r20).io 16 false (header a+8) 8 r16).io 12 false (header a) 8 r12).skip 8).io 4 false (a.part) 8 r4).io 0 false (a.index) 8 r0).raise (by omega)
  · exact ((((((((((appendSafe (by omega)).skip 32).skip 28).skip 24).io 20 false (a.part+16) 8 r20).io 16 false (header a+8) 8 r16).io 12 false (header a) 8 r12).skip 8).io 4 false (a.part) 8 r4).io 0 false (a.index) 8 r0).raise (by omega)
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
  have loops (n j : Nat) : loopLog e₁ a j n = loopLog e₂ a j n := by
    induction n generalizing j <;> simp_all only [loopLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,copyLog,loops,byteLog,rb,wb,appendLog,spaceLog,missLog,commitLog,
    readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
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
abbrev ControlTrace := Lantern.Reference.SetOrAppendList.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨0x80190000,0x80198000,0x80198100,0x80198908,.minimal,.altair,0x8000,
  4392,4408,128,0x4000,0,0x8000,0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 144 then linkedByte true (p.toNat - 0x8018f280)
  else if p = 0x80190001 ∨ p = 0x80191139 ∨ p = 0x80198010 then 128 else
  if p = 0x80191129 then 64 else if p = 0x80198000 then 40 else
  if p = 0x80198001 ∨ p = 0x80198009 then 17 else if p = 0x80198008 then 56 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.part
    else if i = 12 then addr wArgs.index else if i = 13 then addr wArgs.value else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 144
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed true wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 144 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 144 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 144 at hq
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
  have hcode : ∀ i < 144, (wMemory) (base + addr i) = linkedByte true i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 144 by omega]
  have ent : Entry wMemory wArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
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
        writePerm := ?_ }, by decide, by decide, by decide, by decide⟩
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
      have hw := ent.written hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 0x8000 at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 144 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x8000 q ∨ Within 0x80198000 24 q ∨ Within 0x80198100 8 q ∨ Within 0x80198908 128 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw := ent.written hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 0x8000 at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_set_or_append_list

namespace Lantern.RISCV64.lantern_set_or_append_list

abbrev machine := Lantern.Proofs.RISCV64.lantern_set_or_append_list.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_set_or_append_list.stepBound

theorem equal : Lantern.Reference.SetOrAppendList.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_set_or_append_list.equal

theorem publicTrace : Lantern.Reference.SetOrAppendList.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_set_or_append_list.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SetOrAppendList.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_set_or_append_list.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_set_or_append_list.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_set_or_append_list.controlTrace

end Lantern.RISCV64.lantern_set_or_append_list
