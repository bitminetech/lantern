import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_app_dv_datagram.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_dv_datagram

open Lantern.Proofs.AppDvDatagram
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDvDatagram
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


private theorem safeHit (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) : Safe e a (hit e a) 4 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  exact ((((nil.skip 148).skip 144).io 140 true (a.flag) 8 (flagCell he).permit).skip 136)

private theorem safeCopy (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (yes : Wanted a) (ok : Room a)
    {i n : Nat} (sum : i+n = words a) :
    Safe e a (copyLog e a i n) (6+7*n) := by
  have k := yes.1.1
  induction n generalizing i with
  | zero =>
    have finish := safeHit e m a he
    exact ((finish.io 132 true (a.out+16) 8 (usedCell he yes ok).permit).skip 128)
  | succ n ih =>
    have hi : i < words a := by omega
    have rest := ih (i := i+1) (by omega)
    exact ((((((rest.skip 124).skip 120).io 116 true (dest a i) 8 (destCell he yes ok hi).permit).skip 112).io 108 false (src a i) 8 (srcCell he k hi).permit).skip 104).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have fail : Safe e a (miss e a) 4 := ((((nil.skip 164).skip 160).io 156 true (a.flag) 8 (flagCell he).permit).skip 152)
  unfold footprint stepBound
  by_cases no : a.kind ≠ 24
  · rw [ite_eq_left no]
    exact (((fail.skip 8).skip 4).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right no,socketLog]
  have k : a.kind = 24 := Classical.byContradiction no
  by_cases diff : a.source ≠ a.target
  · rw [ite_eq_left diff]
    exact ((((((fail.skip 20).io 16 false (a.socket) 8 (socketCell he).permit).io 12 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 8).skip 4).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right diff,sizeLog]
  by_cases large : 1280 < a.size
  · rw [ite_eq_left large]
    have finish := safeHit e m a he
    exact (((((((((finish.skip 32).skip 28).io 24 false (a.event+56) 8 (eventCell he 56 (by decide) (bodyRoom he k)).permit).skip 20).io 16 false (a.socket) 8 (socketCell he).permit).io 12 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 8).skip 4).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right large,roomLog]
  by_cases bad : ¬Room a
  · rw [ite_eq_left bad]
    exact ((((((((((((((((((nil.skip 172).skip 168).skip 60).skip 56).skip 52).io 48 false (a.out+0) 8 (header he 0 (by decide)).permit).io 44 false (a.out+16) 8 (header he 16 (by decide)).permit).skip 40).io 36 false (a.event+0) 8 (eventCell he 0 (by decide) (by have := he.extent;omega)).permit).skip 32).skip 28).io 24 false (a.event+56) 8 (eventCell he 56 (by decide) (bodyRoom he k)).permit).skip 20).io 16 false (a.socket) 8 (socketCell he).permit).io 12 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 8).skip 4).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right bad,appendLog]
  have yes : Wanted a := ⟨⟨k,Classical.byContradiction diff⟩,Nat.le_of_not_lt large⟩
  have ok : Room a := Classical.byContradiction bad
  have span := he.span k
  have len := width a
  have rest := safeCopy e m a he yes ok (i := 4) (n := words a-4) (by unfold words;omega)
  exact ((((((((((((((((((((((((((rest.skip 100).io 96 true (dest a 3) 8 (destCell he yes ok (by unfold words;omega)).permit).io 92 false (a.event+24) 8 (eventCell he 24 (by decide) (by have := bodyRoom he k;omega)).permit).io 88 true (dest a 2) 8 (destCell he yes ok (by unfold words;omega)).permit).io 84 false (a.event+32) 8 (eventCell he 32 (by decide) (by have := bodyRoom he k;omega)).permit).io 80 true (dest a 1) 8 (destCell he yes ok (by unfold words;omega)).permit).skip 76).io 72 true (dest a 0) 8 (destCell he yes ok (by unfold words;omega)).permit).skip 68).skip 64).skip 60).skip 56).skip 52).io 48 false (a.out+0) 8 (header he 0 (by decide)).permit).io 44 false (a.out+16) 8 (header he 16 (by decide)).permit).skip 40).io 36 false (a.event+0) 8 (eventCell he 0 (by decide) (by have := he.extent;omega)).permit).skip 32).skip 28).io 24 false (a.event+56) 8 (eventCell he 56 (by decide) (bodyRoom he k)).permit).skip 20).io 16 false (a.socket) 8 (socketCell he).permit).io 12 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 8).skip 4).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)

private theorem sameLog {e₁ e₂ : Env} {a : Args} (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  have same (i n : Nat) : copyLog e₁ a i n = copyLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [copyLog,hit,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [copyLog,copyLog,ih]
      simp only [readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,socketLog,sizeLog,roomLog,short,miss,hit,appendLog,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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


private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) : stackUse e (footprint e a) = 0 := by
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
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    fun hn q _ => rollback (a := a) r.written hn q, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e a) at hc
  rw [(safety e m a he).silent] at hc
  exact (List.not_mem_nil hc).elim

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e a) := by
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
  let es := footprint e a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  have same := sameLog (a := a) hpub
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    simp only [dataBytes,same,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,(safety e₁ m₁ a he₁).silent.trans (safety e₂ m₂ a he₂).silent.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.AppDvDatagram.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _hmem hex₁ hex₂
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
  exact congrArg (List.map Event.pc) (sameLog (a := a) hpub)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f280

private def wArgs : Args := ⟨.minimal,0x80190000,0x80190010,0x80198800,0x80198818,16,0,0,0,0,24,0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 176 then linkedByte .minimal (p.toNat - 0x8018f280)
  else if p = 0x80190000 then 16 else if p = 0x80198800 then 24 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.event else if i = 11 then addr wArgs.socket
    else if i = 12 then addr wArgs.out else if i = 13 then addr wArgs.flag else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 176
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 176 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 176 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 176 at hq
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
  have hcode : ∀ i < 176, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 176 by omega]
  have ent : Entry wMemory wArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro h;change 0 = 24 at h;omega)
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
      have hw : Within 0x80198818 8 q := hq.elim id (fun h => by have := h.1.1.1;change 0 = 24 at this;omega)
      unfold Within at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 176 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 16 q ∨ Within 0x80190010 8 q ∨ Within 0x80198800 24 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw : Within 0x80198818 8 q := hq.elim id (fun h => by have := h.1.1.1;change 0 = 24 at this;omega)
      unfold Within at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_app_dv_datagram

namespace Lantern.RISCV64.lantern_app_dv_datagram

abbrev machine := Lantern.Proofs.RISCV64.lantern_app_dv_datagram.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_app_dv_datagram.stepBound

theorem equal : Lantern.Reference.AppDvDatagram.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_app_dv_datagram.equal

theorem publicTrace : Lantern.Reference.AppDvDatagram.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_app_dv_datagram.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDvDatagram.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_app_dv_datagram.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_app_dv_datagram.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_app_dv_datagram.controlTrace

end Lantern.RISCV64.lantern_app_dv_datagram
