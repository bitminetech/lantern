import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.AddDeltas.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.AddDeltas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddDeltas
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

set_option linter.unusedSimpArgs false


private def permitted (_m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ j, j < x.bytes → if x.write then Within a.dst a.extent (x.address + addr j)
    else Readable a (x.address + addr j)

private structure Safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    permitted m a x
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, permitted m a x) :
    Safe e m a (⟨pcAt e i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i : Nat) : Safe e m a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)



private theorem Safe.read {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i p : Nat) (ok : ∀ j, j < 8 → Readable a (addr p + addr j)) :
    Safe e m a (rd e i p :: l) (fuel+1) := by
  apply h.add i [⟨false,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ok

private theorem wordWithin {p j : Nat} (fit : Fits p 8) (hj : j < 8) :
    Within p 8 (addr p + addr j) :=
  addr_within_sub fit (by decide : 0+8 ≤ 8) hj


private theorem Safe.write {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i p : Nat) (fit : Fits p 8) (ok : ∀ q, Within p 8 q → Within a.dst a.extent q) :
    Safe e m a (wr e i p :: l) (fuel+1) := by
  apply h.add i [⟨true,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  exact ok _ (wordWithin fit hj)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  have nil : Safe e m a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have start (t : List Event) (k : Nat) (h : Safe e m a t k) :
      Safe e m a (startLog e a t) (k+3) :=
    ((h.skip 12).skip 8).read 4 _ (fun _ hj => Or.inr (Or.inr (wordWithin he.queryFit hj)))
  have aux (w : Bool) (t : List Event) (k : Nat) (ht : Safe e m a t k) (n i : Nat)
      (le : i+n ≤ a.count) : Safe e m a (scan e a w t i n) (k+11*n) := by
    induction n generalizing i with
    | zero => rw [scan];exact ht
    | succ n ih =>
      have lt : i < a.count := by omega
      have dst : ∀ j, j < 8 → Readable a (addr (cell a.dst i)+addr j) :=
        fun j (hj : j < 8) => Or.inl (he.dst lt _ (wordWithin (he.dstFit lt) hj))
      have src : ∀ j, j < 8 → Readable a (addr (cell a.src i)+addr j) :=
        fun j (hj : j < 8) => Or.inr (Or.inl (he.src lt _ (wordWithin (he.srcFit lt) hj)))
      have h := (((((ih (i+1) (by omega)).skip 56).skip 52).skip 48).skip 44)
      rw [scan,after]
      cases w with
      | true =>
        have store := h.write 40 _ (he.dstFit lt) (he.dst lt)
        have done := ((((((store.skip 36).skip 32).skip 28).read 24 _ src).read 20 _ dst).skip 16)
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
      | false =>
        have done := ((((((h.skip 36).skip 32).skip 28).read 24 _ src).read 20 _ dst).skip 16)
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
  have le := bound m a
  have suffix : Safe e m a (suffixLog e a (stop m a)) (11*a.count+11) := by
    rw [suffixLog]
    split
    · have ok : Safe e m a (successLog e) 4 :=
        ((((nil.skip 74).skip 72).skip 60).skip 16)
      have done := (((((start _ _ (aux true _ _ ok a.count 0 (by omega))).skip 68).skip 64).skip 60).skip 16)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    · have lt : stop m a < a.count := by omega
      have dst : ∀ j, j < 8 → Readable a (addr (cell a.dst (stop m a))+addr j) :=
        fun _ hj => Or.inl (he.dst lt _ (wordWithin (he.dstFit lt) hj))
      have src : ∀ j, j < 8 → Readable a (addr (cell a.src (stop m a))+addr j) :=
        fun _ hj => Or.inr (Or.inl (he.src lt _ (wordWithin (he.srcFit lt) hj)))
      have done := (((((((nil.skip 78).skip 76).skip 32).skip 28).read 24 _ src).read 20 _ dst).skip 16)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
  have done := (start _ _ (aux false _ _ suffix (stop m a) 0 (by omega))).skip 0
  exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by unfold stepBound;omega)⟩

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e m a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact hs.accesses _ hx j (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (_he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have size := stopAgree he (m' := m₂) (fun p h => hm p h (fun n => n))
  have aux (w : Bool) (t : List Event) (n i : Nat) : scan e₁ a w t i n = scan e₂ a w t i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [scan,after,ih,rd,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,startLog,suffixLog,failLog,successLog,aux,size,rd,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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
    fun hn q _ => rollback r.written hn q, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  have same := sameLog he₁ he₂ hpub hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,same,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,(safety e₁ m₁ a he₁).silent.trans (safety e₂ m₂ a he₂).silent.symm,
    rfl,congrArg List.length same⟩


def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.AddDeltas.ControlTrace machine controlExecution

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
  exact congrArg (List.map Event.pc) (sameLog he₁ he₂ hpub hmem)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f2b0
private def wArgs : Args := ⟨0x8018f340, 0x8018f400, 0x8018f500, 24, 24, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 80 then linkedByte (p.toNat - 0x8018f2b0)
  else if p.toNat = 0x8018f340 ∨ p.toNat = 0x8018f348 ∨ p.toNat = 0x8018f400 ∨ p.toNat = 0x8018f408
    then 24 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f580 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.dst else if i = 11 then addr wArgs.src else if i = 12 then addr wArgs.query else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 80
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 80 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 80 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 80 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 80, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 80 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq h
      change Within wArgs.dst wArgs.extent q at hq
      simp only [Within,wArgs] at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 80 at h
      omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq
      change Readable wArgs q at hq
      simp only [Readable,wArgs,Within] at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Within wArgs.dst wArgs.extent q at hq
      simp only [Within,wArgs] at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.AddDeltas

namespace Lantern.RISCV64.AddDeltas

abbrev machine := Lantern.Proofs.RISCV64.AddDeltas.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AddDeltas.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.AddDeltas.controlExecution

export Lantern.Proofs.RISCV64.AddDeltas (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.AddDeltas
