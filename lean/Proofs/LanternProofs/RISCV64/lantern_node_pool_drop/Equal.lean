import LanternProofs.RISCV64.lantern_node_pool_drop.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_pool_drop

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePoolDrop
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

set_option linter.unusedSimpArgs false



private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}
private theorem limit (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (footprint e m a).length ≤ stepBound m a := by
  have bound (j : Nat) : (loopLog e m a j).length ≤ 4+7*j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [loopLog,scan,List.length_append]
      have p : (probe e a i).length = 5 := rfl
      rw [p]
      split
      · rw [List.length_append,show (again e).length = 2 by rfl]
        unfold loopLog at ih
        omega
      · rw [show (stop e a).length = 4 by rfl];omega
  have := bound a.len
  simp only [footprint,List.length_cons,stepBound];omega

private theorem visit (he : Entry m a) {ev : Event} (hv : ev ∈ footprint e m a) :
    ev.sp = e.cpu.reg 2 ∧ ev.target = none ∧
      ∀ x ∈ ev.accesses, ∀ q ∈ x.addresses, if x.write then Writable a q else Readable a q := by

  let Good (v : Event) := v.sp = e.cpu.reg 2 ∧ v.target = none ∧
      ∀ x ∈ v.accesses, ∀ q ∈ x.addresses, if x.write then Writable a q else Readable a q
  have read (i p : Nat) (fit : Fits p 8) (ok : ∀ x, Within p 8 x → Readable a x) :
      Good (rd e i p) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx q hq
    obtain rfl := List.mem_singleton.mp hx
    exact ok _ (inside (off := 0) (w := false) fit (by decide) hq)
  have write (i p : Nat) (fit : Fits p 8) (ok : ∀ x, Within p 8 x → Writable a x) :
      Good (wr e i p) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx q hq
    obtain rfl := List.mem_singleton.mp hx
    exact ok _ (inside (off := 0) (w := true) fit (by decide) hq)
  have silent (i : Nat) : Good (quiet e i) := ⟨rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩
  have endOk (v : Event) (h : v ∈ stop e a) : Good v := by
    simp only [stop,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact write _ _ he.countFit (fun _ h => .inr (.inl h))
    · exact write _ _ he.outFit (fun _ h => .inr (.inr h))
    · exact silent _
    · exact silent _
  have loopOk (j : Nat) (hj : j ≤ a.len) (h : ev ∈ loopLog e m a j) : Good ev := by
    induction j with
    | zero => exact endOk _ h
    | succ j ih =>
      rw [loopLog,scan,List.mem_append] at h
      rcases h with h|h
      · simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl
        · exact silent _
        · exact silent _
        · exact silent _
        · exact read _ _ (he.fit hj) (fun _ h => allowRead hj h)
        · exact silent _
      split at h
      · rw [List.mem_append] at h
        rcases h with h|h
        · simp only [again,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> exact silent _
        · exact ih (by omega) h
      · exact endOk _ h
  simp only [footprint,List.mem_cons] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact read _ _ he.indexFit (fun _ hp => .inl hp)
  · exact silent _
  · exact silent _
  · exact silent _
  · exact read _ _ he.dataFit (fun _ hp => allowData he hp)
  · exact write _ _ (he.fit he.valid) (fun _ h => .inl h)
  · exact read _ _ he.countFit (fun _ h => .inr (.inl h))
  · exact loopOk a.len (Nat.le_refl _) h

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx

  obtain ⟨ev,hv,hx⟩ := List.mem_flatMap.mp hx
  rw [← beq_iff_eq.mp hw]
  exact (visit he hv).2.2 x hx q hq

private theorem noCalls (e : Env) (he : Entry m a) : calls e (footprint e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨v,hv,eq⟩ := List.mem_filterMap.mp hc
  simp only [(visit he hv).2.1] at eq
  contradiction

private theorem matching {e' : Env} {m' : Lantern.Reference.Memory} (he : Entry m a)
    (hp : SamePublic e e') (same : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p) :
    footprint e m a = footprint e' m' a := by
  obtain ⟨hb,_,_,_,_,_,hs,_⟩ := hp
  have pb : probe e a = probe e' a := by funext j;simp only [probe,rd,quiet,pcAt,hb,hs]
  have ag : again e = again e' := by simp only [again,quiet,pcAt,hb,hs]
  have st : stop e a = stop e' a := by simp only [stop,wr,quiet,pcAt,hb,hs]
  unfold footprint loopLog
  rw [pb,ag,st,scanEq he same _ _ _ (Nat.le_refl a.len)]
  simp only [rd,wr,quiet,pcAt,hb,hs]

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (entry : Entry m a) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    exact (visit entry he).1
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
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => r.frame q hq,
    fun hn _ _ => (hn r.written.1).elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc

    rw [noCalls e he] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e m a he)
  · exact limit e m a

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

theorem equal : (spec).Equal .riscv64 stepBound (machine) := by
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

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂

  have eq := matching he₁ hpub hmem
  obtain ⟨hb,ht,_,hk,_,_,hp,_⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,eq,stack,image,hb,ht,hk,hp]
  refine ⟨hd false,hd true,?_,?_,?_⟩ <;>
    simp only [project,noCalls e₁ he₁,noCalls e₂ he₂] <;> simp only [stackUse,eq,hp] <;> rfl

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.NodePoolDrop.ControlTrace (machine) controlExecution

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
  rw [matching he₁ hpub hmem]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f2b0
private def wArgs : Args := ⟨0x8018f340,0x8018f348,0x8018f350,0x8018f3b0,0,1⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 72 then linkedByte (p.toNat - 0x8018f2b0)
  else if p.toNat = 0x8018f348 then 1 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f3c0 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f3c0)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f390 else if i = 2 then 0x8018f3c0
    else if i = 10 then addr wArgs.index else if i = 11 then addr wArgs.count else if i = 12 then addr wArgs.rows else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 72
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 72 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 72 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 72 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f3c0 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 72, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 72 by omega]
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
        writePerm := ?_ }, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f3c0 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x8018f3c0 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f3c0 at hq
      omega
    · intro q hq h
      change (0x8018f350 ≤ q.toNat ∧ q.toNat < 0x8018f350 + 8) ∨ (0x8018f348 ≤ q.toNat ∧ q.toNat < 0x8018f348 + 8) ∨ (0x8018f3b0 ≤ q.toNat ∧ q.toNat < 0x8018f3b0 + 8) at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 72 at h
      omega
    · intro q hq
      change 0x8018f3c0 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f3c0 at hq
      omega
    · intro q hq
      change (0x8018f340 ≤ q.toNat ∧ q.toNat < 0x8018f340 + 8) ∨ (0x8018f348 ≤ q.toNat ∧ q.toNat < 0x8018f348 + 8) ∨ (0x8018f350 ≤ q.toNat ∧ q.toNat < 0x8018f350 + 96) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x8018f350 ≤ q.toNat ∧ q.toNat < 0x8018f350 + 8) ∨ (0x8018f348 ≤ q.toNat ∧ q.toNat < 0x8018f348 + 8) ∨ (0x8018f3b0 ≤ q.toNat ∧ q.toNat < 0x8018f3b0 + 8) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_node_pool_drop

namespace Lantern.RISCV64.lantern_node_pool_drop

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_pool_drop.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_pool_drop.stepBound

theorem equal : Lantern.Reference.NodePoolDrop.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_pool_drop.equal

theorem publicTrace : Lantern.Reference.NodePoolDrop.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_pool_drop.publicTrace

theorem controlTrace : Lantern.Reference.NodePoolDrop.ControlTrace machine
    Lantern.Proofs.RISCV64.lantern_node_pool_drop.controlExecution :=
  Lantern.Proofs.RISCV64.lantern_node_pool_drop.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePoolDrop.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_pool_drop.nonVacuity

end Lantern.RISCV64.lantern_node_pool_drop
