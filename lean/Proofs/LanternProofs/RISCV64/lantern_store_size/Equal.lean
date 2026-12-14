import LanternProofs.RISCV64.lantern_store_size.Replay
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_store_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_store_size
open Lantern.Reference Lantern.Reference.StoreSize Lantern.Proofs.StoreSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

private def keep (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (image e p)

private theorem readBytes (e : Env) (a : Args) (x : Exit) :
    dataBytes e false (events e a x) =
      (DataAccess.addresses ⟨false, addr (a.room + 8), 8⟩ ++
        if readsNodes x then DataAccess.addresses ⟨false, addr a.room, 8⟩ else []).filter (keep e) := by
  cases x <;> rfl

private theorem writeBytes (e : Env) (a : Args) (x : Exit) :
    dataBytes e true (events e a x) =
      if x = .success then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (keep e) else [] := by
  cases x <;> rfl

private theorem callsNil (e : Env) (a : Args) (x : Exit) : calls e (events e a x) = [] := by
  cases x <;> rfl

private theorem stackZero (e : Env) (a : Args) (x : Exit) : stackUse e (events e a x) = 0 := by
  have allSp : ∀ ev ∈ events e a x, ev.sp = e.cpu.reg 2 := by
    intro ev he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem stepCount (e : Env) (a : Args) (x : Exit) : (events e a x).length ≤ 18 := by
  have h : (events e a x).length = (path a.preset x).length := by simp only [events, List.length_map]
  rw [h]
  cases a.preset <;> cases x <;> decide

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.cpu.reg 10).toNat r.final.cpu.mem := by
  rw [result_iff, r.status, r.memory]
  have h := exitSuccess_iff a.preset (u64At m a.room) (u64At m (a.room + 8))
  change (outcome m a = .success ↔ _) at h
  by_cases hx : outcome m a = .success
  · have hw := h.mp hx
    simp only [hx, hw, ite_true]
    refine ⟨rfl, hw, ?_⟩
    rw [u64At_store64Mem _ _ _ he.2.2.2.1, addr_exact hw]
  · have hw : ¬accepts a.preset (u64At m a.room) (u64At m (a.room + 8)) := fun he => hx (h.mpr he)
    simp only [hx, hw, ite_false]
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem readPermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (x : Exit) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (events e a x)) : readable m a p := by
  rw [readBytes] at hp
  rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    rw [← BitVec.ofNat_add]
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [Nat.add_assoc]
    exact inRoom (j := 8 + j) he.2.1 (by omega)
  · by_cases hx : readsNodes x = true
    · simp only [hx, ite_true] at h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      rw [← BitVec.ofNat_add]
      have hj8 : j < 8 := List.mem_range.mp hj
      exact inRoom (j := j) he.2.1 (by omega)
    · simp [hx] at h

private theorem writePermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (x : Exit) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (events e a x)) : writable m a p := by
  rw [writeBytes] at hp
  by_cases hx : x = .success
  · rw [ite_eq_left hx] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
    simpa only [Nat.add_zero] using (addr_within_sub (off := 0) he.2.2.2.1
      (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · simp [hx] at hp

private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    r.final.cpu.mem p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : outcome m a = .success
  · rw [ite_eq_left h]
    exact store64Mem_outside _ _ _ he.2.2.2.1 _ hp
  · rw [ite_eq_right h]

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 18)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a run := by
  refine ⟨status, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p hp _ _ => fixed p hp, fun _ _ h => h.elim, fun _ => effects, ?_, stacked, bounded, effects⟩
  intro c hc
  rw [called] at hc
  exact (List.not_mem_nil hc).elim

private theorem dataBytesCongr (e₁ e₂ : Env) (w : Bool) (es : List Event)
    (hk : keep e₁ = keep e₂) : dataBytes e₁ w es = dataBytes e₂ w es := by
  change (List.filter (keep e₁) _) = List.filter (keep e₂) _
  rw [hk]

attribute [local irreducible] events

private theorem observedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : CPU) (es : List Event) (r : Lantern.Contract.Run) (hr : r = project e f es)
    (status : result m a (f.reg 10).toNat f.mem)
    (reads : ∀ p ∈ dataBytes e false es, readable m a p)
    (writes : ∀ p ∈ dataBytes e true es, writable m a p)
    (fixed : ∀ p, ¬writable m a p → f.mem p = m p)
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 18) (called : calls e es = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a r := by
  subst r
  exact assemble e m a _ status reads writes fixed (Nat.le_of_eq stacked) bounded called rfl

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e a (outcome m a))) :=
  observedGuarantees e m a r.final.cpu (events e a (outcome m a)) _ rfl
    (projectedResult e m a he ha r) (readPermitted e m a he _) (writePermitted e m a he _)
    (unchanged e m a he ha r) (stackZero e a _) (stepCount e a _) (callsNil e a _)


private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e a (outcome m a)) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := events e a (outcome m a)
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

private theorem outcomeEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    outcome m₁ a = outcome m₂ a := by
  have hs : u64At m₁ a.room = u64At m₂ a.room := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    exact h _ (inRoom (j := i) he.2.1 (by omega)) not_false
  have hr : u64At m₁ (a.room + 8) = u64At m₂ (a.room + 8) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    exact h _ (by rw [Nat.add_assoc]; exact inRoom (j := 8 + i) he.2.1 (by omega)) not_false
  unfold outcome
  rw [hs, hr]

private def sameObservations (r₁ r₂ : Lantern.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

private theorem observedTrace (e₁ e₂ : Env) (f₁ f₂ : CPU) (es₁ es₂ : List Event)
    (hev : es₁ = es₂) (hkeep : keep e₁ = keep e₂)
    (hc₁ : calls e₁ es₁ = []) (hc₂ : calls e₂ es₂ = []) :
    sameObservations (project e₁ f₁ es₁) (project e₂ f₂ es₂) := by
  cases hev
  exact ⟨dataBytesCongr e₁ e₂ false _ hkeep, dataBytesCongr e₁ e₂ true _ hkeep,
    hc₁.trans hc₂.symm, rfl, rfl⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change sameObservations r₁ r₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  have hout := outcomeEq he₁ hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hev : events e₁ a (outcome m₂ a) = events e₂ a (outcome m₂ a) := by
    simp only [events, atOffset, hb, hp]
  have hkeep : keep e₁ = keep e₂ := by
    funext p
    simp only [keep, stack, image, hb, ht, hk, hp]
  rw [hout]
  apply observedTrace e₁ e₂ _ _ _ _ hev hkeep
  · exact callsNil e₁ a _
  · exact callsNil e₂ a _


private def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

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
  rw [h₁, h₂, outcomeEq he₁ hmem]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  simp only [events, atOffset, hb, hp]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

-- Minimal Linux linked entry +0x16a260 mapped with bias 0x80000000 into scalar RAM.
private def base : Addr := 0x8016a260
private def wArgs : Args := ⟨.minimal, 0x8016a2b0, 0x8016a2c0⟩
private def wMemory : Memory := fun p =>
  if 0x8016a260 ≤ p.toNat ∧ p.toNat < 0x8016a260 + 72 then linkedByte .minimal (p.toNat - 0x8016a260)
  else 0
private def wAddresses : List Nat := List.range' 0x8016a260 (0x8016a2d0 - 0x8016a260)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8016a260 ≤ p.toNat ∧ p.toNat + n ≤ 0x8016a2d0)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8016a2e0 else if i = 2 then 0x8016a2d0
    else if i = 10 then addr wArgs.room else if i = 11 then addr wArgs.size else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit base wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 72
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := Agrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := Placed .minimal wPerm base wMemory
  imageRead := ∀ q, Within base.toNat 72 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 72 q) : wPerm q 1 = true := by
  change 0x8016a260 ≤ q.toNat ∧ q.toNat < 0x8016a260 + 72 at hq
  exact decide_eq_true (by change 0x8016a260 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a2d0; omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm wMemory wSail := by
    intro p hp
    have hrange : 0x8016a260 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8016a2d0 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8016a260, by omega, by omega⟩
    have hkv : (p.toNat, wMemory p) ∈ wAddresses.map (fun q => (q, wMemory (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, wMemory (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change wRam[p.toNat]? = some (wMemory p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : BytesLoaded .minimal base wMemory := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8016a260 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8016a260 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8016a260 + i < 0x8016a260 + 72 by omega]
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart
    decide
  · refine ⟨⟨⟨⟨none, .minimal, none, 1⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree wCpu _, hram⟩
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
        writePerm := ?_ }⟩
    · have h : 0x8016a260 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a2d0 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x8016a2d0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a2d0 at hq
      omega
    · intro q hq h
      change 0x8016a2c0 ≤ q.toNat ∧ q.toNat < 0x8016a2c0 + 8 at hq
      change 0x8016a260 ≤ q.toNat ∧ q.toNat < 0x8016a260 + 72 at h
      omega
    · intro q hq
      change 0x8016a2d0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a2d0 at hq
      omega
    · intro q hq
      change 0x8016a2b0 ≤ q.toNat ∧ q.toNat < 0x8016a2b0 + 16 at hq
      exact decide_eq_true (by change 0x8016a260 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a2d0; omega)
    · intro q hq
      change 0x8016a2c0 ≤ q.toNat ∧ q.toNat < 0x8016a2c0 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x8016a260 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a2d0; omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_store_size

namespace Lantern.RISCV64.lantern_store_size

abbrev machine := Lantern.Proofs.RISCV64.lantern_store_size.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_store_size.stepBound

theorem equal : Lantern.Reference.StoreSize.spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_store_size.equal
theorem publicTrace : Lantern.Reference.StoreSize.spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_store_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.RISCV64.lantern_store_size.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_store_size.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_store_size.controlTrace

end Lantern.RISCV64.lantern_store_size
