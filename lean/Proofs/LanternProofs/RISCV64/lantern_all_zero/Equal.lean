import LanternProofs.RISCV64.lantern_all_zero.Replay

namespace Lantern.Proofs.RISCV64.lantern_all_zero

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem accessWithin (base len : Nat) (hf : Fits base len) (w : Bool)
    {p : Lantern.Reference.Address} (hp : p ∈ DataAccess.addresses ⟨w, addr base, len⟩) :
    Within base len p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' : i < len := List.mem_range.mp hi
  unfold Fits at hf
  rw [addr_add_nat _ _ (by omega)]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readPermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (events e a (count m a))) :
    readable m a p := by
  unfold dataBytes at hp
  obtain ⟨ac, hac, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨hac, hread⟩ := List.mem_filter.mp hac
  rw [eventsAccess] at hac
  rcases List.mem_append.mp hac with hac | hac
  · rcases List.mem_append.mp hac with hac | hac
    · simp only [List.mem_singleton] at hac
      subst ac
      exact .inl (accessWithin _ _ he.lenFits _ haddr)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hac
      have hi := List.mem_range.mp hi
      have hf := he.bytesFits
      unfold Fits at hf
      have hw := accessWithin _ 1 (by unfold Fits; omega) false haddr
      unfold Within at hw
      exact .inr ⟨by omega, by omega⟩
  · simp only [List.mem_singleton] at hac
    subst ac
    cases hread

private theorem writePermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (events e a (count m a))) :
    writable m a p := by
  unfold dataBytes at hp
  obtain ⟨ac, hac, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨hac, hwrite⟩ := List.mem_filter.mp hac
  rw [eventsAccess] at hac
  rcases List.mem_append.mp hac with hac | hac
  · rcases List.mem_append.mp hac with hac | hac
    · simp only [List.mem_singleton] at hac
      subst ac
      cases hwrite
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hac
      cases hwrite
  · simp only [List.mem_singleton] at hac
    subst ac
    exact accessWithin _ _ he.outFits _ haddr

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 6 * count m a + 8)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a run := by
  refine ⟨status, fun p hp => .inl (writes p hp), fun p hp => .inl (reads p hp),
    fun p hp _ _ => fixed p hp, fun _ _ h => h.elim, fun _ => effects, ?_, stacked, bounded, effects⟩
  intro c hc
  rw [called] at hc
  exact (List.not_mem_nil hc).elim

private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (f : Final) (h : Replay e m a f)
    (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    f.cpu.mem p = m p := by
  rw [h.memory, ← ha.2.memory p]
  exact store64Mem_outside _ _ _ he.outFits _ hp

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (f : Final) (h : Replay e m a f) :
    result m a (f.cpu.reg 10#5).toNat f.cpu.mem := by
  refine ⟨by rw [h.status]; rfl, ?_, unchanged e m a he ha f h⟩
  have hv : flag m a < 2^64 := by unfold flag; split <;> decide
  refine ⟨hv, ?_⟩
  rw [h.memory, u64At_store64Mem _ _ _ he.outFits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

attribute [local irreducible] events

private theorem observed (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : CPU) (es : List Event) (run : Lantern.Contract.Run) (hr : run = project e f es)
    (status : result m a (f.reg 10#5).toNat f.mem)
    (reads : ∀ p ∈ dataBytes e false es, readable m a p)
    (writes : ∀ p ∈ dataBytes e true es, writable m a p)
    (fixed : ∀ p, ¬writable m a p → f.mem p = m p)
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 6 * count m a + 8)
    (called : calls e es = []) : spec.Guarantees .riscv64 stepBound (stack e) m a run := by
  subst run
  exact assemble e m a _ status reads writes fixed (Nat.le_of_eq stacked) bounded called rfl

private theorem foldl_max_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).foldl max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    have ha : f a = 0 := hf a List.mem_cons_self
    rw [ha, show max 0 0 = 0 from rfl]
    exact ih fun x hx => hf x (List.mem_cons_of_mem a hx)

private theorem calls_eq_nil_of_all (e : Env) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.target = none) :
    Contract.calls e evs = [] := by
  unfold Contract.calls
  rw [List.filterMap_eq_nil_iff]
  intro ev hev
  simp [h ev hev]

private theorem stackUse_eq_zero_of_sp (e : Env) (evs : List Event)
    (hsp : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) :
    Contract.stackUse e evs = 0 := by
  unfold Contract.stackUse
  apply foldl_max_zero
  intro ev hev
  rw [hsp ev hev]
  simp

private theorem projected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (f : Final) (h : Replay e m a f) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu (events e a (count m a))) :=
  observed e m a f.cpu _ _ rfl (projectedResult e m a he ha f h) (readPermitted e m a he)
    (writePermitted e m a he) (unchanged e m a he ha f h)
    (stackUse_eq_zero_of_sp e _ (fun ev hv => (eventInvariants e a _ ev hv).1))
    (Nat.le_of_eq (eventsLength e a _))
    (calls_eq_nil_of_all e _ (fun ev hv => (eventInvariants e a _ ev hv).2))

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {f : Final} (rep : Replay e m a f) {g : Final} {run : Lantern.Contract.Run}
    (hx : Exec e g run) : g = f ∧ run = project e f.cpu (events e a (count m a)) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw rep.walked
  have hfinal : g = f := by
    calc
      g = ⟨g.sail, g.cpu⟩ := by cases g; rfl
      _ = ⟨f.sail, f.cpu⟩ := by rw [hs, hc]
      _ = f := by cases f; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, rep⟩ := replay e m a he ha
  have hw : e.execRun e.sail e.cpu f.sail f.cpu (events e a (count m a)) := by
    rw [ha.1.execRun]
    exact rep.walked
  refine ⟨⟨f, _, _, hw, rfl⟩, ?_⟩
  intro g run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha rep hx
  exact ⟨hrun.symm ▸ projected e m a he ha f rep, hf.symm ▸ rep.returned⟩

private def keep (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private def sameObservations (r₁ r₂ : Lantern.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

private theorem observedTrace (e₁ e₂ : Env) (f₁ f₂ : CPU) (es₁ es₂ : List Event)
    (hev : es₁ = es₂) (hkeep : keep e₁ = keep e₂)
    (hc₁ : calls e₁ es₁ = []) (hc₂ : calls e₂ es₂ = []) :
    sameObservations (project e₁ f₁ es₁) (project e₂ f₂ es₂) := by
  cases hev
  have hbytes (w : Bool) : dataBytes e₁ w es₁ = dataBytes e₂ w es₁ := by
    change List.filter (keep e₁) _ = List.filter (keep e₂) _
    rw [hkeep]
  exact ⟨hbytes false, hbytes true, hc₁.trans hc₂.symm, rfl, rfl⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change sameObservations r₁ r₂
  change Env at e₁ e₂
  obtain ⟨_, h₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨_, h₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ h₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ h₂ ex₂
  rw [hr₁, hr₂]
  obtain ⟨hb, ht, _, hk, _, _, hs, _⟩ := hpub
  change e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 at hs
  have hev := eventsCongr hb hs a (count m₂ a)
  rw [count_public m₁ m₂ a he₁ hmem, hev]
  have hkeep : keep e₁ = keep e₂ := by
    funext p
    simp [keep, stack, image, hb, ht, hk, hs]
  exact observedTrace e₁ e₂ _ _ _ _ rfl hkeep
    (calls_eq_nil_of_all _ _ (fun ev h => (eventInvariants e₂ a _ ev h).2))
    (calls_eq_nil_of_all _ _ (fun ev h => (eventInvariants e₂ a _ ev h).2))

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
  obtain ⟨_, r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨_, r₂⟩ := replay e₂ m₂ a he₂ ha₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walked).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walked).2.2
  obtain ⟨hb, _, _, _, _, _, hs, _⟩ := hpub
  change e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 at hs
  rw [h₁, h₂, count_public m₁ m₂ a he₁ hmem, eventsCongr hb hs]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

-- Concrete aligned execution image and disjoint length/output words in modeled RAM.
private def base : Addr := 0x8016a260
private def wArgs : Args := ⟨0x8016a2a0, 0x8016a2b0, 0x8016a2c0⟩
private def wMemory : Memory := fun p =>
  if 0x8016a260 ≤ p.toNat ∧ p.toNat < 0x8016a260 + 52 then linkedByte (p.toNat - 0x8016a260)
  else 0
private def wAddresses : List Nat := List.range' 0x8016a260 (0x8016a2d0 - 0x8016a260)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8016a260 ≤ p.toNat ∧ p.toNat + n ≤ 0x8016a2d0)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8016a2e0 else if i = 2 then 0x8016a2d0
    else if i = 10 then addr wArgs.bytes else if i = 11 then addr wArgs.length else if i = 12 then addr wArgs.out else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit base wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 52
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := Agrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := Placed wPerm base wMemory
  imageRead := ∀ q, Within base.toNat 52 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 52 q) : wPerm q 1 = true := by
  change 0x8016a260 ≤ q.toNat ∧ q.toNat < 0x8016a260 + 52 at hq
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
  have hcode : BytesLoaded base wMemory := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8016a260 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8016a260 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8016a260 + i < 0x8016a260 + 52 by omega]
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · have hz : count wMemory wArgs = 0 := by decide
    refine ⟨by decide, by decide, by decide, by decide, ?_, by unfold Fits; decide,
      by unfold Fits; decide, .inl hz, by unfold Apart; decide⟩
    unfold Fits
    rw [hz]
    decide
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl,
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x8016a2d0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a2d0 at hq
      omega
    · intro q hq h
      change 0x8016a2c0 ≤ q.toNat ∧ q.toNat < 0x8016a2c0 + 8 at hq
      change 0x8016a260 ≤ q.toNat ∧ q.toNat < 0x8016a260 + 52 at h
      omega
    · intro q hq
      change 0x8016a2d0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a2d0 at hq
      omega
    · intro q hq
      rcases hq with hq | hq
      · change 0x8016a2b0 ≤ q.toNat ∧ q.toNat < 0x8016a2b0 + 8 at hq
        exact decide_eq_true (by change 0x8016a260 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a2d0; omega)
      · have hz : count wMemory wArgs = 0 := by decide
        change Within wArgs.bytes (count wMemory wArgs) q at hq
        rw [hz] at hq
        unfold Within at hq
        omega
    · intro q hq
      change 0x8016a2c0 ≤ q.toNat ∧ q.toNat < 0x8016a2c0 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x8016a260 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a2d0; omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_all_zero

namespace Lantern.RISCV64.lantern_all_zero

abbrev machine := Lantern.Proofs.RISCV64.lantern_all_zero.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_all_zero.stepBound

theorem equal : Lantern.Reference.AllZero.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_all_zero.equal

theorem publicTrace : Lantern.Reference.AllZero.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_all_zero.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AllZero.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_all_zero.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_all_zero.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_all_zero.controlTrace

end Lantern.RISCV64.lantern_all_zero
