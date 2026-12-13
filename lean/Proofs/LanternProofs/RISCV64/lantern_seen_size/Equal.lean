import LanternProofs.RISCV64.lantern_seen_size.Complete
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

private def keep (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (image e p)

private theorem callsNil (e : Env) (a : Args) (path : List Nat) :
    calls e (events e a path) = [] := by
  induction path with
  | nil => rfl
  | cons n path ih => exact ih

private theorem stackZero (e : Env) (a : Args) (x : List Nat) : stackUse e (events e a x) = 0 := by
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

private theorem loopLength (n : Nat) : (loopPath n).length = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopPath, List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem stepCount (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e a (offsets m a)).length ≤ 140 := by
  let x := outcome true m a
  change (events e a (checkedOffsets m a x ++ if x = .success then successOffsets else [148, 150])).length ≤ _
  by_cases hbad : x = .tooManyKeys
  · rw [hbad]
    change 9 ≤ 140
    decide
  have hk : roomKeys m a < 2 ^ 31 := by
    by_cases h : roomKeys m a < 2 ^ 31
    · exact h
    · exact (hbad (by simp [x, outcome, exitFor, Nat.le_of_not_gt h])).elim
  have hn := (loopCount_spec hk).1
  have hi : (beforeBits m a).length ≤ 112 := by
    simp only [indexedOffsets, setupOffsets, beforeBits, constantOffsets, List.length_cons,
      List.length_append, List.length_nil, loopLength]
    omega
  have hc : (checkedOffsets m a x).length ≤ (beforeBits m a).length + 22 := by
    cases x <;>
      simp [checkedOffsets, setupOffsets, bitsOffsets, blocksOffsets, headerOffsets,
        rootPrefixOffsets, rootSumOffsets, rootFinishOffsets, List.take]
  have hr : (if x = .success then successOffsets else [148, 150]).length ≤ 3 := by
    split <;> decide
  simp only [events, List.length_map, List.length_append]
  omega

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.cpu.reg 10).toNat r.final.cpu.mem := by
  rw [result_iff, r.status, r.memory]
  have h := exitSuccess_iff true (roomKeys m a) (roomBits m a) (roomBlocks m a)
    (roomHeaders m a) (roomRoots m a)
  change outcome true m a = .success ↔ _ at h
  by_cases hx : outcome true m a = .success
  · have hw := h.mp hx
    have hf : exact m a < 2 ^ 64 := hw.2
    change accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
      (u64At m (a.room + 24)) (u64At m (a.room + 32)) at hw
    simp only [hx, hw, ite_true]
    refine ⟨rfl, hf, ?_⟩
    rw [u64At_store64Mem _ _ _ he.2.2.2.1, addr_exact hf]
    rfl
  · have hw : ¬accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
      (u64At m (a.room + 24)) (u64At m (a.room + 32)) := fun h' => hx (h.mpr h')
    simp only [hx, hw, ite_false]
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem inReadWord {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (k : Nat) (hk : k + 8 ≤ 40) (p : Lantern.Reference.Address)
    (hp : p ∈ DataAccess.addresses ⟨false, addr (a.room + k), 8⟩) : readable m a p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  have h8 : j < 8 := List.mem_range.mp hj
  exact inRoom he.2.1 (by omega)

private theorem inWriteWord {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (p : Lantern.Reference.Address)
    (hp : p ∈ DataAccess.addresses ⟨true, addr a.size, 8⟩) : writable m a p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
  simpa only [Nat.add_zero] using (addr_within_sub (off := 0) he.2.2.2.1
    (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))

private theorem permitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (write : Bool) (path : List Nat) (p : Lantern.Reference.Address)
    (h : p ∈ dataBytes e write (events e a path)) :
    if write then writable m a p else readable m a p := by
  obtain ⟨ac, has, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hev, hw⟩ := List.mem_filter.mp has
  obtain ⟨ev, hes, hac⟩ := List.mem_flatMap.mp hev
  obtain ⟨off, _, rfl⟩ := List.mem_map.mp hes
  let accesses : Nat → List DataAccess := fun off => match off with
    | 0 => [⟨false, addr a.room, 8⟩]
    | 4 => [⟨false, addr (a.room + 8), 8⟩]
    | 8 => [⟨false, addr (a.room + 16), 8⟩]
    | 12 => [⟨false, addr (a.room + 24), 8⟩]
    | 116 => [⟨false, addr (a.room + 32), 8⟩]
    | 140 => [⟨true, addr a.size, 8⟩]
    | _ => []
  have hcases : ac ∈ accesses off := hac
  unfold accesses at hcases
  split at hcases
  all_goals try exact (List.not_mem_nil hcases).elim
  all_goals
    rw [List.mem_singleton] at hcases
    subst ac
    simp at hw
    subst write
  · exact inReadWord he 0 (by decide) p hp
  · exact inReadWord he 8 (by decide) p hp
  · exact inReadWord he 16 (by decide) p hp
  · exact inReadWord he 24 (by decide) p hp
  · exact inReadWord he 32 (by decide) p hp
  · exact inWriteWord he p hp


private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    r.final.cpu.mem p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : outcome true m a = .success
  · rw [ite_eq_left h]
    exact store64Mem_outside _ _ _ he.2.2.2.1 _ hp
  · rw [ite_eq_right h]

attribute [local irreducible] SeenSize.result

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 140)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a run := by
  have out : spec.result m a run.status run.after := by simpa only [spec] using status
  have wr : ∀ p ∈ run.writes, spec.writable m a p ∨ spec.resourceFootprint m a p :=
    fun p hp => Or.inl (writes p hp)
  have re : ∀ p ∈ run.reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p :=
    fun p hp => Or.inl (reads p hp)
  have same : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → run.after p = m p := fun p hp _ _ => fixed p hp
  have rb : run.status ≠ 0 → ∀ p, spec.state m a p → run.after p = m p :=
    fun _ _ h => False.elim h
  have callsOk : ∀ c ∈ run.calls, c ∈ spec.callees := by
    intro c hc
    rw [called] at hc
    exact (List.not_mem_nil hc).elim
  have stackOk : run.stack ≤ spec.stackBound .riscv64 m a := stacked
  have stepsOk : run.steps ≤ stepBound m a := bounded
  have effectsOk : spec.effects m a run.status run.effects := effects
  exact ⟨out, wr, re, same, rb, fun _ => effects, callsOk, stackOk, stepsOk, effectsOk⟩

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
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 140) (called : calls e es = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a r := by
  subst r
  apply assemble e m a (project e f es)
  · simpa only [project] using status
  · exact reads
  · exact writes
  · exact fixed
  · exact Nat.le_of_eq stacked
  · exact bounded
  · exact called
  · rfl

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e a (offsets m a))) := by
  apply observedGuarantees e m a r.final.cpu (events e a (offsets m a)) _ rfl
  · exact projectedResult e m a he ha r
  · exact permitted e m a he false _
  · exact permitted e m a he true _
  · exact unchanged e m a he ha r
  · exact stackZero e a _
  · exact stepCount e m a
  · exact callsNil e a _


private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e a (offsets m a)) := by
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
  let es := events e a (offsets m a)
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

private theorem offsetsEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    offsets m₁ a = offsets m₂ a := by
  have eq (j : Nat) (hj : j + 8 ≤ 40) : u64At m₁ (a.room + j) = u64At m₂ (a.room + j) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    rw [Nat.add_assoc]
    exact h _ (inRoom (j := j + i) he.2.1 (by omega)) not_false
  have keys : roomKeys m₁ a = roomKeys m₂ a := eq 0 (by decide)
  have bits : roomBits m₁ a = roomBits m₂ a := eq 8 (by decide)
  have blocks : roomBlocks m₁ a = roomBlocks m₂ a := eq 16 (by decide)
  have headers : roomHeaders m₁ a = roomHeaders m₂ a := eq 24 (by decide)
  have roots : roomRoots m₁ a = roomRoots m₂ a := eq 32 (by decide)
  unfold offsets checkedOffsets beforeBits indexedOffsets
  simp only [outcome, keys, bits, blocks, headers, roots]
  rfl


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
  have hout := offsetsEq he₁ hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hev : events e₁ a (offsets m₂ a) = events e₂ a (offsets m₂ a) := by
    unfold events
    apply List.map_congr_left
    intro off _
    simp only [atOffset, hb, hp]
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
  rw [h₁, h₂, offsetsEq he₁ hmem]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  rw [show events e₁ a (offsets m₂ a) = events e₂ a (offsets m₂ a) by
    unfold events
    apply List.map_congr_left
    intro off _
    simp only [atOffset, hb, hp]]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

/-- Word-aligned placements with room for the witness within the Sail scalar RAM window. -/
abbrev PlacementRange (b : Nat) : Prop :=
  0x80000000 ≤ b ∧ b % 4 = 0 ∧ b + 256 ≤ 0x100000000

/-- The zero-based linked image is translated into the Sail scalar RAM window. -/
abbrev linkedPlacement (entry : Nat) : Nat := 0x80000000 + entry

def PlacementWitness (preset : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = preset ∧ spec.entry m a ∧ machine.admissible e m a

private def frame (b : Nat) : Nat := ((b + 15) / 16) * 16

private theorem frameBounds (b : Nat) : b ≤ frame b ∧ frame b ≤ b + 15 := by
  unfold frame
  omega

private theorem frameAligned (b : Nat) : frame b % 16 = 0 := by
  unfold frame
  omega

private def wArgs (preset : Preset) (b : Nat) : Args :=
  ⟨preset, frame b + 160, frame b + 200⟩

private def wMemory (b : Nat) : Memory := fun p =>
  if b ≤ p.toNat ∧ p.toNat < b + 152 then linkedByte (p.toNat - b)
  else 0

private def wAddresses (b : Nat) : List Nat := List.range' b (frame b + 240 - b)

private def wPerm (b : Nat) (p : Addr) (n : Nat) : Bool :=
  decide (b ≤ p.toNat ∧ p.toNat + n ≤ frame b + 240)

private def wCpu (preset : Preset) (b : Nat) : CPU := {
  pc := addr b
  regs := fun i => if i = 1 then addr (frame b + 224) else if i = 2 then addr (frame b + 208)
    else if i = 10 then addr (wArgs preset b).room else if i = 11 then addr (wArgs preset b).size else 0
  mem := wMemory b
}

private def wRam (b : Nat) := Std.ExtHashMap.ofList
  ((wAddresses b).map fun q => (q, wMemory b (addr q)))

private def wSail (preset : Preset) (b : Nat) : SailMachine :=
  scalarStateInit (addr b) (wCpu preset b).regs (wRam b)

set_option cleanup.letToHave false in
private def wEnv (preset : Preset) (b : Nat) : Env := {
  sail := wSail preset b
  cpu := wCpu preset b
  base := addr b
  textBytes := 152
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := Agrees (wPerm b) (wSail preset b) (wCpu preset b)
  board := ScalarBoard (wSail preset b)
  placed := Placed (wPerm b) (addr b) (wMemory b)
  imageRead := ∀ q, Within (addr b).toNat 152 q → wPerm b q 1 = true
  canRead := wPerm b
  canWrite := wPerm b
  execRun := SailWalk (wPerm b)
}

private theorem wImage {b : Nat} (hb : (addr b).toNat = b) (q : Addr)
    (hq : Within (addr b).toNat 152 q) : wPerm b q 1 = true := by
  unfold Within at hq
  rw [hb] at hq
  have := (frameBounds b).1
  exact decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 240; omega)

private theorem wRamAgrees (preset : Preset) (b : Nat) :
    RAMAgrees (wPerm b) (wMemory b) (wSail preset b) := by
  intro p hp
  have hrange : b ≤ p.toNat ∧ p.toNat + 1 ≤ frame b + 240 := decide_eq_true_eq.mp hp
  have hmemIn : p.toNat ∈ wAddresses b :=
    List.mem_range'.mpr ⟨p.toNat - b, by omega, by omega⟩
  have hkv : (p.toNat, wMemory b p) ∈ (wAddresses b).map (fun q => (q, wMemory b (addr q))) :=
    List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
  have hpair : ((wAddresses b).map (fun q => (q, wMemory b (addr q)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (wRam b)[p.toNat]? = some (wMemory b p)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv

/-- The translated instruction, data, stack and return addresses have an admitted Sail state. -/
theorem nonVacuityAt (preset : Preset) (b : Nat) (h : PlacementRange b) :
    PlacementWitness preset b := by
  obtain ⟨hlo, halign, hhi⟩ := h
  obtain ⟨hframeLo, hframeHi⟩ := frameBounds b
  have hframe := frameAligned b
  have hb : (addr b).toNat = b := addr_exact (by omega)
  have hsp : (addr (frame b + 208)).toNat = frame b + 208 := addr_exact (by omega)
  have hra : (addr (frame b + 224)).toNat = frame b + 224 := addr_exact (by omega)
  have hcode : BytesLoaded (addr b) (wMemory b) := by
    intro i hi
    have hpc : (addr b + addr i).toNat = b + i := by
      rw [BitVec.toNat_add, hb, addr_exact (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show b + i < b + 152 by omega]
  refine ⟨wEnv preset b, wMemory b, wArgs preset b, hb, rfl, ?_, ?_⟩
  · change (frame b + 160) % 8 = 0 ∧ Fits (frame b + 160) 40 ∧
      (frame b + 200) % 8 = 0 ∧ Fits (frame b + 200) 8 ∧ Apart (frame b + 160) 40 (frame b + 200) 8
    unfold Fits Apart
    omega
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu preset b) _, wRamAgrees preset b⟩
        placed := ⟨?_, ?_, hcode, wImage hb⟩
        imageRead := wImage hb
        memory := fun _ => rfl
        pc := by change addr b = addr b + 0; simp
        argCount := by change 2 ≤ 8; decide
        argRegs := ?_
        argFit := ?_
        spAligned := ?_
        stackBound := rfl
        stackRAM := ?_
        raEven := ?_
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · cases preset
      · exact ⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩
      · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
    · intro q hq
      have hq' : b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 240 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · change 0x80000000 ≤ (addr b).toNat ∧ (addr b).toNat + 152 ≤ 0x100000000
      rw [hb]
      omega
    · change (addr b).toNat % 4 = 0
      rwa [hb]
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro n hn
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> omega
    · change (addr (frame b + 208)).toNat % 16 = 0
      rw [hsp]
      omega
    · change 0x80000000 + 0 ≤ (addr (frame b + 208)).toNat ∧
        (addr (frame b + 208)).toNat ≤ 0x100000000
      rw [hsp]
      omega
    · change (addr (frame b + 224)).toNat % 2 = 0
      rw [hra]
      omega
    · intro q hq
      change (addr (frame b + 208)).toNat - 0 ≤ q.toNat ∧
        q.toNat < (addr (frame b + 208)).toNat at hq
      omega
    · intro q hq himage
      change frame b + 200 ≤ q.toNat ∧ q.toNat < frame b + 200 + 8 at hq
      change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 152 at himage
      rw [hb] at himage
      omega
    · intro q hq
      change (addr (frame b + 208)).toNat - 0 ≤ q.toNat ∧
        q.toNat < (addr (frame b + 208)).toNat at hq
      omega
    · intro q hq
      change frame b + 160 ≤ q.toNat ∧ q.toNat < frame b + 160 + 40 at hq
      exact decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 240; omega)
    · intro q hq
      change frame b + 200 ≤ q.toNat ∧ q.toNat < frame b + 200 + 8 at hq
      have hp : wPerm b q 1 = true :=
        decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 240; omega)
      exact ⟨hp, hp⟩

theorem linkedNonVacuityAt (preset : Preset) (entry : Nat)
    (h : PlacementRange (linkedPlacement entry)) : PlacementWitness preset (linkedPlacement entry) :=
  nonVacuityAt preset (linkedPlacement entry) h

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := linkedNonVacuityAt .minimal 0 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.RISCV64.lantern_seen_size

namespace Lantern.RISCV64.lantern_seen_size

abbrev machine := Lantern.Proofs.RISCV64.lantern_seen_size.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_seen_size.stepBound

theorem equal : Lantern.Reference.SeenSize.spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_seen_size.equal
theorem publicTrace : Lantern.Reference.SeenSize.spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_seen_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.RISCV64.lantern_seen_size.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_seen_size.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_seen_size.controlTrace

end Lantern.RISCV64.lantern_seen_size
