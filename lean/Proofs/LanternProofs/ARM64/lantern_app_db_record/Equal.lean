import LanternProofs.ARM64.lantern_app_db_record.Witness

namespace Lantern.Proofs.ARM64.lantern_app_db_record


open Arm64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def boundedEvent (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event) : Prop :=
  ev.low = e.state.sp ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses, Entry m a → ∀ j, j < d.bytes →
    if d.write then writable m a (d.address + addr j) else readable m a (d.address + addr j)

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e m a ev := by
  have quiet (i : Nat) : boundedEvent e m a (quietEvent e i) :=
    ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  have read (i d : Nat) (hw : d+8 ≤ 16) : boundedEvent e m a (readEvent e i (a.view+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact readHeader he hw hj
  have write (i d : Nat) (hw : d+8 ≤ 8) : boundedEvent e m a (written e i (a.out+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact Lantern.Proofs.AppDbRecord.inWord he hw hj
  have record (i d : Nat) (ok : a.stop ≤ a.bytes) (hw : d+8 ≤ 80) : boundedEvent e m a (readEvent e i (a.base+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact readRecord he ok hw hj
  have join {l k : List Event} (pl : ∀ z ∈ l, boundedEvent e m a z)
      (pk : ∀ z ∈ k, boundedEvent e m a z) : ∀ z ∈ l ++ k, boundedEvent e m a z :=
    fun z hz => (List.mem_append.mp hz).elim (pl z) (pk z)
  have bounds : ∀ z ∈ boundsEvents e a, boundedEvent e m a z := by
    simp only [boundsEvents,List.forall_mem_cons]
    exact ⟨read 0 0 (by decide), read 1 8 (by decide), quiet 2, quiet 3, quiet 4, quiet 5, fun _ h => (List.not_mem_nil h).elim⟩
  rw [events] at h
  rcases List.mem_append.mp h with h|h
  case inr =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact write 19 0 (by decide)
    · exact quiet _
    · exact quiet _
  by_cases small : a.bytes < a.stop
  · simp only [prefixTrace,route,ite_eq_left small] at h
    exact bounds ev h
  have ok := Nat.le_of_not_gt small
  have len : ∀ z ∈ lengthEvents e a, boundedEvent e m a z := by
    simp only [lengthEvents,List.forall_mem_cons]
    exact ⟨quiet 6, quiet 7, record 8 72 ok (by decide), quiet 9, quiet 10, fun _ h => (List.not_mem_nil h).elim⟩
  have check : ∀ z ∈ checkEvents e a, boundedEvent e m a z := by
    simp only [checkEvents,List.forall_mem_cons]
    exact ⟨record 11 56 ok (by decide), record 12 64 ok (by decide), quiet 13, quiet 14, quiet 15, quiet 16, quiet 17, fun _ h => (List.not_mem_nil h).elim⟩
  have hit : ∀ z ∈ hitEvents e, boundedEvent e m a z := by
    simp only [hitEvents,List.forall_mem_cons]
    exact ⟨quiet 18, fun _ h => (List.not_mem_nil h).elim⟩
  simp only [prefixTrace,route,ite_eq_right small] at h
  split at h
  · exact join bounds len ev h
  split at h
  · exact join (join (join bounds len) check) hit ev h
  · exact join (join bounds len) check ev h

theorem allowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (events e m a)) :
    if w then writable m a p else readable m a p := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hp
  obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  obtain ⟨ev, hev, hde⟩ := List.mem_flatMap.mp hd
  have kind : d.write = w := beq_iff_eq.mp same
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
  rw [← kind]
  exact (eventBound e m a ev hev).2.2 d hde he j (List.mem_range.mp hj)

theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) : calls e (events e m a) = [] := by
  have silent : ∀ ev ∈ events e m a, ev.target = none :=
    fun ev h => (eventBound e m a ev h).2.1
  generalize events e m a = log at silent ⊢
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name h
  obtain ⟨ev, hev, target⟩ := List.mem_filterMap.mp h
  simp only [silent ev hev, Option.map_none] at target
  contradiction

theorem noStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (events e m a) = 0 := by
  unfold stackUse
  have mapped : (events e m a).map (fun ev => (e.state.sp - Event.low ev).toNat) =
      (events e m a).map (fun _ => 0) := by
    apply List.map_congr_left
    intro ev h
    rw [(eventBound e m a ev h).1, BitVec.sub_self]
    rfl
  rw [mapped]
  generalize events e m a = evs
  induction evs with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem stepsBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  simp only [events,prefixTrace,route,List.length_append]
  repeat' split
  all_goals
    simp only [boundsEvents,lengthEvents,checkEvents,hitEvents,List.length_append,List.length_cons,List.length_nil,stepBound] <;> decide

theorem deterministic {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (c : Completed e m a) {f : State} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final (events e m a) := by
  obtain ⟨tr, w, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := DWalk.unique w c.walked
  exact ⟨rfl, rfl⟩

private theorem guaranteeFor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : State) (trace : List Event)
    (res : result m a (get f 0).toNat f.mem.read8)
    (reads : ∀ p ∈ dataBytes e false trace, readable m a p)
    (writes : ∀ p ∈ dataBytes e true trace, writable m a p)
    (frame : ∀ p, ¬writable m a p → f.mem.read8 p = m p)
    (nocall : calls e trace = []) (depth : stackUse e trace = 0)
    (steps : trace.length ≤ stepBound m a) :
    (spec).Guarantees .arm64 stepBound (stack e) m a (project e f trace) := by
  refine ⟨res, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p outside _ _ => frame p outside, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, steps, rfl⟩
  · intro name h
    change name ∈ calls e trace at h
    rw [nocall] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e trace ≤ 0
    rw [depth]
    exact Nat.le_refl _

private theorem projectedGuarantees {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (_ha : admitted e m a) (c : Completed e m a) :
    (spec).Guarantees .arm64 stepBound (stack e) m a (project e c.final (events e m a)) := by
  refine guaranteeFor e m a c.final (events e m a) c.outcome
    (fun p hp => allowed (e := e) he false p hp) (fun p hp => allowed (e := e) he true p hp)
    ?_ (noCalls e m a) (noStack e m a) (stepsBound e m a)
  exact c.frame

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute he ha
  have eval : Exec e c.final (project e c.final (events e m a)) := ⟨_, c.walked, rfl⟩
  refine ⟨⟨c.final, _, eval⟩, ?_⟩
  intro f run hx
  change State at f
  obtain ⟨rfl, rfl⟩ := deterministic c (show Exec e f run from hx)
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem eventsEq {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    (ent : Entry m₁ a) (pub : SamePublic e₁ e₂)
    (bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, hs, _⟩ := pub
  by_cases small : a.bytes < a.stop
  · simp only [events,prefixTrace,route,ite_eq_left small,boundsEvents,quietEvent,readEvent,written,pcAt,hb,hs]
  obtain ⟨len,eq⟩ := publicValue ent (Nat.le_of_not_gt small) bytes
  simp only [events,prefixTrace,route,boundsEvents,lengthEvents,checkEvents,hitEvents,len,eq,
    quietEvent,readEvent,written,pcAt,hb,hs]

private theorem projectionTrace (e₁ e₂ : Env) (f₁ f₂ : State) (es₁ es₂ : List Event)
    (pub : SamePublic e₁ e₂) (same : es₁ = es₂)
    (no₁ : calls e₁ es₁ = []) (no₂ : calls e₂ es₂ = []) :
    let r₁ := project e₁ f₁ es₁
    let r₂ := project e₂ f₂ es₂
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w es₁ = dataBytes e₂ w es₂ := by
    rw [same]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, no₁.trans no₂.symm, rfl, congrArg List.length same⟩

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  change State at f₁ f₂
  obtain ⟨c₁⟩ := execute he₁ ha₁
  obtain ⟨c₂⟩ := execute he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ (show Exec e₁ f₁ run₁ from hx₁)
  obtain ⟨_, rfl⟩ := deterministic c₂ (show Exec e₂ f₂ run₂ from hx₂)
  exact projectionTrace e₁ e₂ c₁.final c₂.final (events e₁ m₁ a) (events e₂ m₂ a) pub
    (eventsEq a he₁ pub fun p hp => bytes p hp (fun h => h)) (noCalls e₁ m₁ a) (noCalls e₂ m₂ a)

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace : AppDbRecord.ControlTrace (machine) controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute he₁ ha₁
  obtain ⟨c₂⟩ := execute he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [(DWalk.unique w₁ c₁.walked).2, (DWalk.unique w₂ c₂.walked).2, eventsEq a he₁ pub bytes]


end Lantern.Proofs.ARM64.lantern_app_db_record

namespace Lantern.ARM64.lantern_app_db_record

abbrev machine := Lantern.Proofs.ARM64.lantern_app_db_record.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_app_db_record.stepBound

theorem equal : Lantern.Reference.AppDbRecord.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_app_db_record.equal

theorem publicTrace : Lantern.Reference.AppDbRecord.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_app_db_record.publicTrace

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.AppDbRecord.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.AppDbRecord.spec.entry m₁ a)
    (h₂ : Lantern.Reference.AppDbRecord.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.AppDbRecord.spec.readable m₁ a p →
      ¬Lantern.Reference.AppDbRecord.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.ARM64.lantern_app_db_record.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.ARM64.lantern_app_db_record.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.ARM64.lantern_app_db_record.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDbRecord.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_app_db_record.nonVacuity

end Lantern.ARM64.lantern_app_db_record
