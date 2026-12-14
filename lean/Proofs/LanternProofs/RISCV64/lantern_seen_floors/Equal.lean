import LanternProofs.RISCV64.lantern_seen_floors.Witness

namespace Lantern.Proofs.RISCV64.lantern_seen_floors

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 8192

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- The exact public event traces allow just these four reads and three writes. -/
def boundedEvent (e : Env) (a : Args) (ev : Event) : Prop :=
  ev.sp = get e.cpu 2 ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses,
    d = ⟨false, addr a.timeView, 8⟩ ∨ d = ⟨false, addr (a.timeView + 8), 8⟩ ∨
    d = ⟨false, addr (a.timeView + durationOffset), 8⟩ ∨
    d = ⟨false, addr (a.timeView+56), 8⟩ ∨ d = ⟨true, addr a.out, 8⟩ ∨
    d = ⟨true, addr (a.out+8), 8⟩ ∨ d = ⟨true, addr (a.out+16), 8⟩

theorem roundsQuiet (e : Env) (d : Word) (regs : Registers) (n : Nat) (ev : Event)
    (h : ev ∈ allRounds e d regs n) : ∃ i, ev = quietEvent e i := by
  induction n generalizing regs with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    simp only [allRounds, List.mem_append] at h
    rcases h with now | later
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp now
      exact ⟨i, rfl⟩
    · exact ih _ later

theorem bodyBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ bodyTrace e m a) : boundedEvent e a ev := by
  have quiet (i : Nat) : boundedEvent e a (quietEvent e i) := ⟨rfl, rfl, fun _ hd => (List.not_mem_nil hd).elim⟩
  have initial : ∀ ev ∈ startTrace e a, boundedEvent e a ev := by
    intro ev h
    simp only [startTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact quiet _
    · exact ⟨rfl, rfl, fun _ hd => Or.inl (List.mem_singleton.mp hd)⟩
    · exact ⟨rfl, rfl, fun _ hd => Or.inr (Or.inl (List.mem_singleton.mp hd))⟩
    · exact quiet _
  simp only [bodyTrace, List.mem_append] at h
  rcases h with stem | loop
  · exact initial _ stem
  · split at loop
    · exact (List.not_mem_nil loop).elim
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at loop
      rcases loop with (rfl | rfl | rfl) | rest
      · exact quiet _
      · exact ⟨rfl, rfl, fun _ hd => Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hd)))⟩
      · exact quiet _
      · split at rest
        · exact (List.not_mem_nil rest).elim
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at rest
          rcases rest with (rfl | rfl) | rest
          · exact quiet _
          · exact quiet _
          · obtain ⟨i, rfl⟩ := roundsQuiet _ _ _ _ _ rest
            exact quiet i

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e a ev := by
  have quiet (i : Nat) : boundedEvent e a (quietEvent e i) := ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  simp only [events,prefixTrace,List.mem_append] at h
  rcases h with (((pre|sy)|ep)|f)|last
  · exact bodyBound _ _ _ _ pre
  · unfold syncTrace at sy
    split at sy <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at sy
    · rcases sy with rfl|rfl <;> exact quiet _
    · rcases sy with (rfl|rfl)|rfl <;> exact quiet _
  · unfold epochTrace at ep
    split at ep <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ep
    · rcases ep with (rfl|rfl|rfl)|rfl <;> exact quiet _
    · rcases ep with ((rfl|rfl|rfl)|rfl)|rfl <;> exact quiet _
  · simp only [finalTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with (rfl|rfl|rfl|rfl)|f
    · exact ⟨rfl,rfl,fun _ hd => (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hd)))))⟩
    · exact quiet _
    · exact quiet _
    · exact quiet _
    · split at f
      · contradiction
      · rw [List.mem_singleton.mp f];exact quiet _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl|rfl|rfl|rfl|rfl
    · exact ⟨rfl,rfl,fun _ hd => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hd))))))⟩
    · exact ⟨rfl,rfl,fun _ hd => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hd)))))))⟩
    · exact ⟨rfl,rfl,fun _ hd => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hd)))))))⟩
    · exact quiet _
    · exact quiet _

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
  rcases (eventBound e m a ev hev).2.2 d hde with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact readTime he (List.mem_range.mp hj)
  · exact readGenesis he (List.mem_range.mp hj)
  · exact readDuration he (List.mem_range.mp hj)
  · exact readFinal he (List.mem_range.mp hj)
  · exact writeSlot he (List.mem_range.mp hj)
  · exact Lantern.Proofs.SeenFloors.inWord he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact Lantern.Proofs.SeenFloors.inWord he (d := 16) (by decide) (List.mem_range.mp hj)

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
  have mapped : (events e m a).map (fun ev => (get e.cpu 2 - Event.sp ev).toNat) =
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
  have rounds := allRoundsBound e (inputWords m a).2.2
    ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64
  have body : (bodyTrace e m a).length ≤ 780 := by
    unfold bodyTrace
    simp only [List.length_append, startTrace, List.length_cons, List.length_nil]
    split
    · decide
    · simp only [List.length_append, List.length_cons, List.length_nil]
      split
      · decide
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  have sy : (syncTrace e m a).length ≤ 3 := by unfold syncTrace; split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
  have ep : (epochTrace e m a).length ≤ 5 := by unfold epochTrace; split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
  have f : (finalTrace e m a).length ≤ 5 := by unfold finalTrace; split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
  simp only [events,prefixTrace,List.length_append,List.length_cons,List.length_nil,stepBound];omega

theorem deterministic {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (c : Completed e m a) {f : Final} {run : Lantern.Contract.Run}
    (hx : Exec e f run) : f = c.final ∧ run = project e c.final.cpu (events e m a) := by
  obtain ⟨tr, w, hproj⟩ := hx
  rw [ha.1.execRun] at w
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique w c.walked
  have hf : f = c.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨c.final.sail, c.final.cpu⟩ := by rw [hs, hc]
      _ = c.final := by cases c.final; rfl
  exact ⟨hf, by rw [hproj, hf, ht]⟩

private theorem guaranteeFor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : CPU) (tr : List Event)
    (res : result m a (f.reg 10).toNat f.mem)
    (reads : ∀ p ∈ dataBytes e false tr, readable m a p)
    (writes : ∀ p ∈ dataBytes e true tr, writable m a p)
    (frame : ∀ p, ¬writable m a p → f.mem p = m p)
    (nocall : calls e tr = []) (depth : stackUse e tr = 0)
    (steps : tr.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  refine ⟨res, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p outside _ _ => frame p outside, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, steps, rfl⟩
  · intro name h
    change name ∈ calls e tr at h
    rw [nocall] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e tr ≤ 0
    rw [depth]
    exact Nat.le_refl _

private theorem projectedGuarantees {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (_ha : admitted e m a) (c : Completed e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e c.final.cpu (events e m a)) := by
  refine guaranteeFor e m a c.final.cpu (events e m a) c.outcome
    (fun p hp => allowed (e := e) he false p hp) (fun p hp => allowed (e := e) he true p hp)
    ?_ (noCalls e m a) (noStack e m a) (stepsBound e m a)
  exact c.frame

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  have eval : Exec e c.final (project e c.final.cpu (events e m a)) := by
    refine ⟨events e m a, ?_, rfl⟩
    rw [ha.1.execRun]
    exact c.walked
  refine ⟨⟨c.final, _, eval⟩, ?_⟩
  intro f run hx
  change Final at f
  obtain ⟨rfl, rfl⟩ := deterministic ha c (show Exec e f run from hx)
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem eventsEq {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    (ent : Entry m₁ a) (pub : SamePublic e₁ e₂)
    (bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, _, hs, _⟩ := pub
  obtain ⟨ht, hg, hd⟩ := publicValues ent bytes
  have quietEq : quietEvent e₁ = quietEvent e₂ := by
    funext i
    simp only [quietEvent, pcAt, hb, hs]
  have roundsEq (d : Word) (rs : Registers) (left : Nat) :
      allRounds e₁ d rs left = allRounds e₂ d rs left := by
    induction left generalizing rs with
    | zero => rfl
    | succ k ih => simp only [allRounds, roundEvents, quietEq, ih]
  have slotEq : slot m₁ a = slot m₂ a := by simp only [slot_eq,ht,hg,hd]
  simp only [events,prefixTrace,syncTrace,epochTrace,finalTrace,epoch,slotEq,finalAgree ent bytes,
    bodyTrace, startTrace, inputWords, readEvent, written, pcAt, hb, hs,
    quietEq, ht, hg, hd, roundsEq,get]
  <;> rfl

private theorem projectionTrace (e₁ e₂ : Env) (f₁ f₂ : CPU) (es₁ es₂ : List Event)
    (pub : SamePublic e₁ e₂) (same : es₁ = es₂)
    (no₁ : calls e₁ es₁ = []) (no₂ : calls e₂ es₂ = []) :
    let r₁ := project e₁ f₁ es₁
    let r₂ := project e₂ f₂ es₂
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w es₁ = dataBytes e₂ w es₂ := by
    rw [same]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, no₁.trans no₂.symm, rfl, congrArg List.length same⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ (show Exec e₁ f₁ run₁ from hx₁)
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ (show Exec e₂ f₂ run₂ from hx₂)
  exact projectionTrace e₁ e₂ c₁.final.cpu c₂.final.cpu (events e₁ m₁ a) (events e₂ m₂ a) pub
    (eventsEq a he₁ pub fun p hp => bytes p hp (fun h => h)) (noCalls e₁ m₁ a) (noCalls e₂ m₂ a)

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : SeenFloors.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [ha₁.1.execRun] at w₁
  rw [ha₂.1.execRun] at w₂
  rw [(GenericSailWalk.unique w₁ c₁.walked).2.2, (GenericSailWalk.unique w₂ c₂.walked).2.2,
    eventsEq a he₁ pub bytes]

end Lantern.Proofs.RISCV64.lantern_seen_floors

namespace Lantern.RISCV64.lantern_seen_floors

abbrev machine := Lantern.Proofs.RISCV64.lantern_seen_floors.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_seen_floors.stepBound

theorem equal : Lantern.Reference.SeenFloors.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_seen_floors.equal

theorem publicTrace : Lantern.Reference.SeenFloors.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_seen_floors.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFloors.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_seen_floors.nonVacuity

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.SeenFloors.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.SeenFloors.spec.entry m₁ a)
    (h₂ : Lantern.Reference.SeenFloors.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.SeenFloors.spec.readable m₁ a p →
      ¬Lantern.Reference.SeenFloors.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.RISCV64.lantern_seen_floors.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.RISCV64.lantern_seen_floors.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_seen_floors.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

end Lantern.RISCV64.lantern_seen_floors
