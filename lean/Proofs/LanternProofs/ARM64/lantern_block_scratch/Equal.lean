import LanternProofs.ARM64.lantern_block_scratch.Witness

namespace Lantern.Proofs.ARM64.lantern_block_scratch

open Arm64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- The exact public event traces allow just the query reads and one count write. -/
def boundedEvent (e : Env) (a : Args) (ev : Event) : Prop :=
  ev.low = e.state.sp ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses, (∃ j : Nat, j+8 ≤ 56 ∧ d = ⟨false,addr (a.view+j),8⟩) ∨ d = ⟨true,addr a.out,8⟩

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e a ev := by
  have quiet (i : Nat) : boundedEvent e a (quietEvent e i) := ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  have read (i j : Nat) (fit : j+8 ≤ 56) : boundedEvent e a (readEvent e i (a.view+j)) :=
    ⟨rfl,rfl,fun _ hd => Or.inl ⟨j,fit,List.mem_singleton.mp hd⟩⟩
  have write0 : boundedEvent e a (written e 71 a.out) :=
    ⟨rfl,rfl,fun _ hd => Or.inr (List.mem_singleton.mp hd)⟩
  have all : ∀ z ∈ events e m a, boundedEvent e a z := by
    simp only [events,pathTrace,sizesTrace,attestTrace,loadwithdrawalsTrace,withdrawalsTrace,loadpayloadTrace,payloadTrace,loadtransactionsTrace,transactionsTrace,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨read 0 0 (by decide),quiet 1,quiet 2,quiet 3,quiet 4,quiet 5,read 6 8 (by decide),quiet 7,read 8 16 (by decide),quiet 9,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨quiet 10,quiet 11,quiet 12,quiet 13,quiet 14,quiet 15,quiet 16,quiet 17,quiet 18,quiet 19,quiet 20,quiet 21,quiet 22,quiet 23,fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 24 24 (by decide),fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨quiet 25,quiet 26,quiet 27,quiet 28,quiet 29,quiet 30,quiet 31,quiet 32,quiet 33,quiet 34,quiet 35,quiet 36,quiet 37,quiet 38,fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 39 32 (by decide),fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨quiet 40,quiet 41,quiet 42,quiet 43,quiet 44,quiet 45,quiet 46,quiet 47,quiet 48,quiet 49,quiet 50,quiet 51,quiet 52,quiet 53,fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 54 40 (by decide),read 55 48 (by decide),quiet 56,fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨quiet 57,quiet 58,quiet 59,quiet 60,quiet 61,quiet 62,quiet 63,quiet 64,quiet 65,quiet 66,quiet 67,quiet 68,quiet 69,quiet 70,fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨write0,quiet 72,quiet 73,fun _ h => (List.not_mem_nil h).elim⟩⟩
  exact all ev h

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
  rcases (eventBound e m a ev hev).2.2 d hde with ⟨off,fit,rfl⟩ | rfl
  · exact readHeader he fit (List.mem_range.mp hj)
  · exact Lantern.Proofs.BlockScratch.inWord he (d := 0) (by decide) (List.mem_range.mp hj)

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
  exact Nat.le_refl 74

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
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f trace) := by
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
    spec.Guarantees .arm64 stepBound (stack e) m a (project e c.final (events e m a)) := by
  refine guaranteeFor e m a c.final (events e m a) c.outcome
    (fun p hp => allowed (e := e) he false p hp) (fun p hp => allowed (e := e) he true p hp)
    ?_ (noCalls e m a) (noStack e m a) (stepsBound e m a)
  exact c.frame

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  have eval : Exec e c.final (project e c.final (events e m a)) := ⟨_, c.walked, rfl⟩
  refine ⟨⟨c.final, _, eval⟩, ?_⟩
  intro f run hx
  change State at f
  obtain ⟨rfl, rfl⟩ := deterministic c (show Exec e f run from hx)
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem eventsEq {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    (_ent : Entry m₁ a) (pub : SamePublic e₁ e₂)
    (_bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, hs, _⟩ := pub
  simp only [events,pathTrace,sizesTrace,attestTrace,loadwithdrawalsTrace,withdrawalsTrace,loadpayloadTrace,payloadTrace,loadtransactionsTrace,transactionsTrace,
    readEvent,quietEvent,written,pcAt,hb,hs]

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

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  change State at f₁ f₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ (show Exec e₁ f₁ run₁ from hx₁)
  obtain ⟨_, rfl⟩ := deterministic c₂ (show Exec e₂ f₂ run₂ from hx₂)
  exact projectionTrace e₁ e₂ c₁.final c₂.final (events e₁ m₁ a) (events e₂ m₂ a) pub
    (eventsEq a he₁ pub fun p hp => bytes p hp (fun h => h)) (noCalls e₁ m₁ a) (noCalls e₂ m₂ a)

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace : BlockScratch.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [(DWalk.unique w₁ c₁.walked).2, (DWalk.unique w₂ c₂.walked).2, eventsEq a he₁ pub bytes]

end Lantern.Proofs.ARM64.lantern_block_scratch

namespace Lantern.ARM64.lantern_block_scratch

abbrev machine := Lantern.Proofs.ARM64.lantern_block_scratch.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_block_scratch.stepBound

theorem equal : Lantern.Reference.BlockScratch.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_block_scratch.equal

theorem publicTrace : Lantern.Reference.BlockScratch.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_block_scratch.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockScratch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_block_scratch.nonVacuity

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.BlockScratch.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.BlockScratch.spec.entry m₁ a)
    (h₂ : Lantern.Reference.BlockScratch.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.BlockScratch.spec.readable m₁ a p →
      ¬Lantern.Reference.BlockScratch.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.ARM64.lantern_block_scratch.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.ARM64.lantern_block_scratch.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.ARM64.lantern_block_scratch.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

end Lantern.ARM64.lantern_block_scratch
