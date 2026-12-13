import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Composed
import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Witness
import LanternProofs.GenesisSize.Public

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize

set_option maxHeartbeats 4000000

def Permitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (d : DataAccess) : Prop :=
  ∀ q ∈ d.addresses, stack e q ∨ if d.write then writable m a q else readable m a q

def Allowed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (es : List Event) : Prop :=
  ∀ ev ∈ es, ev.target = none ∧ (e.state.sp-ev.low).toNat ≤ 112 ∧
    ∀ d ∈ ev.accesses, Permitted e m a d

theorem Allowed.append {e : Env} {m : Lantern.Reference.Memory} {a : Args} {x y : List Event}
    (hx : Allowed e m a x) (hy : Allowed e m a y) : Allowed e m a (x++y) :=
  fun r hr => (List.mem_append.mp hr).elim (hx r) (hy r)

theorem lowDepth (e : Env) : (e.state.sp-stackBase e).toNat = 112 := by
  unfold stackBase
  rw [show e.state.sp-(e.state.sp-112) = (112 : BitVec 64) by bv_omega]
  rfl

theorem eventAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (i : Nat) {sp : BitVec 64} {ac : List DataAccess}
    (hs : sp = e.state.sp ∨ sp = stackBase e) (hd : ∀ d ∈ ac, Permitted e m a d) :
    Allowed e m a [instructionEvent e i sp ac] := by
  intro ev he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨rfl, ?_, hd⟩
  rcases hs with rfl | rfl
  · change (e.state.sp-e.state.sp).toNat ≤ 112
    rw [BitVec.sub_self]
    decide
  · exact Nat.le_of_eq (lowDepth e)

theorem pureAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (i : Nat) :
    Allowed e m a [instructionEvent e i (stackBase e) []] :=
  eventAllowed i (.inr rfl) (fun _ hd => (List.not_mem_nil hd).elim)

theorem spanPermitted {e : Env} {m : Lantern.Reference.Memory} {a : Args} {w : Bool} {b : BitVec 64}
    (h : ∀ j < 8, stack e (b+addr j) ∨ if w then writable m a (b+addr j) else readable m a (b+addr j)) :
    Permitted e m a ⟨w,b,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact h j (List.mem_range.mp hj)

theorem pairPermitted {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (w : Bool) {off : Nat} (hf : off+8 ≤ 104) :
    ∀ d ∈ pairAccesses e w off, Permitted e m a d := by
  intro d hd
  simp only [pairAccesses, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact spanPermitted (fun _ hj => .inl (slotStack e ha.2.stackBytes ha.2.stackRoom (by omega) hj))
  · exact spanPermitted (fun _ hj => .inl (slotStack e ha.2.stackBytes ha.2.stackRoom hf hj))

theorem saveAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    Allowed e m a (saveEvents e 7) := by
  intro ev he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hb : j < 7 := List.mem_range.mp hj
  unfold saveEvent
  split
  · exact eventAllowed 0 (.inl rfl) (pairPermitted ha true (by decide)) _ (List.mem_singleton_self _)
  · split
    · exact pureAllowed 1 _ (List.mem_singleton_self _)
    · exact eventAllowed j (.inr rfl) (pairPermitted ha true (by omega)) _ (List.mem_singleton_self _)

theorem restoreAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    Allowed e m a (epilogueEvents e a.preset) := by
  unfold epilogueEvents
  apply Allowed.append _ (eventAllowed _ (.inl rfl) (fun _ hd => (List.not_mem_nil hd).elim))
  apply Allowed.append _ (eventAllowed _ (.inr rfl) (pairPermitted ha false (by decide)))
  intro ev he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hb : j < 5 := List.mem_range.mp hj
  exact eventAllowed _ (.inr rfl) (pairPermitted ha false (by omega)) _ (List.mem_singleton_self _)

theorem setupAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} :
    Allowed e m a (setupEvents e a.preset) := by
  unfold setupEvents fixedEvents
  apply Allowed.append ((pureAllowed 7).append (pureAllowed 8))
  split
  · exact (pureAllowed 9).append (pureAllowed 10)
  · exact pureAllowed 9

theorem fieldAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} {b off : Nat}
    (k : Nat) (h : ∀ j < 8, readable m a (addr (b+off)+addr j)) :
    Allowed e m a [fieldEvent e k b off] := by
  apply eventAllowed k (.inr rfl)
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact spanPermitted (fun j hj => .inr (h j hj))

theorem countAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : entry m a) :
    Allowed e m a (countEvents e a) := by
  unfold countEvents
  apply Allowed.append _ (pureAllowed _)
  apply Allowed.append _ (pureAllowed _)
  apply Allowed.append (fieldAllowed _ (fun j hj => by rw [Nat.add_zero]; exact depositByte he hj))
  exact fieldAllowed _ (fun j hj => fieldByte he (off := 0) (by decide) hj)

theorem termAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (t : Term) (n : Nat) :
    Allowed e m a (termEvents e a.preset t n) := by
  intro ev hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact pureAllowed _ _ (List.mem_singleton_self _)

theorem laterAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : entry m a) (l : LaterTerm)
    (x : Counts) : Allowed e m a (laterEvents e a l x) := by
  apply Allowed.append _ (termAllowed _ _)
  exact fieldAllowed _ (fun j hj => fieldByte he (off := l.offset) (by cases l <;> decide) hj)

theorem successAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    Allowed e m a (successEvents e a) := by
  unfold successEvents
  apply Allowed.append _ (restoreAllowed ha)
  have hw : Allowed e m a [instructionEvent e (successIndex a.preset) (stackBase e) [⟨true,addr a.size,8⟩]] := by
    apply eventAllowed _ (.inr rfl)
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact spanPermitted (fun _ hj => .inr (outByte he hj))
  exact hw.append ((pureAllowed _).append (pureAllowed _))

theorem allAllowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (x : Counts) : Allowed e m a (expectedEvents e a x) := by
  have hfail : Allowed e m a (failureEvents e a.preset) := (pureAllowed _).append (restoreAllowed ha)
  unfold expectedEvents
  apply Allowed.append ((saveAllowed ha).append (setupAllowed.append (countAllowed he)))
  unfold afterCountEvents
  split
  · exact hfail
  · unfold validatorEvents
    apply Allowed.append (termAllowed _ _)
    split
    · exact hfail
    · unfold voteEvents
      apply Allowed.append (laterAllowed he _ _)
      split
      · exact hfail
      · unfold rootEvents
        apply Allowed.append (laterAllowed he _ _)
        split
        · exact hfail
        · unfold attestationEvents
          apply Allowed.append (laterAllowed he _ _)
          split
          · exact hfail
          · exact successAllowed ha he

theorem allBounded (e : Env) (a : Args) (x : Counts) : (expectedEvents e a x).length ≤ 53 := by
  have ht (t : Term) (n : Nat) : (termEvents e a.preset t n).length ≤ 6 := by
    simp only [termEvents, instructionsEvents, List.length_map, List.length_range]
    split <;> decide
  have hl (t : LaterTerm) : (laterEvents e a t x).length ≤ 7 := by
    simp only [laterEvents, List.length_append, List.length_singleton]
    have := ht t.term (t.quantity x)
    omega
  have hsetup : (setupEvents e a.preset).length ≤ 4 := by
    unfold setupEvents fixedEvents
    by_cases h : a.preset = .mainnet
    · rw [ite_eq_left h]
      change 4 ≤ 4
      decide
    · rw [ite_eq_right h]
      change 3 ≤ 4
      decide
  have ha : (attestationEvents e a x).length ≤ 17 := by
    unfold attestationEvents
    rw [List.length_append]
    have := hl .attestations
    split
    · have h : (failureEvents e a.preset).length = 8 := rfl
      omega
    · have h : (successEvents e a).length = 10 := rfl
      omega
  have hr : (rootEvents e a x).length ≤ 24 := by
    unfold rootEvents
    rw [List.length_append]
    have := hl .roots
    split
    · have h : (failureEvents e a.preset).length = 8 := rfl
      omega
    · omega
  have hv : (voteEvents e a x).length ≤ 31 := by
    unfold voteEvents
    rw [List.length_append]
    have := hl .votes
    split
    · have h : (failureEvents e a.preset).length = 8 := rfl
      omega
    · omega
  have hval : (validatorEvents e a x).length ≤ 37 := by
    unfold validatorEvents
    rw [List.length_append]
    have := ht .validators (validatorCount x)
    split
    · have h : (failureEvents e a.preset).length = 8 := rfl
      omega
    · omega
  have hc : (afterCountEvents e a x).length ≤ 37 := by
    unfold afterCountEvents
    split
    · have h : (failureEvents e a.preset).length = 8 := rfl
      omega
    · exact hval
  unfold expectedEvents
  simp only [List.length_append]
  have hs : (saveEvents e 7).length = 7 := rfl
  have hn : (countEvents e a).length = 4 := rfl
  omega

theorem projectedBytes {e : Env} {m : Lantern.Reference.Memory} {a : Args} {es : List Event}
    (h : Allowed e m a es) (w : Bool) {q : BitVec 64} (hq : q ∈ dataBytes e w es) :
    if w then writable m a q else readable m a q := by
  simp only [dataBytes, List.mem_filter, List.mem_flatMap, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hq
  obtain ⟨⟨d,⟨⟨ev,hev,hd⟩,rfl⟩,hb⟩,⟨hs,_⟩⟩ := hq
  rcases (h ev hev).2.2 d hd q hb with he | he
  · exact (hs he).elim
  · exact he

theorem projectedCalls {e : Env} {m : Lantern.Reference.Memory} {a : Args} {es : List Event}
    (h : Allowed e m a es) : calls e es = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro ev hev
  change Option.map e.calleeName ev.target = none
  rw [(h ev hev).1]
  rfl

theorem projectedStack {e : Env} {m : Lantern.Reference.Memory} {a : Args} {es : List Event}
    (h : Allowed e m a es) : stackUse e es ≤ 112 := by
  have aux (xs : List Nat) (n : Nat) (hn : n ≤ 112) (hx : ∀ j ∈ xs, j ≤ 112) :
      xs.foldl max n ≤ 112 := by
    induction xs generalizing n with
    | nil => exact hn
    | cons j xs ih =>
      apply ih _ (Nat.max_le.mpr ⟨hn, hx j List.mem_cons_self⟩)
      exact fun q hq => hx q (List.mem_cons_of_mem _ hq)
  apply aux _ _ (by decide)
  intro j hj
  obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp hj
  exact (h ev hev).2.1

attribute [local irreducible] expectedEvents

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f,es,hw,hret,hr,hfix,rfl⟩ := executionExists ha he
  let ev := expectedEvents e a (Counts.fromMemory m a)
  refine ⟨⟨f,project e f ev,⟨ev,hw,rfl⟩⟩,?_⟩
  intro g run hex
  change State at g
  obtain ⟨tr,ht,rfl⟩ := hex
  obtain ⟨rfl,rfl⟩ := DWalk.unique ht hw
  have hs : Allowed e m a ev := allAllowed ha he _
  refine ⟨⟨hr, fun _ hp => Or.inl (projectedBytes hs true hp), fun _ hp => Or.inl (projectedBytes hs false hp),
    fun _ hp _ hn => hfix _ hn hp, fun _ _ h => h.elim, fun _ => rfl,
    ?_, projectedStack hs, allBounded e a _, rfl⟩,hret⟩
  intro name h
  change name ∈ calls e ev at h
  rw [projectedCalls hs] at h
  exact (List.not_mem_nil h).elim

attribute [local semireducible] expectedEvents

theorem publicEvents {e f : Env} (a : Args) (x : Counts) (hb : e.base = f.base)
    (hs : e.state.sp = f.state.sp) : expectedEvents e a x = expectedEvents f a x := by
  have hs' : saveEvent e = saveEvent f := by
    funext j
    simp only [saveEvent, instructionEvent, pairAccesses, frameSlot, stackBase, hb, hs]
  simp only [expectedEvents, saveEvents, hs', setupEvents, fixedEvents, countEvents, fieldEvent,
    afterCountEvents, validatorEvents, voteEvents, rootEvents, attestationEvents, laterEvents, termEvents,
    instructionsEvents, failureEvents, successEvents, epilogueEvents, restoreEvents, instructionEvent,
    pairAccesses, frameSlot, stackBase, hb, hs]

attribute [local irreducible] expectedEvents

private theorem keepEq {e f : Env} (h : SamePublic e f) (q : BitVec 64) :
    (!decide (stack e q) && !decide (image e q)) = (!decide (stack f q) && !decide (image f q)) := by
  obtain ⟨hb,ht,_,hk,_,hs,_⟩ := h
  simp only [stack, image, hb, ht, hk, hs]

private theorem publicActual {e f : Env} {m n : Lantern.Reference.Memory} {a : Args} {g k : State}
    {x y : List Event} (he : entry m a) (hf : entry n a) (hae : admitted e m a) (haf : admitted f n a)
    (hp : SamePublic e f) (hm : ∀ q, readable m a q → m q = n q)
    (hx : DWalk e.prog e.mkEvent 0 e.state g x) (hy : DWalk f.prog f.mkEvent 0 f.state k y) : x = y := by
  obtain ⟨_,ex,hx',_,_,_,heq⟩ := executionExists hae he
  obtain ⟨_,ey,hy',_,_,_,hneq⟩ := executionExists haf hf
  rw [(DWalk.unique hx hx').2, (DWalk.unique hy hy').2, heq, hneq, countsCongr he hm]
  obtain ⟨hb,_,_,_,_,hs,_⟩ := hp
  exact publicEvents a _ hb hs

theorem publicTrace : spec.PublicTrace machine := by
  intro e f m n a g k r s he hf hae haf hp hm hx hy
  change Env at e f
  change State at g k
  obtain ⟨x,hx',rfl⟩ := hx
  obtain ⟨y,hy',rfl⟩ := hy
  have heq := publicActual he hf hae haf hp (fun q h => hm q h not_false) hx' hy'
  have hc₀ : calls e x = [] := by
    obtain ⟨_,ex,h,_,_,_,heq⟩ := executionExists hae he
    rw [(DWalk.unique hx' h).2,heq]
    exact projectedCalls (allAllowed hae he _)
  have hc₁ : calls f y = [] := by
    obtain ⟨_,ey,h,_,_,_,heq⟩ := executionExists haf hf
    rw [(DWalk.unique hy' h).2,heq]
    exact projectedCalls (allAllowed haf hf _)
  refine ⟨?_,?_,hc₀.trans hc₁.symm,rfl,congrArg List.length heq⟩
  · change dataBytes e false x = dataBytes f false y
    rw [heq]
    simp only [dataBytes, keepEq hp]
  · change dataBytes e true x = dataBytes f true y
    rw [heq]
    simp only [dataBytes, keepEq hp]

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Event, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

def ControlTrace : Prop :=
  ∀ (e f : Env) (m n : Lantern.Reference.Memory) (a : Args) (g k : State) (x y : List Lantern.Reference.Address),
    spec.entry m a → spec.entry n a → machine.admissible e m a → machine.admissible f n a →
    machine.samePublic e f → (∀ q, spec.readable m a q → ¬spec.secret m a q → m q = n q) →
    controlExecution e g x → controlExecution f k y → x = y

theorem controlTrace : ControlTrace := by
  intro e f m n a g k x y he hf hae haf hp hm hx hy
  obtain ⟨es₀,hx,rfl⟩ := hx
  obtain ⟨es₁,hy,rfl⟩ := hy
  exact congrArg (List.map Event.pc) (publicActual he hf hae haf hp (fun q h => hm q h not_false) hx hy)

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

namespace Lantern.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Lantern.Reference.GenesisSize

abbrev machine := Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.stepBound

theorem equal : spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.nonVacuity

theorem bothPresets (p : Lantern.Models.Preset) :
    ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.bothPresets p

theorem controlTrace : Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.controlTrace

end Lantern.ARM64.lantern_initialize_beacon_state_from_eth1_size
