import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Composed
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Witness
import LanternProofs.GenesisSize.Public

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize

set_option maxHeartbeats 4000000

def Permitted (e : Env) (m : Memory) (a : Args) (d : DataAccess) : Prop :=
  ∀ q ∈ d.addresses, stack e q ∨ if d.write then writable m a q else readable m a q

def Allowed (e : Env) (m : Memory) (a : Args) (es : List Event) : Prop :=
  ∀ ev ∈ es, ev.target = none ∧ ((e.cpu.reg 2)-ev.sp).toNat ≤ 112 ∧
    ∀ d ∈ ev.accesses, Permitted e m a d

theorem Allowed.append {e : Env} {m : Memory} {a : Args} {x y : List Event}
    (hx : Allowed e m a x) (hy : Allowed e m a y) : Allowed e m a (x++y) :=
  fun r hr => (List.mem_append.mp hr).elim (hx r) (hy r)

theorem lowDepth (e : Env) : ((e.cpu.reg 2)-frameBase e).toNat = 112 := by
  unfold frameBase
  rw [show (e.cpu.reg 2)-((e.cpu.reg 2)-112) = (112 : BitVec 64) by bv_omega]
  rfl

theorem eventAllowed {e : Env} {m : Memory} {a : Args}
    (i : Nat) {sp : BitVec 64} {ac : List DataAccess}
    (hs : sp = (e.cpu.reg 2) ∨ sp = frameBase e) (hd : ∀ d ∈ ac, Permitted e m a d) :
    Allowed e m a [instructionEvent e i sp ac] := by
  intro ev he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨rfl, ?_, hd⟩
  rcases hs with rfl | rfl
  · change ((e.cpu.reg 2)-(e.cpu.reg 2)).toNat ≤ 112
    rw [BitVec.sub_self]
    decide
  · exact Nat.le_of_eq (lowDepth e)

theorem pureAllowed {e : Env} {m : Memory} {a : Args} (i : Nat) :
    Allowed e m a [instructionEvent e i (frameBase e) []] :=
  eventAllowed i (.inr rfl) (fun _ hd => (List.not_mem_nil hd).elim)

theorem spanPermitted {e : Env} {m : Memory} {a : Args} {w : Bool} {b : BitVec 64}
    (h : ∀ j < 8, stack e (b+addr j) ∨ if w then writable m a (b+addr j) else readable m a (b+addr j)) :
    Permitted e m a ⟨w,b,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact h j (List.mem_range.mp hj)

theorem slotPermitted {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (w : Bool)
    {off : Nat} (ho : off ≤ 104) : ∀ d ∈ [⟨w,frameSlot e off,8⟩], Permitted e m a d := by
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  have hsp : 112 ≤ (e.cpu.reg 2).toNat := by have := ha.2.stackRAM.1; omega
  apply spanPermitted
  intro j hj
  left
  unfold stack
  rw [ha.2.stackBound,slotNat e hsp ho hj]
  omega

theorem saveAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Allowed e m a (prologueEvents e 11) := by
  unfold prologueEvents
  apply Allowed.append (eventAllowed 0 (.inl rfl) (fun _ h => (List.not_mem_nil h).elim))
  intro ev he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hb : j < 11 := List.mem_range.mp hj
  exact eventAllowed _ (.inr rfl) (slotPermitted ha true (by omega)) _ (List.mem_singleton_self _)

theorem restoreAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Allowed e m a (epilogueEvents e a.preset) := by
  unfold epilogueEvents
  apply Allowed.append _ (eventAllowed _ (.inl rfl) (fun _ hd => (List.not_mem_nil hd).elim))
  apply Allowed.append _ (pureAllowed _)
  intro ev he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hb : j < 11 := List.mem_range.mp hj
  exact eventAllowed _ (.inr rfl) (slotPermitted ha false (by omega)) _ (List.mem_singleton_self _)

theorem setupAllowed {e : Env} {m : Memory} {a : Args} :
    Allowed e m a (setupEvents e a.preset) :=
  (((pureAllowed 24).append (pureAllowed 26)).append (pureAllowed 28)).append
    (pureAllowed (28+constantWidth a.preset))

theorem fieldAllowed {e : Env} {m : Memory} {a : Args} {q : Nat}
    (k : Nat) (h : ∀ j < 8, readable m a (addr q+addr j)) : Allowed e m a [fieldEvent e k q] := by
  apply eventAllowed k (.inr rfl)
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact spanPermitted (fun j hj => .inr (h j hj))

theorem countAllowed {e : Env} {m : Memory} {a : Args} (he : entry m a) :
    Allowed e m a (countEvents e a) := by
  unfold countEvents
  apply Allowed.append _ (pureAllowed _)
  apply Allowed.append _ (pureAllowed _)
  apply Allowed.append (fieldAllowed _ (fun _ hj => depositByte he hj))
  exact fieldAllowed _ (fun j hj => by simpa only [Nat.add_zero] using fieldByte he (off := 0) (by decide) hj)

theorem termAllowed {e : Env} {m : Memory} {a : Args} (t : Term) (n : Nat) :
    Allowed e m a (termEvents e a.preset t n) := by
  intro ev hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact pureAllowed _ _ (List.mem_singleton_self _)

theorem laterAllowed {e : Env} {m : Memory} {a : Args} (he : entry m a) (l : LaterTerm)
    (x : Counts) : Allowed e m a (laterEvents e a l x) := by
  apply Allowed.append _ (termAllowed _ _)
  exact fieldAllowed _ (fun j hj => fieldByte he (off := l.offset) (by cases l <;> decide) hj)

theorem successAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    Allowed e m a (successEvents e a) := by
  unfold successEvents
  apply Allowed.append _ (restoreAllowed ha)
  have hw : Allowed e m a [instructionEvent e (successOffset a.preset) (frameBase e) [⟨true,addr a.size,8⟩]] := by
    apply eventAllowed _ (.inr rfl)
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    apply spanPermitted
    intro j hj
    right
    change Within a.size 8 (addr a.size+addr j)
    have hf := he.2.2.2.2.2.1
    unfold Fits at hf
    unfold Within
    rw [← BitVec.ofNat_add, addrExact (by omega)]
    omega
  exact (hw.append (pureAllowed _)).append (pureAllowed _)

theorem allAllowed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (x : Counts) : Allowed e m a (expectedEvents e a x) := by
  have hfail : Allowed e m a (failureEvents e a.preset) := (pureAllowed _).append (restoreAllowed ha)
  unfold expectedEvents
  apply Allowed.append (((saveAllowed ha).append setupAllowed).append (countAllowed he))
  unfold afterCountEvents
  split
  · exact hfail
  · unfold validatorEvents validatorTermEvents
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

theorem projectedBytes {e : Env} {m : Memory} {a : Args} {es : List Event}
    (h : Allowed e m a es) (w : Bool) {q : BitVec 64} (hq : q ∈ dataBytes e w es) :
    if w then writable m a q else readable m a q := by
  simp only [dataBytes, List.mem_filter, List.mem_flatMap, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hq
  obtain ⟨⟨d,⟨⟨ev,hev,hd⟩,rfl⟩,hb⟩,⟨hs,_⟩⟩ := hq
  rcases (h ev hev).2.2 d hd q hb with he | he
  · exact (hs he).elim
  · exact he

theorem projectedCalls {e : Env} {m : Memory} {a : Args} {es : List Event}
    (h : Allowed e m a es) : calls e es = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro ev hev
  change Option.map e.calleeName ev.target = none
  rw [(h ev hev).1]
  rfl

theorem projectedStack {e : Env} {m : Memory} {a : Args} {es : List Event}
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

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f,es,hw,hret,hr,hl,hfix,rfl⟩ := executionExists ha he
  let ev := expectedEvents e a (Counts.fromMemory m a)
  have hw' : e.execRun e.sail e.cpu f.sail f.cpu ev := ha.1.execRun.symm ▸ hw
  refine ⟨⟨f,project e f.cpu ev,⟨ev,hw',rfl⟩⟩,?_⟩
  intro g run hex
  change Final at g
  obtain ⟨tr,ht,rfl⟩ := hex
  rw [ha.1.execRun] at ht
  cases f
  cases g
  obtain ⟨rfl,rfl,rfl⟩ := GenericSailWalk.unique ht hw
  have hs : Allowed e m a ev := allAllowed ha he _
  refine ⟨⟨hr, fun _ hp => Or.inl (projectedBytes hs true hp), fun _ hp => Or.inl (projectedBytes hs false hp),
    fun _ hp _ hn => hfix _ hn hp, fun _ _ h => h.elim, fun _ => rfl,
    ?_, projectedStack hs, Nat.le_trans hl (by change 67 ≤ 68; decide), rfl⟩,hret⟩
  intro name h
  change name ∈ calls e ev at h
  rw [projectedCalls hs] at h
  exact (List.not_mem_nil h).elim

attribute [local semireducible] expectedEvents

theorem publicEvents {e f : Env} (a : Args) (x : Counts) (hb : e.base = f.base)
    (hs : (e.cpu.reg 2) = (f.cpu.reg 2)) : expectedEvents e a x = expectedEvents f a x := by
  simp only [expectedEvents, prologueEvents, setupEvents, fixedEvents, countEvents, fieldEvent,
    afterCountEvents, validatorEvents, validatorTermEvents, voteEvents, rootEvents, attestationEvents, laterEvents,
    termEvents, failureEvents, successEvents, epilogueEvents, restoreEvents, instructionEvent, frameSlot, frameBase,
    hb, hs]

attribute [local irreducible] expectedEvents

private theorem keepEq {e f : Env} (h : SamePublic e f) (q : BitVec 64) :
    (!decide (stack e q) && !decide (image e q)) = (!decide (stack f q) && !decide (image f q)) := by
  obtain ⟨hb,ht,_,hk,_,_,hs,_⟩ := h
  simp only [stack, image, hb, ht, hk, hs]

private theorem publicActual {e f : Env} {m n : Memory} {a : Args} {g k : Final}
    {x y : List Event} (he : entry m a) (hf : entry n a) (hae : admitted e m a) (haf : admitted f n a)
    (hp : SamePublic e f) (hm : ∀ q, readable m a q → m q = n q)
    (hx : SailWalk e.canRead e.sail e.cpu g.sail g.cpu x)
    (hy : SailWalk f.canRead f.sail f.cpu k.sail k.cpu y) : x = y := by
  obtain ⟨_,ex,hx',_,_,_,_,heq⟩ := executionExists hae he
  obtain ⟨_,ey,hy',_,_,_,_,hneq⟩ := executionExists haf hf
  rw [(GenericSailWalk.unique hx hx').2.2, (GenericSailWalk.unique hy hy').2.2, heq, hneq, countsCongr he hm]
  obtain ⟨hb,_,_,_,_,_,hs,_⟩ := hp
  exact publicEvents a _ hb hs

theorem publicTrace : spec.PublicTrace machine := by
  intro e f m n a g k r s he hf hae haf hp hm hx hy
  change Env at e f
  change Final at g k
  obtain ⟨x,hx',rfl⟩ := hx
  obtain ⟨y,hy',rfl⟩ := hy
  rw [hae.1.execRun] at hx'
  rw [haf.1.execRun] at hy'
  have heq := publicActual he hf hae haf hp (fun q h => hm q h not_false) hx' hy'
  have hc₀ : calls e x = [] := by
    obtain ⟨_,ex,h,_,_,_,_,heq⟩ := executionExists hae he
    rw [(GenericSailWalk.unique hx' h).2.2,heq]
    exact projectedCalls (allAllowed hae he _)
  have hc₁ : calls f y = [] := by
    obtain ⟨_,ey,h,_,_,_,_,heq⟩ := executionExists haf hf
    rw [(GenericSailWalk.unique hy' h).2.2,heq]
    exact projectedCalls (allAllowed haf hf _)
  refine ⟨?_,?_,hc₀.trans hc₁.symm,rfl,congrArg List.length heq⟩
  · change dataBytes e false x = dataBytes f false y
    rw [heq]
    simp only [dataBytes, keepEq hp]
  · change dataBytes e true x = dataBytes f true y
    rw [heq]
    simp only [dataBytes, keepEq hp]

private def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Event, e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

def ControlTrace : Prop :=
  ∀ (e f : Env) (m n : Lantern.Reference.Memory) (a : Args) (g k : Final) (x y : List Lantern.Reference.Address),
    spec.entry m a → spec.entry n a → machine.admissible e m a → machine.admissible f n a →
    machine.samePublic e f → (∀ q, spec.readable m a q → ¬spec.secret m a q → m q = n q) →
    controlExecution e g x → controlExecution f k y → x = y

theorem controlTrace : ControlTrace := by
  intro e f m n a g k x y he hf hae haf hp hm hx hy
  obtain ⟨es₀,hx,rfl⟩ := hx
  obtain ⟨es₁,hy,rfl⟩ := hy
  rw [hae.1.execRun] at hx
  rw [haf.1.execRun] at hy
  exact congrArg (List.map Event.pc) (publicActual he hf hae haf hp (fun q h => hm q h not_false) hx hy)

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

namespace Lantern.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open Lantern.Reference.GenesisSize

abbrev machine := Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.stepBound

theorem equal : spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.nonVacuity

theorem bothPresets (p : Lantern.Models.Preset) :
    ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.bothPresets p

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.controlTrace

end Lantern.RISCV64.lantern_initialize_beacon_state_from_eth1_size
