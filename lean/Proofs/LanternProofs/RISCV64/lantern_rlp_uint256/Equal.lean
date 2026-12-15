import LanternProofs.RISCV64.lantern_rlp_uint256.Witness

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint256


open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 8192

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def boundedEvent (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event) : Prop :=
  ev.sp = get e.cpu 2 ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses, Entry m a → ∀ j, j < d.bytes →
    if d.write then writable m a (d.address + addr j) else readable m a (d.address + addr j)

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e m a ev := by
  have quiet (i : Nat) : boundedEvent e m a (quietEvent e i) :=
    ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  have read (i d : Nat) (hw : d < 32) : boundedEvent e m a (readEvent e i (a.view+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    change j < 1 at hj
    have zero : j = 0 := by omega
    subst j
    change readable m a (addr (a.view+d) + 0#64)
    rw [BitVec.add_zero];exact readByte he hw
  have write (i d : Nat) (hw : d+8 ≤ 48) : boundedEvent e m a (written e i (a.out+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact Lantern.Proofs.RlpUint256.inWord he hw hj
  have byte (i d : Nat) (hw : d ≤ 32) : boundedEvent e m a (byteEvent e i (port a d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    change j < 1 at hj
    have h0 : j = 0 := by omega
    subst j
    change writable m a (addr (port a d) + 0#64)
    rw [BitVec.add_zero];exact Lantern.Proofs.RlpUint256.inPort he hw
  have loop (k j : Nat) (room : k+j ≤ 32) (inside : ev ∈ loopEvents e a k j) :
      boundedEvent e m a ev := by
    clear h
    induction k generalizing j with
    | zero => exact (List.not_mem_nil inside).elim
    | succ k ih =>
      rw [loopEvents,List.mem_append] at inside
      rcases inside with step|rest
      · simp only [roundEvents,List.mem_cons,List.not_mem_nil,or_false] at step
        rcases step with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact read 16 j (by omega)
        · exact byte 17 j (by omega)
        all_goals exact quiet _
      · exact ih (j+1) (by omega) rest
  have lim := digitsLe m a
  simp only [events,prefixTrace,List.mem_append] at h
  rcases h with ((initial|middle)|last)|tail
  · have boundScan (j : Nat) (hj : j < 32) (hs : ev ∈ scanEvents e a (value m a) j) :
        boundedEvent e m a ev := by
      clear initial
      induction j with
      | zero =>
        simp only [scanEvents,List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl
        · exact read 5 0 (by decide)
        all_goals exact quiet _
      | succ j ih =>
        rw [scanEvents,List.mem_append] at hs
        rcases hs with first|rest
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
          rcases first with rfl|rfl|rfl
          · exact read 5 (j+1) hj
          all_goals exact quiet _
        · split at rest
          · rcases List.mem_append.mp rest with qs|more
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at qs
              rcases qs with rfl|rfl|rfl <;> exact quiet _
            · exact ih (by omega) more
          · exact (List.not_mem_nil rest).elim
    simp only [initialEvents,List.mem_append] at initial
    rcases initial with ((init|scanned)|route)|reset
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at init
      rcases init with rfl|rfl|rfl|rfl|rfl <;> exact quiet _
    · exact boundScan 31 (by decide) scanned
    · unfold routeEvents at route
      split at route
      · rcases List.mem_append.mp route with first|branch
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
          rcases first with rfl <;> exact quiet _
        · split at branch
          · split at branch
            · obtain rfl := List.mem_singleton.mp branch;exact quiet _
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at branch
              rcases branch with rfl|rfl|rfl <;> exact quiet _
          · exact (List.not_mem_nil branch).elim
      · exact (List.not_mem_nil route).elim
    · split at reset
      · exact (List.not_mem_nil reset).elim
      · obtain rfl := List.mem_singleton.mp reset;exact quiet _
  · exact loop (digits (value m a)) 0 (by rw [Nat.add_zero];exact lim) middle
  · obtain rfl := List.mem_singleton.mp last;exact byte 24 (digits (value m a)) lim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl|rfl|rfl
    · exact write 25 0 (by decide)
    all_goals exact quiet _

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
  have size (k j : Nat) : (loopEvents e a k j).length = 8*k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loopEvents,List.length_append,ih]
      change 8 + 8*k = _
      omega
  have bound := digitsLe m a
  have scanLen (v i : Nat) : (scanEvents e a v i).length ≤ 8*(i+1) := by
    induction i with
    | zero => change 2 ≤ 8*(0+1);decide
    | succ i ih =>
      rw [scanEvents,List.length_append]
      split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  have choices (v : Nat) : (routeEvents e v).length ≤ 6 := by
    unfold routeEvents
    split <;> (try split) <;> (try split)
    all_goals simp only [List.length_append,List.length_cons,List.length_nil];omega
  have s := scanLen (value m a) 31
  have c := choices (value m a)
  simp only [events,prefixTrace,initialEvents,List.length_append,size,stepBound]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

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
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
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
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e c.final.cpu (events e m a)) := by
  refine guaranteeFor e m a c.final.cpu (events e m a) c.outcome
    (fun p hp => allowed (e := e) he false p hp) (fun p hp => allowed (e := e) he true p hp)
    ?_ (noCalls e m a) (noStack e m a) (stepsBound e m a)
  exact c.frame

theorem equal : (spec).Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute he ha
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
  have eq := publicValue ent bytes
  have loop (k j : Nat) : loopEvents e₁ a k j = loopEvents e₂ a k j := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loopEvents,loopEvents,ih]
      simp only [roundEvents,quietEvent,byteEvent,readEvent,pcAt,get,hb,hs]
  have scanned (v j : Nat) : scanEvents e₁ a v j = scanEvents e₂ a v j := by
    induction j with
    | zero => simp only [scanEvents,readEvent,quietEvent,pcAt,get,hb,hs]
    | succ j ih =>
      rw [scanEvents,scanEvents,ih]
      simp only [readEvent,quietEvent,pcAt,get,hb,hs]
  simp only [events,prefixTrace,initialEvents,routeEvents,scanned,loop,eq,quietEvent,byteEvent,readEvent,written,pcAt,get,hb,hs]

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

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨c₁⟩ := execute he₁ ha₁
  obtain ⟨c₂⟩ := execute he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ (show Exec e₁ f₁ run₁ from hx₁)
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ (show Exec e₂ f₂ run₂ from hx₂)
  exact projectionTrace e₁ e₂ c₁.final.cpu c₂.final.cpu (events e₁ m₁ a) (events e₂ m₂ a) pub
    (eventsEq a he₁ pub fun p hp => bytes p hp (fun h => h)) (noCalls e₁ m₁ a) (noCalls e₂ m₂ a)

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : RlpUint256.ControlTrace (machine) controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute he₁ ha₁
  obtain ⟨c₂⟩ := execute he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [ha₁.1.execRun] at w₁
  rw [ha₂.1.execRun] at w₂
  rw [(GenericSailWalk.unique w₁ c₁.walked).2.2, (GenericSailWalk.unique w₂ c₂.walked).2.2,
    eventsEq a he₁ pub bytes]


end Lantern.Proofs.RISCV64.lantern_rlp_uint256

namespace Lantern.RISCV64.lantern_rlp_uint256

abbrev machine := Lantern.Proofs.RISCV64.lantern_rlp_uint256.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_rlp_uint256.stepBound

theorem equal : Lantern.Reference.RlpUint256.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_rlp_uint256.equal

theorem publicTrace : Lantern.Reference.RlpUint256.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_rlp_uint256.publicTrace

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.RlpUint256.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.RlpUint256.spec.entry m₁ a)
    (h₂ : Lantern.Reference.RlpUint256.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.RlpUint256.spec.readable m₁ a p →
      ¬Lantern.Reference.RlpUint256.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.RISCV64.lantern_rlp_uint256.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.RISCV64.lantern_rlp_uint256.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_rlp_uint256.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

theorem nonVacuity : ∃ e m a, Lantern.Reference.RlpUint256.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_rlp_uint256.nonVacuity

end Lantern.RISCV64.lantern_rlp_uint256
