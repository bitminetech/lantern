import LanternProofs.RISCV64.lantern_e1_abi_check.Witness

namespace Lantern.Proofs.RISCV64.lantern_e1_abi_check


open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 8192

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def boundedEvent (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event) : Prop :=
  ev.sp = get e.cpu 2 ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses, Entry m a → ∀ j, j < d.bytes →
    if d.write then writable m a (d.address + addr j) else readable m a (d.address + addr j)

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e m a ev := by
  have quiet (i : Nat) : boundedEvent e m a (quietEvent e i) :=
    ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  have read (i d : Nat) (hw : d+8 ≤ 576) : boundedEvent e m a (readEvent e i (a.view+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact readHeader he hw hj
  have write (i d : Nat) (hw : d+8 ≤ 8) : boundedEvent e m a (written e i (a.out+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact Lantern.Proofs.E1AbiCheck.inWord he hw hj
  have scan : ∀ z ∈ scanEvents e a, boundedEvent e m a z := by
    simp only [scanEvents,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,and_true,
      events0,events1,events2,events3,events4,events5,events6,events7]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨quiet 0,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨read 1 0 (by decide), quiet 2, read 3 8 (by decide), quiet 4, read 5 16 (by decide), quiet 6, read 7 24 (by decide), quiet 8, quiet 9, quiet 10, quiet 11, quiet 12, quiet 13, read 14 32 (by decide), quiet 15, read 16 40 (by decide), quiet 17, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 18 48 (by decide), quiet 19, read 20 56 (by decide), quiet 21, quiet 22, quiet 23, quiet 24, quiet 25, quiet 26, read 27 64 (by decide), quiet 28, read 29 72 (by decide), quiet 30, read 31 80 (by decide), quiet 32, read 33 88 (by decide), quiet 34, quiet 35, quiet 36, quiet 37, quiet 38, quiet 39, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 40 96 (by decide), quiet 41, read 42 104 (by decide), quiet 43, read 44 112 (by decide), quiet 45, read 46 120 (by decide), quiet 47, quiet 48, quiet 49, quiet 50, quiet 51, quiet 52, read 53 128 (by decide), quiet 54, read 55 136 (by decide), quiet 56, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 57 144 (by decide), quiet 58, read 59 152 (by decide), quiet 60, quiet 61, quiet 62, quiet 63, quiet 64, quiet 65, read 66 160 (by decide), quiet 67, read 68 168 (by decide), quiet 69, read 70 176 (by decide), quiet 71, read 72 184 (by decide), quiet 73, quiet 74, quiet 75, quiet 76, quiet 77, quiet 78, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 79 240 (by decide), quiet 80, read 81 248 (by decide), quiet 82, read 83 256 (by decide), quiet 84, read 85 264 (by decide), quiet 86, read 87 272 (by decide), quiet 88, read 89 280 (by decide), quiet 90, quiet 91, quiet 92, quiet 93, quiet 94, quiet 95, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 96 320 (by decide), quiet 97, read 98 328 (by decide), quiet 99, read 100 336 (by decide), quiet 101, read 102 344 (by decide), quiet 103, quiet 104, quiet 105, quiet 106, quiet 107, quiet 108, read 109 360 (by decide), quiet 110, read 111 368 (by decide), quiet 112, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 113 376 (by decide), quiet 114, read 115 384 (by decide), quiet 116, read 117 392 (by decide), quiet 118, read 119 400 (by decide), quiet 120, read 121 408 (by decide), quiet 122, quiet 123, quiet 124, quiet 125, quiet 126, quiet 127, read 128 512 (by decide), quiet 129, fun _ h => (List.not_mem_nil h).elim⟩⟩,
      ⟨read 130 520 (by decide), quiet 131, read 132 528 (by decide), quiet 133, read 134 536 (by decide), quiet 135, quiet 136, quiet 137, quiet 138, quiet 139, quiet 140, read 141 552 (by decide), quiet 142, read 143 560 (by decide), quiet 144, read 145 568 (by decide), quiet 146, fun _ h => (List.not_mem_nil h).elim⟩⟩
  rw [events,prefixTrace] at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · exact scan _ h
    · unfold tailEvents at h
      split at h <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      · rcases h with (rfl|rfl)|rfl <;> exact quiet _
      · rcases h with rfl|rfl <;> exact quiet _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact write 150 0 (by decide)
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
  have scanned : (scanEvents e a).length = 147 := rfl
  simp only [events,prefixTrace,tailEvents,List.length_append,scanned,List.length_cons,List.length_nil,stepBound]
  split <;> simp only [List.length_cons,List.length_nil,stepBound] <;> decide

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
  simp only [events,prefixTrace,scanEvents,tailEvents,events0,events1,events2,events3,events4,events5,events6,events7,
    eq,quietEvent,readEvent,written,pcAt,get,hb,hs]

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

theorem controlTrace : E1AbiCheck.ControlTrace (machine) controlExecution := by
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


end Lantern.Proofs.RISCV64.lantern_e1_abi_check

namespace Lantern.RISCV64.lantern_e1_abi_check

abbrev machine := Lantern.Proofs.RISCV64.lantern_e1_abi_check.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_e1_abi_check.stepBound

theorem equal : Lantern.Reference.E1AbiCheck.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_e1_abi_check.equal

theorem publicTrace : Lantern.Reference.E1AbiCheck.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_e1_abi_check.publicTrace

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.E1AbiCheck.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.E1AbiCheck.spec.entry m₁ a)
    (h₂ : Lantern.Reference.E1AbiCheck.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.E1AbiCheck.spec.readable m₁ a p →
      ¬Lantern.Reference.E1AbiCheck.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.RISCV64.lantern_e1_abi_check.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.RISCV64.lantern_e1_abi_check.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_e1_abi_check.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

theorem nonVacuity : ∃ e m a, Lantern.Reference.E1AbiCheck.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_e1_abi_check.nonVacuity

end Lantern.RISCV64.lantern_e1_abi_check
