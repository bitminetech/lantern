import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Execution

/-! Account for every ordered architectural data access and the full caller frame. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def AccessOk (m : Memory) (a : Args) (frame : Nat) (ac : DataAccess) : Prop :=
  ∀ q ∈ ac.addresses, Within frame 128 q ∨ if ac.write then writable m a q else readable m a q ∧ isPublic m a q

def TraceOk (base : Addr) (m : Memory) (a : Args) (frame : Nat) (es : List Event) : Prop :=
  (∀ ev ∈ es, (ev.sp = addr (frame+128) ∨ ev.sp = addr frame) ∧
    (ev.target = none ∨ ev.target = some (leafBase base))) ∧
  ∀ ac ∈ es.flatMap Event.accesses, AccessOk m a frame ac

theorem TraceOk.append {base m a frame xs ys} (hx : TraceOk base m a frame xs) (hy : TraceOk base m a frame ys) :
    TraceOk base m a frame (xs++ys) := by
  constructor
  · intro ev h
    exact (List.mem_append.mp h).elim (hx.1 ev) (hy.1 ev)
  · intro ac h
    rw [List.flatMap_append] at h
    exact (List.mem_append.mp h).elim (hx.2 ac) (hy.2 ac)

theorem TraceOk.nil (base m a frame) : TraceOk base m a frame [] := by
  refine ⟨?_, ?_⟩ <;> intro _ h <;> cases h

theorem oneRow {base m a frame sp} (off : Nat) (ac : List DataAccess) (target : Option Addr)
    (hsp : sp = addr (frame+128) ∨ sp = addr frame)
    (ht : target = none ∨ target = some (leafBase base))
    (hac : ∀ x ∈ ac, AccessOk m a frame x) : TraceOk base m a frame [row base sp off ac target] := by
  refine ⟨?_, ?_⟩
  · intro ev h
    have hh := List.mem_singleton.mp h
    subst ev
    exact ⟨hsp, ht⟩
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, row] using hac

theorem flatRow (base m a frame off) : TraceOk base m a frame [row base (addr frame) off] :=
  oneRow _ _ _ (.inr rfl) (.inl rfl) (fun _ h => nomatch h)

theorem upperRow (base m a frame off) : TraceOk base m a frame [row base (addr (frame+128)) off] :=
  oneRow _ _ _ (.inl rfl) (.inl rfl) (fun _ h => nomatch h)

theorem singleAccess {base m a frame off ac} (h : AccessOk m a frame ac) :
    TraceOk base m a frame [row base (addr frame) off [ac]] :=
  oneRow _ _ _ (.inr rfl) (.inl rfl) (by
    intro x hx
    have hh := List.mem_singleton.mp hx
    subst x
    exact h)

theorem accessWithin {b n : Nat} {w : Bool} (hf : Fits b n) {q : Address}
    (h : q ∈ (⟨w, addr b, n⟩ : DataAccess).addresses) : Within b n q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  rw [← BitVec.ofNat_add]
  exact within_addr hf (List.mem_range.mp hj)

theorem frameAccess {m a frame k} (hf : Fits frame 128) (hk : k+8 ≤ 128) (w : Bool) :
    AccessOk m a frame ⟨w, addr (frame+k), 8⟩ :=
  fun _ h => .inl (stepSlotInside hk (accessWithin (stepSlotFits hf hk) h))

theorem slotRowOk {base m a frame k off} (hf : Fits frame 128) (hk : k+8 ≤ 128) (w : Bool) :
    TraceOk base m a frame [stackRow base frame off k w] :=
  singleAccess (frameAccess hf hk w)

theorem scanOk {base m a frame} (he : Entry m a) (hf : Fits frame 128) (sc : Scan) :
    TraceOk base m a frame (scanEvents base m a frame sc) := by
  have hstage : TraceOk base m a frame (stagingEvents base (addr frame) a.preset sc) := by
    unfold stagingEvents
    rw [show addr frame+8#64 = addr (frame+8) from frameAddr _ _]
    exact (flatRow base m a frame _).append ((flatRow base m a frame _).append
      ((slotRowOk hf (k := 8) (by decide) true).append
      ((flatRow base m a frame _).append (flatRow base m a frame _))))
  have hcall : TraceOk base m a frame (callEvents base (addr frame) (linkAt a.preset sc)) :=
    (flatRow base m a frame _).append
      (oneRow _ _ _ (.inr rfl) (.inr rfl) (fun _ h => nomatch h))
  let e := eventEnv base frame
  let c := callArgs m a sc frame
  have hleaf : TraceOk base m a frame (lantern_all_zero.events e c sc.length) := by
    constructor
    · intro ev h
      have hh := lantern_all_zero.eventInvariants e c sc.length ev h
      exact ⟨.inr hh.1, .inl hh.2⟩
    · intro ac h
      rw [lantern_all_zero.eventsAccess] at h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (rfl | h) | rfl
      · exact frameAccess hf (k := 8) (by decide) false
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        have hbase := within_addr (he.subHeaderFits sc.fits) (List.mem_range.mp hj)
        intro q hq
        have hh : q = addr (c.bytes+j) := by
          simpa [DataAccess.addresses, show List.range 1 = [0] from rfl, addr] using hq
        subst q
        exact .inr ⟨he.headerReadable sc.fits _ hbase, sc.public m a _ hbase⟩
      · exact frameAccess hf (k := 16) (by decide) true
  exact ((hstage.append hcall).append hleaf).append (slotRowOk hf (k := 16) (by decide) false)

theorem extraOk {base m a frame} (he : Entry m a) : TraceOk base m a frame (extraEvents base m a frame) := by
  have h : AccessOk m a frame ⟨false, addr (headerBase m a+0x1c8), 8⟩ := by
    intro q h
    have hf := accessWithin (he.subHeaderFits (by decide : 0x1c8+8 ≤ headerFixed)) h
    exact .inr ⟨he.headerReadable (by decide : 0x1c8+8 ≤ headerFixed) _ hf, .inr (.inr (.inr (.inl hf)))⟩
  exact (singleAccess h).append ((flatRow base m a frame _).append (flatRow base m a frame _))

open Classical in
theorem coreOk {base m a frame} (he : Entry m a) (hf : Fits frame 128) :
    TraceOk base m a frame (coreEvents base m a frame) := by
  have hlast : TraceOk base m a frame (lastScanEvents base m a frame) := by
    unfold lastScanEvents
    apply (scanOk he hf .feeAndHash |>.append (flatRow base m a frame _)).append
    split
    · exact scanOk he hf .transactions
    · exact TraceOk.nil _ _ _ _
  unfold coreEvents
  apply (scanOk he hf .packed |>.append (flatRow base m a frame _)).append
  split
  · apply (scanOk he hf .words |>.append (flatRow base m a frame _)).append
    split
    · apply (extraOk he).append
      split
      · exact hlast
      · exact flatRow base m a frame _
    · exact flatRow base m a frame _
  · exact flatRow base m a frame _

theorem saveOk {base m a frame} (hf : Fits frame 128) (n : Nat) (hn : n ≤ 12) :
    TraceOk base m a frame (saveEvents base frame n hn) := by
  induction n with
  | zero => exact TraceOk.nil _ _ _ _
  | succ n ih =>
    let j : Fin 12 := ⟨n, by omega⟩
    exact (ih (by omega)).append (slotRowOk hf (saveWordAt a.preset j).2.2.2.2.1 true)

theorem entryOk {base m a frame} (he : Entry m a) (hf : Fits frame 128) :
    TraceOk base m a frame (entryEvents base a frame) := by
  have hhead : AccessOk m a frame ⟨false, addr (a.state+headerPart a.preset), 8⟩ := by
    intro q h
    have hx := accessWithin he.offsetFits h
    exact .inr ⟨he.offsetReadable _ hx, .inl hx⟩
  have hheader : TraceOk base m a frame (headerEvents base a frame) :=
    (flatRow base m a frame _).append ((flatRow base m a frame _).append
      ((singleAccess hhead).append ((flatRow base m a frame _).append (flatRow base m a frame _))))
  exact (((upperRow base m a frame _).append (saveOk hf 12 (by decide))).append
    (flatRow base m a frame _)).append hheader

theorem finishOk {base m a frame} (he : Entry m a) (hf : Fits frame 128) :
    TraceOk base m a frame (finishEvents base a frame) := by
  have h : AccessOk m a frame ⟨true, addr a.out, 8⟩ := fun q h => .inr (accessWithin he.outFits h)
  exact (flatRow base m a frame _).append ((slotRowOk hf (k := 0) (by decide) false).append
    ((singleAccess h).append (flatRow base m a frame _)))

theorem restoreOk {base m a frame} (hf : Fits frame 128) (n : Nat) (hn : n ≤ 11) :
    TraceOk base m a frame (restoreEvents base frame a.preset n) := by
  induction n with
  | zero => exact TraceOk.nil _ _ _ _
  | succ n ih => exact (ih (by omega)).append (slotRowOk hf (k := 8*(4+n)) (by omega) false)

theorem traceOk {base m a frame} (he : Entry m a) (hf : Fits frame 128) :
    TraceOk base m a frame (executionEvents base m a frame) :=
  ((((entryOk he hf).append (coreOk he hf)).append (finishOk he hf)).append
    (restoreOk hf 11 (by decide))).append ((flatRow base m a frame _).append (upperRow base m a frame _))

theorem rawAccess {base m a frame sm s u f} (he : Entry m a) (ha : FrameEntry base m a frame s)
    (_ : Completed base m a frame sm s u f) :
    ∀ ac ∈ (executionEvents base m a frame).flatMap Event.accesses, AccessOk m a frame ac :=
  (traceOk he ha.fits).2

open Classical in
theorem traceCongr {base m₁ m₂ a frame} (he : Entry m₁ a) (hm : SamePublicBytes m₁ m₂ a) :
    executionEvents base m₁ a frame = executionEvents base m₂ a frame := by
  have hb := headerBase_public he hm
  have h₀ (sc : Scan) : scanEvents base m₁ a frame sc = scanEvents base m₂ a frame sc := by
    simp only [scanEvents, callArgs, Scan.base, hb]
  have hx (sc : Scan) : sc.zero m₁ a = sc.zero m₂ a :=
    propext (sc.zeroPublic he hm)
  have hy := extraCount_public he hm
  simp only [executionEvents, coreEvents, lastScanEvents, extraEvents, h₀, hx, hy, hb]

theorem orderedEvents {base m₁ m₂ a frame sm₁ sm₂ s₁ s₂ u₁ u₂ f₁ f₂}
    (he : Entry m₁ a) (hm : SamePublicBytes m₁ m₂ a)
    (h₁ : Completed base m₁ a frame sm₁ s₁ u₁ f₁)
    (h₂ : Completed base m₂ a frame sm₂ s₂ u₂ f₂) :
    ∃ xs ys, RunEvents base sm₁ u₁ xs ∧ RunEvents base sm₂ u₂ ys ∧ xs = ys :=
  ⟨_, _, h₁.observed, h₂.observed, traceCongr he hm⟩

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
