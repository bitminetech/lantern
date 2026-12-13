import LanternProofs.ARM64.lantern_is_merge_transition_complete.Trace

/-! Relate each executed address, stack depth, and call to the declared ABI regions. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def AccessOk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ac : DataAccess) : Prop :=
  ∀ q ∈ ac.addresses, stack e q ∨ if ac.write then writable m a q else readable m a q ∧ isPublic m a q

def TraceOk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (es : List Event) : Prop :=
  (∀ ev ∈ es, (ev.low = e.state.sp ∨ ev.low = addr (frameBase e)) ∧ (ev.target = none ∨ ev.target = some e.base)) ∧
  ∀ ac ∈ es.flatMap Event.accesses, AccessOk e m a ac

theorem TraceOk.append {e m a xs ys} (hx : TraceOk e m a xs) (hy : TraceOk e m a ys) :
    TraceOk e m a (xs ++ ys) := by
  constructor
  · intro ev h
    exact (List.mem_append.mp h).elim (hx.1 ev) (hy.1 ev)
  · intro ac h
    rw [List.flatMap_append] at h
    exact (List.mem_append.mp h).elim (hx.2 ac) (hy.2 ac)

theorem TraceOk.nil (e m a) : TraceOk e m a [] := by
  refine ⟨?_, ?_⟩ <;> intro _ h <;> cases h

theorem oneRow (e m a off ac target) (ht : target = none ∨ target = some e.base)
    (hac : ∀ x ∈ ac, AccessOk e m a x) : TraceOk e m a [row e off ac target] := by
  refine ⟨?_, ?_⟩
  · intro ev h
    have h := List.mem_singleton.mp h
    subst ev
    exact ⟨.inr rfl, ht⟩
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, row] using hac

theorem flatRow (e m a off) : TraceOk e m a [row e off] := oneRow _ _ _ _ _ _ (.inl rfl) (fun _ h => nomatch h)

theorem insertRow {e m a off} {ac : List DataAccess} (h : ∀ x ∈ ac, AccessOk e m a x) :
    TraceOk e m a [row e off ac] := oneRow _ _ _ _ _ _ (.inl rfl) h

theorem accessWithin {b n : Nat} {w : Bool} (hf : Fits b n) {q : Lantern.Reference.Address}
    (h : q ∈ (⟨w, addr b, n⟩ : DataAccess).addresses) : Within b n q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  rw [← BitVec.ofNat_add]
  exact within_addr hf (List.mem_range.mp hj)

theorem frameAccess {e m a} (ha : Admit e m a) {k : Nat} (hk : k+8 ≤ 128) (w : Bool) :
    AccessOk e m a ⟨w, addr (frameBase e+k), 8⟩ :=
  fun q h => .inl (slotInside ha hk q (accessWithin (slotFits ha hk) h))

theorem framePair {e m a} (ha : Admit e m a) {off k : Nat} (hk : k+16 ≤ 128) (w : Bool) :
    TraceOk e m a [row e off [⟨w, addr (frameBase e+k), 8⟩, ⟨w, addr (frameBase e+(k+8)), 8⟩]] := by
  apply insertRow
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact frameAccess ha (by omega) _
  · exact frameAccess ha (by omega) _

theorem frameRow {e m a} (ha : Admit e m a) {k off : Nat} (hk : k+8 ≤ 128) (w : Bool) :
    TraceOk e m a [row e off [⟨w, addr (frameBase e+k), 8⟩]] := by
  apply insertRow
  intro x hx
  have hh := List.mem_singleton.mp hx
  subst x
  exact frameAccess ha hk w

theorem scanOk {e m a} (he : Entry m a) (ha : Admit e m a) (sc : Scan) :
    TraceOk e m a (scanTrace e m a sc) := by
  unfold scanTrace
  apply TraceOk.append
  · exact (flatRow e m a _).append ((flatRow e m a _).append ((frameRow ha (k := 104) (by decide) true).append
      ((flatRow e m a _).append (flatRow e m a _))))
  let le := leafEnv e (e.state.writeReg64 .sp (addr (frameBase e)))
  let c := callArgs e m a sc
  have hleaf : TraceOk e m a (lantern_all_zero.events le c sc.length) := by
    constructor
    · intro ev h
      have q := lantern_all_zero.eventInvariants le c sc.length ev h
      exact ⟨.inr q.1, .inl q.2⟩
    · intro ac h
      rw [lantern_all_zero.eventsAccess] at h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (rfl | h) | rfl
      · exact frameAccess ha (k := 104) (by decide) false
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        have hbase := within_addr (he.subHeaderFits sc.fits) (List.mem_range.mp hj)
        intro q hq
        have hh : q = addr (c.bytes+j) := by
          simpa [DataAccess.addresses, show List.range 1 = [0] from rfl, addr] using hq
        subst q
        exact .inr ⟨he.headerReadable sc.fits _ hbase, sc.public m a _ hbase⟩
      · exact frameAccess ha (k := 112) (by decide) true
  have hcall : TraceOk e m a [row e (scanOffset a.preset sc+20) [] (some e.base)] :=
    oneRow _ _ _ _ _ _ (.inr rfl) (fun _ h => nomatch h)
  exact hcall.append (hleaf.append (frameRow ha (k := 112) (by decide) false))

theorem extraOk {e m a} (he : Entry m a) : TraceOk e m a (extraTrace e m a) := by
  have h : AccessOk e m a ⟨false, addr (headerBase m a+0x1c8), 8⟩ := by
    intro q h
    have hf := accessWithin (he.subHeaderFits (by decide : 0x1c8+8 ≤ headerFixed)) h
    exact .inr ⟨he.headerReadable (by decide : 0x1c8+8 ≤ headerFixed) _ hf, .inr (.inr (.inr (.inl hf)))⟩
  exact (insertRow (fun x hx => by have hh := List.mem_singleton.mp hx; subst x; exact h)).append
    ((flatRow e m a _).append (flatRow e m a _))

theorem coreOk {e m a} (he : Entry m a) (ha : Admit e m a) : TraceOk e m a (coreTrace e m a) := by
  have hh : TraceOk e m a (lastScansTrace e m a) := by
    unfold lastScansTrace
    apply (scanOk he ha .feeAndHash |>.append (flatRow e m a _)).append
    split
    · exact scanOk he ha .transactions
    · exact TraceOk.nil e m a
  unfold coreTrace
  apply (scanOk he ha .packed |>.append (flatRow e m a _)).append
  split
  · apply (scanOk he ha .words |>.append (flatRow e m a _)).append
    split
    · apply (extraOk he).append
      split
      · exact hh
      · exact flatRow e m a _
    · exact flatRow e m a _
  · exact flatRow e m a _

theorem reserveOk {e m a} (ha : Admit e m a) : TraceOk e m a [reserveEvent e] := by
  refine ⟨?_, ?_⟩
  · intro ev h
    have h := List.mem_singleton.mp h
    subst ev
    exact ⟨.inl rfl, .inl rfl⟩
  · intro ac h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, reserveEvent, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact frameAccess ha (k := 0) (by decide) true
    · exact frameAccess ha (k := 8) (by decide) true

theorem saveOk {e m a} (ha : Admit e m a) (n : Nat) (hn : n ≤ 5) :
    TraceOk e m a (saveTrace e n) := by
  induction n with
  | zero => exact (reserveOk ha).append (flatRow e m a _)
  | succ n ih =>
    exact (ih (by omega)).append (framePair ha (k := 16*(n+1)) (by omega) true)

theorem entryOk {e m a} (he : Entry m a) (ha : Admit e m a) : TraceOk e m a (entryTrace e a) := by
  have hhead : AccessOk e m a ⟨false, addr (a.state+headerPart a.preset), 8⟩ := by
    intro q h
    have hf := accessWithin he.offsetFits h
    exact .inr ⟨he.offsetReadable _ hf, .inl hf⟩
  have hheader : TraceOk e m a (headerTrace e a) :=
    (insertRow (fun x hx => by have hh := List.mem_singleton.mp hx; subst x; exact hhead)).append
      ((flatRow e m a _).append (flatRow e m a _))
  have hoff : TraceOk e m a (offsetTrace e a.preset) := by
    cases a.preset
    · exact (flatRow e m a _).append (flatRow e m a _)
    · exact TraceOk.nil _ _ _
  exact (((saveOk ha 5 (by decide)).append (frameRow ha (k := 96) (by decide) true)).append hoff).append hheader

theorem finishOk {e m a} (he : Entry m a) (ha : Admit e m a) : TraceOk e m a (finishTrace e a) := by
  have h : AccessOk e m a ⟨true, addr a.out, 8⟩ :=
    fun q h => .inr (accessWithin he.outFits h)
  exact (flatRow e m a _).append ((frameRow ha (k := 96) (by decide) false).append
    ((insertRow (fun x hx => by have hh := List.mem_singleton.mp hx; subst x; exact h)).append (flatRow e m a _)))

theorem restoreOk {e m a} (ha : Admit e m a) (n : Nat) (hn : n ≤ 5) :
    TraceOk e m a (restoreTrace e a.preset n) := by
  induction n with
  | zero => exact TraceOk.nil _ _ _
  | succ n ih =>
    exact (ih (by omega)).append (framePair ha (k := 16*(5-n)) (by omega) false)

theorem returnOk {e m a} (ha : Admit e m a) : TraceOk e m a (returnTrace e a.preset) := by
  exact (framePair ha (k := 0) (by decide) false).append
    ⟨fun ev h => by have h := List.mem_singleton.mp h; subst ev; exact ⟨.inl rfl, .inl rfl⟩,
      fun _ h => nomatch h⟩

theorem traceOk {e m a} (he : Entry m a) (ha : Admit e m a) :
    TraceOk e m a (fullTrace e m a) :=
  ((((entryOk he ha).append (coreOk he ha)).append (finishOk he ha)).append
    (restoreOk ha 5 (by decide))).append (returnOk ha)

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
