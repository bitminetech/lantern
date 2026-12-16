import LanternProofs.ARM64.SidecarFulu.Execution

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)

def AccessOk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ac : DataAccess) : Prop :=
  ∀ q ∈ ac.addresses, stack e q ∨ if ac.write then Within a.out 8 q else readable m a q

def TraceOk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (es : List Event) : Prop :=
  (∀ ev ∈ es, (ev.low = e.state.sp ∨ ev.low = addr (frameBase e)) ∧ (ev.target = none ∨ ev.target.map e.calleeName = some "lantern_get_blob_parameters")) ∧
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

theorem oneRow (e m a off ac target) (ht : target = none ∨ target.map e.calleeName = some "lantern_get_blob_parameters")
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


theorem cfgOk (he : Entry m a) (hf : a.era = .fulu) (o : Nat)
    (h : o+8 ≤ GetBlobParameters.configSize) : AccessOk e m a ⟨false,addr (a.source+o),8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have lt : j < 8 := List.mem_range.mp hj
  have fit := he.sourceFit
  rw [sourceSize hf] at fit
  exact .inr (configRead (m := m) hf (addr_within_sub fit h lt))

theorem calleeOk (ha : Admit e m a) (he : Entry m a) (hf : a.era = .fulu)
    {c xs} (obs : Observed e m a c xs) : TraceOk e m a xs := by
  refine ⟨fun ev hv => ⟨.inr (obs.low ev hv),.inl (obs.silent ev hv)⟩,?_⟩
  obtain ⟨n,sch,_,_,access⟩ := obs.log
  rw [access]
  have cfg := cfgOk (e := e) he hf
  have loop (k) (le : k ≤ 32) : ∀ x ∈ lantern_get_blob_parameters.loopAccesses n (inputs e a) k,
      AccessOk e m a x := by
    induction k with
    | zero =>
      intro x hx
      simp only [lantern_get_blob_parameters.loopAccesses,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact cfg 80 (by decide)
      · exact cfg 208 (by decide)
      · exact frameAccess ha (k:=104) (by decide) _
      · exact frameAccess ha (k:=112) (by decide) _
    | succ k ih =>
      intro x hx
      have first : AccessOk e m a ⟨false,addr (a.source+408+16*k),8⟩ := by
        rw [Nat.add_assoc]
        exact cfg _ (by unfold GetBlobParameters.configSize;omega)
      unfold lantern_get_blob_parameters.loopAccesses at hx
      split at hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact first
        · change AccessOk e m a ⟨false,addr (a.source+408+16*k+8),8⟩
          simp only [Nat.add_assoc]
          exact cfg _ (by unfold GetBlobParameters.configSize;omega)
        · exact frameAccess ha (k:=104) (by decide) _
        · exact frameAccess ha (k:=112) (by decide) _
      · rw [List.singleton_append,List.mem_cons] at hx
        exact hx.elim (fun h => h.symm ▸ first) (ih (by omega) x)
  intro x hx
  simp only [List.cons_append,List.nil_append,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact frameAccess ha (k:=96) (by decide) _
  · exact cfg 400 (by decide)
  · exact loop _ (sch.count ▸ he.count hf) _ hx

theorem sideOk (he : Entry m a) (hf : a.era = .fulu) {off : Nat} (o : Nat)
    (ok : o+8 ≤ 72) : TraceOk e m a [row e off [⟨false,addr (a.sidecar+o),8⟩]] := by
  apply insertRow
  intro x hx
  have := List.mem_singleton.mp hx
  subst x
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inr (.inl (addr_within_sub he.sideFit (by rw [sideSize hf];exact ok : o+8 ≤ sideBytes a)
    (List.mem_range.mp hj)))

theorem outOk (he : Entry m a) {off : Nat} : TraceOk e m a [row e off [⟨true,addr a.out,8⟩]] := by
  apply insertRow
  intro x hx
  have := List.mem_singleton.mp hx
  subst x
  exact fun _ h => .inr (accessWithin he.outFit h)


theorem traceOk (ha : Admit e m a) (he : Entry m a) (hf : a.era = .fulu)
    {c xs} (l : Layout e a c) (o : Outcome)
    (obs : o ≠ .high → o ≠ .empty → Observed e m a c xs) :
    TraceOk e m a (trace e a c xs o) := by
  have start : TraceOk e m a (startTrace e a) :=
    (saveOk ha 5 (by decide)).append ((((flatRow e m a 28).append
    (flatRow e m a 32)).append
    (flatRow e m a 36)).append
    (outOk he (off := 40)))
  have last : TraceOk e m a (endTrace e a) :=
    (flatRow e m a 140).append ((restoreOk ha 5 (by decide)).append (returnOk ha))
  have x : TraceOk e m a (checks e a o) := by
    cases o
    · exact (((sideOk he hf 8 (by decide) (off := 44)).append
    (flatRow e m a 48)).append
    (flatRow e m a 52))
    all_goals exact (((((sideOk he hf 8 (by decide) (off := 44)).append
    (flatRow e m a 48)).append
    (flatRow e m a 52)).append
    (sideOk he hf 40 (by decide) (off := 56))).append
    (flatRow e m a 60))
  apply start.append
  apply x.append
  split
  · exact last
  · rename_i h
    have call : TraceOk e m a [row e 88 [] (some c)] :=
      oneRow _ _ _ _ _ _ (.inr (by simp [l.name])) (by simp)
    have callee := calleeOk ha he hf (obs (fun z => h (.inl z)) (fun z => h (.inr z)))
    have init : TraceOk e m a (setupTrace e a) := ((((((sideOk he hf 64 (by decide) (off := 64)).append
    (flatRow e m a 68)).append
    (frameRow ha (k := 96) (by decide) true (off := 72))).append
    (flatRow e m a 76)).append
    (flatRow e m a 80)).append
    (flatRow e m a 84))
    have rest : TraceOk e m a (postTrace e a o) := by
      cases o
      · exact last
      · exact last
      · exact ((((sideOk he hf 40 (by decide) (off := 92)).append
        (frameRow ha (k := 112) (by decide) false (off := 96))).append
        (flatRow e m a 100)).append
        (flatRow e m a 104)).append last
      · exact (((((((sideOk he hf 40 (by decide) (off := 92)).append
        (frameRow ha (k := 112) (by decide) false (off := 96))).append
        (flatRow e m a 100)).append
        (flatRow e m a 104)).append
        (sideOk he hf 24 (by decide) (off := 108))).append
        (flatRow e m a 112)).append
        (flatRow e m a 116)).append last
      · exact ((((((((((sideOk he hf 40 (by decide) (off := 92)).append
        (frameRow ha (k := 112) (by decide) false (off := 96))).append
        (flatRow e m a 100)).append
        (flatRow e m a 104)).append
        (sideOk he hf 24 (by decide) (off := 108))).append
        (flatRow e m a 112)).append
        (flatRow e m a 116)).append
        (sideOk he hf 56 (by decide) (off := 120))).append
        (flatRow e m a 124)).append
        (flatRow e m a 128)).append last
      · exact ((((((((((((sideOk he hf 40 (by decide) (off := 92)).append
        (frameRow ha (k := 112) (by decide) false (off := 96))).append
        (flatRow e m a 100)).append
        (flatRow e m a 104)).append
        (sideOk he hf 24 (by decide) (off := 108))).append
        (flatRow e m a 112)).append
        (flatRow e m a 116)).append
        (sideOk he hf 56 (by decide) (off := 120))).append
        (flatRow e m a 124)).append
        (flatRow e m a 128)).append
        (flatRow e m a 132)).append
        (outOk he (off := 136))).append last
    exact init.append ((call.append callee).append rest)

end Lantern.Proofs.ARM64.SidecarFulu
