import LanternProofs.RISCV64.lantern_sha256_at.Trace

/-! Whole-function reference equality, ABI preservation and exact public trace. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Sha256At
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

def machine : Machine Args :=
  { Contract.machine spec argsList fixEnv with
    returned := fun e f => Returned e f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail f.sail }

def stepBound (_ : Reference.Memory) (a : Args) : Nat := 21 + Crypto.RISCV64.callSteps a.length

private def Permitted (e : Env) (m : Reference.Memory) (a : Args) (ev : Event) : Prop :=
  (e.cpu.reg 2#5 - ev.sp).toNat ≤ 496 ∧
  (ev.target = none ∨ ev.target = some (shaAddress e)) ∧
  ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨
    (acc.write = false ∧ readable m a p) ∨ (acc.write = true ∧ writable m a p)

private theorem noData {e : Env} {m : Reference.Memory} {a : Args} {pc sp : Addr} {target : Option Addr}
    (bound : (e.cpu.reg 2#5 - sp).toNat ≤ 496)
    (call : target = none ∨ target = some (shaAddress e)) :
    Permitted e m a ⟨pc, sp, [], target⟩ := ⟨bound, call, fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem permittedAccess {e : Env} {m : Reference.Memory} {a : Args} {pc sp pos : Addr} {wr : Bool}
    (bound : (e.cpu.reg 2#5 - sp).toNat ≤ 496)
    (access : ∀ p ∈ (DataAccess.mk wr pos 8).addresses, stack e p ∨ image e p ∨
      (wr = false ∧ readable m a p) ∨ (wr = true ∧ writable m a p)) :
    Permitted e m a ⟨pc, sp, [⟨wr, pos, 8⟩], none⟩ := by
  refine ⟨bound, Or.inl rfl, ?_⟩
  intro acc ha p hp
  have eq := List.mem_singleton.mp ha
  subst acc
  exact access p hp

private theorem stackZero (e : Env) : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat ≤ 496 := by
  rw [BitVec.sub_self]
  decide

private theorem stackSixteen (e : Env) : (e.cpu.reg 2#5 - stackSlot e).toNat ≤ 496 := by
  unfold stackSlot
  have eq : e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 16#64) = 16#64 := by bv_omega
  rw [eq]
  decide

private theorem slots {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) {wr : Bool} {pc : Addr} :
    Permitted e m a ⟨pc, stackSlot e, [⟨wr, stackSlot e, 8⟩], none⟩ := by
  apply permittedAccess (stackSixteen e)
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [slotAddress h, addr_add_nat_eq]
  apply Or.inl (slotIsStack h (addrWithin _ 8 i ?_ hi))
  unfold Fits
  have := (e.cpu.reg 2#5).isLt
  omega

private theorem lengthAccess {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) {pc : Addr} :
    Permitted e m a ⟨pc, stackSlot e, [⟨false, addr a.lengthAddr, 8⟩], none⟩ := by
  apply permittedAccess (stackSixteen e)
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [addr_add_nat_eq]
  exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (addrWithin _ _ i h.entry.2.2.2.2.2.2.2.1 hi)⟩))

private theorem headerAccess {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) {pc : Addr} (k : Nat) (hk : k + 8 ≤ 24) :
    Permitted e m a ⟨pc, stackSlot e, [⟨true, addr (a.header + k), 8⟩], none⟩ := by
  apply permittedAccess (stackSixteen e)
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [addr_add_nat_eq, Nat.add_assoc]
  have fit : Fits a.header 24 := by
    have := h.entry.2.2.1
    have := h.entry.2.2.2.1
    unfold Fits; omega
  refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
  exact Or.inl (addrWithin a.header 24 (k + i) fit (by omega))

private theorem prepareAllowed {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ev : Event} (he : ev ∈ guardEvents e a) : Permitted e m a ev := by
  have base (ev : Event) (he : ev ∈ baseGuardEvents e a) : Permitted e m a ev := by
    simp only [baseGuardEvents, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact noData (e := e) (m := m) (a := a) (stackZero e) (Or.inl rfl)
    · exact slots h
    · exact noData (e := e) (m := m) (a := a) (stackSixteen e) (Or.inl rfl)
    · exact noData (e := e) (m := m) (a := a) (stackSixteen e) (Or.inl rfl)
    · exact lengthAccess h
    · exact noData (e := e) (m := m) (a := a) (stackSixteen e) (Or.inl rfl)
    · exact noData (e := e) (m := m) (a := a) (stackSixteen e) (Or.inl rfl)
    · exact noData (e := e) (m := m) (a := a) (stackSixteen e) (Or.inl rfl)
  unfold guardEvents at he
  rcases List.mem_append.mp he with he | he
  · exact base _ he
  · split at he
    · exact False.elim (List.not_mem_nil he)
    · simp only [extentGuardEvents, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl <;> exact noData (stackSixteen e) (Or.inl rfl)

private theorem returnAllowed {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ev : Event} (he : ev ∈ epilogueEvents e) : Permitted e m a ev := by
  simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl
  · exact slots h
  · exact noData (stackSixteen e) (Or.inl rfl)
  · exact noData (stackZero e) (Or.inl rfl)

private theorem enterAllowed {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ev : Event} (he : ev ∈ enterEvents e a) : Permitted e m a ev := by
  simp only [enterEvents, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact headerAccess h 0 (by decide)
  · exact headerAccess h 8 (by decide)
  · exact headerAccess h 16 (by decide)
  · exact noData (stackSixteen e) (Or.inl rfl)
  · exact noData (stackSixteen e) (Or.inl rfl)
  · exact noData (stackSixteen e) (Or.inr rfl)

private theorem traceMember {e : Env} {trace : List Event} {wr : Bool} {p : Reference.Address}
    (hp : p ∈ dataBytes e wr trace) :
    ¬stack e p ∧ ¬image e p ∧
      ∃ ev ∈ trace, ∃ acc ∈ ev.accesses, acc.write = wr ∧ p ∈ acc.addresses := by
  unfold dataBytes at hp
  obtain ⟨hp, filter⟩ := List.mem_filter.mp hp
  obtain ⟨acc, hAcc, hAddr⟩ := List.mem_flatMap.mp hp
  obtain ⟨hAcc, hWr⟩ := List.mem_filter.mp hAcc
  obtain ⟨ev, hEv, hAcc⟩ := List.mem_flatMap.mp hAcc
  simp only [Bool.and_eq_true] at filter
  refine ⟨?_, ?_, ev, hEv, acc, hAcc, beq_iff_eq.mp hWr, hAddr⟩
  · intro hs
    have bad := filter.1
    simp [hs] at bad
  · intro hi
    have bad := filter.2
    simp [hi] at bad

private theorem stackFold (e : Env) (trace : List Event) (n : Nat) (hn : n ≤ 496)
    (tr : ∀ ev ∈ trace, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 496) :
    (trace.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max n ≤ 496 := by
  induction trace generalizing n with
  | nil => exact hn
  | cons ev rest ih =>
    exact ih (max n (e.cpu.reg 2#5 - ev.sp).toNat)
      (max_le hn (tr ev (List.mem_cons_self))) (fun x hx => tr x (List.mem_cons_of_mem _ hx))

private theorem guarantees {e : Env} {m : Reference.Memory} {a : Args} {f : Final} {trace : List Event}
    (h : RunEnv e m a) (run : Execution e m a f trace) (len : trace.length ≤ stepBound m a)
    (tr : ∀ ev ∈ trace, Permitted e m a ev) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu trace) := by
  refine ⟨run.result, ?_, ?_, ?_, ?_, ?_, ?_, ?_, len, rfl⟩
  · intro p hp
    obtain ⟨ns, ni, ev, hEv, acc, hAcc, hw, hAddr⟩ := traceMember hp
    rcases (tr ev hEv).2.2 acc hAcc p hAddr with hs|hi|hr|out
    · exact False.elim (ns hs)
    · exact False.elim (ni hi)
    · rw [hw] at hr; exact False.elim (Bool.noConfusion hr.1)
    · exact Or.inl out.2
  · intro p hp
    obtain ⟨ns, ni, ev, hEv, acc, hAcc, hw, hAddr⟩ := traceMember hp
    rcases (tr ev hEv).2.2 acc hAcc p hAddr with hs|hi|inp|hw'
    · exact False.elim (ns hs)
    · exact False.elim (ni hi)
    · exact Or.inl inp.2
    · rw [hw] at hw'; exact False.elim (Bool.noConfusion hw'.1)
  · exact fun p hw _ ht => run.frame p hw ht
  · exact fun _ _ hf => False.elim hf
  · exact fun _ => rfl
  · intro c hc
    change c ∈ calls e trace at hc
    unfold calls at hc
    obtain ⟨ev, he, val⟩ := List.mem_filterMap.mp hc
    rcases (tr ev he).2.1 with hNone | hCall
    · rw [hNone] at val; contradiction
    · rw [hCall] at val
      have eq : e.calleeName (shaAddress e) = c := Option.some.inj val
      rw [← eq, h.fixed.2.2.2.2.1]
      simp [spec]
  · exact stackFold e trace 0 (by decide) (fun ev hv => (tr ev hv).1)

private theorem guardCount (e : Env) (a : Args) : (guardEvents e a).length ≤ 11 := by
  unfold guardEvents
  split
  · change 8 ≤ 11; decide
  · change 11 ≤ 11; decide

private theorem event_run {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a) :
    ∃ f trace, Execution e m a f trace ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu trace) := by
  obtain ⟨ms, s, checked⟩ := runChecks h
  by_cases good : validSize a
  · obtain ⟨f, sha, entry, ce, run⟩ := runSuccess h checked good
    refine ⟨f, successEvents e a sha, run, guarantees h run ?_ ?_⟩
    · have hb := guardCount e a
      simp only [successEvents, List.length_append, List.length_cons, List.length_nil,
        shaEvents_count, shaCount_eq h entry, stepBound]
      have h1 : (enterEvents e a).length = 6 := rfl
      have h2 : (epilogueEvents e).length = 3 := rfl
      omega
    · intro ev he
      simp only [successEvents, List.mem_append, List.mem_singleton] at he
      rcases he with (((hg | hn) | hc) | rfl) | hx
      · exact prepareAllowed h hg
      · exact enterAllowed h hn
      · exact ⟨(shaEvents_meta h entry ev hc).1, Or.inl (shaEvents_meta h entry ev hc).2,
          fun _ hacc _ hpos => shaEvents_confined h entry ce hc hacc hpos⟩
      · exact noData (stackSixteen e) (Or.inl rfl)
      · exact returnAllowed h hx
  · obtain ⟨f, run⟩ := runFailure h checked good
    refine ⟨f, overflowEvents e a, run, guarantees h run ?_ ?_⟩
    · have hb := guardCount e a
      simp only [overflowEvents, List.length_append, List.length_cons, List.length_nil, stepBound]
      have hl : (epilogueEvents e).length = 3 := rfl
      omega
    · intro ev he
      simp only [overflowEvents, List.mem_append, List.mem_singleton] at he
      rcases he with (hg | rfl) | hx
      · exact prepareAllowed h hg
      · exact noData (stackSixteen e) (Or.inl rfl)
      · exact returnAllowed h hx

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a entry admissible
  obtain ⟨fixed, valid⟩ := admissible
  have env : RunEnv e m a := ⟨fixed, valid, entry⟩
  obtain ⟨f, trace, run, guarantees⟩ := event_run env
  have execEq := fixed.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨f, project e f.cpu trace, trace, execEq.symm ▸ run.sail, rfl⟩, ?_⟩
  intro g observation actual
  obtain ⟨trace', walk, rfl⟩ := actual
  have walk' : SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu g.sail g.cpu trace' :=
    execEq ▸ walk
  obtain ⟨hSail, hCPU, hTrace⟩ := SailWalk.unique walk' run.sail
  refine ⟨?_, ?_⟩
  · rw [hCPU, hTrace]; exact guarantees
  · exact ⟨by unfold Returned; rw [hCPU]; exact run.returned,
      by rw [hCPU]; exact run.ra, walk'.platform⟩

/-- Repeated calls can differ in unused caller-saved registers. -/
theorem eventsAtSameAddresses {e e' : Env} {m m' : Reference.Memory} {a : Args} {f f' : Final}
    {trace trace' : List Event} (h : RunEnv e m a) (h' : RunEnv e' m' a)
    (base : e.base = e'.base) (sz : e.textBytes = e'.textBytes)
    (sp : e.cpu.reg 2#5 = e'.cpu.reg 2#5)
    (w : SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu trace)
    (w' : SailWalk e'.base (shaAddress e') e'.textBytes e'.sail e'.cpu f'.sail f'.cpu trace') :
    trace = trace' := by
  have slot : stackSlot e = stackSlot e' := by unfold stackSlot; rw [sp]
  have sha : shaAddress e = shaAddress e' := by unfold shaAddress; rw [base, sz]
  have guards : guardEvents e a = guardEvents e' a := by
    unfold guardEvents baseGuardEvents extentGuardEvents
    rw [base, sp, slot]
  have ep : epilogueEvents e = epilogueEvents e' := by unfold epilogueEvents; rw [base, sp, slot]
  obtain ⟨ms, s, ck⟩ := runChecks h
  obtain ⟨ms', s', ck'⟩ := runChecks h'
  by_cases good : validSize a
  · obtain ⟨fu, cs, entry, ce, run⟩ := runSuccess h ck good
    obtain ⟨fu', cs', entry', ce', run'⟩ := runSuccess h' ck' good
    have call := shaEvents_public h h' entry entry' ce ce' base sz sp
    have enters : enterEvents e a = enterEvents e' a := by unfold enterEvents; rw [base, slot, sha]
    have traces : successEvents e a cs = successEvents e' a cs' := by
      unfold successEvents
      rw [guards, enters, ep, call, base, slot]
    exact (SailWalk.unique w run.sail).2.2.trans (traces.trans (SailWalk.unique w' run'.sail).2.2.symm)
  · obtain ⟨fu, run⟩ := runFailure h ck good
    obtain ⟨fu', run'⟩ := runFailure h' ck' good
    have traces : overflowEvents e a = overflowEvents e' a := by unfold overflowEvents; rw [guards, ep, base, slot]
    exact (SailWalk.unique w run.sail).2.2.trans (traces.trans (SailWalk.unique w' run'.sail).2.2.symm)

theorem pairedEvents {e e' : Env} {m m' : Reference.Memory} {a : Args} {f f' : Final}
    {trace trace' : List Event} (h : RunEnv e m a) (h' : RunEnv e' m' a)
    (pub : SamePublic e e')
    (w : SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu trace)
    (w' : SailWalk e'.base (shaAddress e') e'.textBytes e'.sail e'.cpu f'.sail f'.cpu trace') :
    trace = trace' := by
  exact eventsAtSameAddresses (f := f) (f' := f') h h' pub.1 pub.2.1 pub.2.2.2.2.2.2.1 w w'

theorem publicTrace : spec.PublicTrace machine := by
  intro e e' m m' a f f' r r' entry entry' adm adm' pub _ run run'
  change Env at e e'
  obtain ⟨trace, walk, rfl⟩ := run
  obtain ⟨trace', walk', rfl⟩ := run'
  have env : RunEnv e m a := ⟨adm.1, adm.2, entry⟩
  have env' : RunEnv e' m' a := ⟨adm'.1, adm'.2, entry'⟩
  have eq := pairedEvents env env' pub
    (adm.1.2.2.2.2.2.2.2.2.2.2.2 ▸ walk) (adm'.1.2.2.2.2.2.2.2.2.2.2.2 ▸ walk')
  have stackEq (p : Reference.Address) : stack e p ↔ stack e' p := by
    unfold stack
    rw [pub.2.2.2.1, pub.2.2.2.2.2.2.1]
  have imageEq (p : Reference.Address) : image e p ↔ image e' p := by
    unfold image
    rw [pub.1, pub.2.1]
  have sameData (wr : Bool) : dataBytes e wr trace = dataBytes e' wr trace' := by
    unfold dataBytes
    rw [eq]
    congr 1
    funext p
    have hs : decide (stack e p) = decide (stack e' p) := by
      by_cases hs : stack e p
      · simp [hs, (stackEq p).mp hs]
      · simp [hs, mt (stackEq p).mpr hs]
    have hi : decide (image e p) = decide (image e' p) := by
      by_cases hi : image e p
      · simp [hi, (imageEq p).mp hi]
      · simp [hi, mt (imageEq p).mpr hi]
    rw [hs, hi]
  have sameCalls : calls e trace = calls e' trace' := by
    unfold calls
    rw [eq, env.fixed.2.2.2.2.1, env'.fixed.2.2.2.2.1]
    have sha : shaAddress e = shaAddress e' := by unfold shaAddress; rw [pub.1, pub.2.1]
    rw [sha]
  exact ⟨sameData false, sameData true, sameCalls, rfl, congrArg List.length eq⟩

theorem controlTrace
    (e e' : machine.Env) (m m' : Reference.Memory) (a : Args) (f f' : machine.Final)
    (pcs pcs' : List Reference.Address) (entry : spec.entry m a) (entry' : spec.entry m' a)
    (adm : machine.admissible e m a) (adm' : machine.admissible e' m' a)
    (pub : machine.samePublic e e')
    (_ : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (w : ∃ trace, e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc)
    (w' : ∃ trace, e'.execRun e'.sail e'.cpu f'.sail f'.cpu trace ∧ pcs' = trace.map Event.pc) :
    pcs = pcs' := by
  obtain ⟨trace, moved, rfl⟩ := w
  obtain ⟨trace', moved', rfl⟩ := w'
  exact congrArg (List.map Event.pc) (pairedEvents ⟨adm.1, adm.2, entry⟩ ⟨adm'.1, adm'.2, entry'⟩ pub
    (adm.1.2.2.2.2.2.2.2.2.2.2.2 ▸ moved) (adm'.1.2.2.2.2.2.2.2.2.2.2.2 ▸ moved'))

end Lantern.Proofs.RISCV64.lantern_sha256_at
