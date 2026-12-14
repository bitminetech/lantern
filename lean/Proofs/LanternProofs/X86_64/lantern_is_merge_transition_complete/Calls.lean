import LanternProofs.X86_64.lantern_all_zero.Equal
import LanternProofs.X86_64.lantern_is_merge_transition_complete.Linked

namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

private abbrev Leaf := Lantern.Proofs.X86_64.lantern_all_zero.machine
private abbrev leafBytes := Lantern.Models.X86_64.lantern_all_zero.bytes0
private abbrev leafInstructions := Lantern.Proofs.X86_64.lantern_all_zero.instrAt

structure Match (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = 225
  bound : e.bound = 136
  fetch : e.fetch = fetch p e.base
  loaded : e.loaded = loaded p e.base
  leafLabel : e.calleeName (leafBase e.base) = "lantern_all_zero"
  leafRead : ∀ q, (q - leafBase e.base).toNat < 31 →
    e.authority.readable q ∧ e.authority.executable q

theorem wrapperFetch {p : Preset} {e : Env} (hm : Match p e) {s : Cpu} {o : Nat} {i : Instr}
    (hc : loaded p e.base s.mem) (hr : s.rip = e.base + addr o)
    (hin : instrAt p o = some i) (hfit : o + i.len ≤ 225) (hlt : o < 225) :
    e.fetch s = some i := by
  have hn : (s.rip - e.base).toNat = o := by
    rw [hr, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hm.fetch]
  unfold fetch
  rw [hn, linkedSize]
  simp only [hlt, ite_true]
  exact fetchAt_of_loaded _ _ _ _ _ _ hc.1 hr hin (by rwa [linkedSize]) (by omega)

private theorem leafFetchNotWrapper {base q : Val}
    (h : (q - leafBase base).toNat < 31) : ¬ (q - base).toNat < 225 := by
  intro h'
  have he : q - leafBase base = (q - base) + 32#64 := by
    unfold leafBase
    bv_omega
  have h32 : (32#64).toNat = 32 := rfl
  rw [he, BitVec.toNat_add, h32, Nat.mod_eq_of_lt (by omega : (q - base).toNat + 32 < 2^64)] at h
  change (q - base).toNat + 32 < 31 at h
  omega

private theorem leafFetchInside {base : Val} {s : Cpu} {i : Instr}
    (h : fetchAt leafBytes leafInstructions (leafBase base) s = some i) :
    (s.rip - leafBase base).toNat < 31 := by
  unfold fetchAt at h
  dsimp only at h
  cases hi : leafInstructions (s.rip - leafBase base).toNat with
  | none => rw [hi] at h; cases h
  | some ins =>
    rw [hi] at h
    by_cases hfit : (s.rip - leafBase base).toNat + ins.len ≤ leafBytes.size
    · rw [lantern_all_zero.imageSize] at hfit
      by_cases ht : (s.rip - leafBase base).toNat < 31
      · exact ht
      · have he : (s.rip - leafBase base).toNat = 31 := by omega
        rw [he] at hi
        cases hi
    · simp only [hfit, false_and, ite_false] at h
      cases h

private theorem leafFetch {p : Preset} {e : Env} (hm : Match p e) {s : Cpu} {i : Instr}
    (h : fetchAt leafBytes leafInstructions (leafBase e.base) s = some i) :
    e.fetch s = some i := by
  rw [hm.fetch]
  unfold fetch
  rw [linkedSize, ite_eq_right (leafFetchNotWrapper (leafFetchInside h))]
  exact h

private theorem runTransport {f₁ f₂ : Cpu → Option Instr}
    (same : ∀ s i, f₁ s = some i → f₂ s = some i) :
    ∀ {s t : Cpu} {trace : List (Val × Instr)}, Lantern.Models.X86_64.Run f₁ s trace t → Lantern.Models.X86_64.Run f₂ s trace t
  | _, _, _, .nil s => .nil s
  | _, _, _, .step live fetched rest => .step live (same _ _ fetched) (runTransport same rest)

/-- A prefix that has discharged every nested call and can continue at depth zero. -/
def OpenPrefix (trace : List (Val × Instr)) : Prop :=
  ∀ tail, closes 0 tail = true → closes 0 (trace ++ tail) = true

theorem OpenPrefix.append {a b : List (Val × Instr)} (ha : OpenPrefix a) (hb : OpenPrefix b) :
    OpenPrefix (a ++ b) := by
  intro tail ht
  rw [List.append_assoc]
  exact ha _ (hb _ ht)

theorem OpenPrefix.flat {trace : List (Val × Instr)}
    (h : ∀ x ∈ trace, isCall x.2 = false ∧ isReturn x.2 = false) : OpenPrefix trace := by
  intro tail ht
  induction trace with
  | nil => exact ht
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hx.1, hx.2, Bool.false_eq_true, ite_false]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem closes_under_call {d : Nat} {trace : List (Val × Instr)}
    (h : closes d trace = true) (tail : List (Val × Instr)) :
    closes (d + 1) (trace ++ tail) = closes 0 tail := by
  induction trace generalizing d with
  | nil => simp [closes] at h
  | cons x xs ih =>
    by_cases hr : isReturn x.2 = true
    · cases d with
      | zero =>
        have hi : xs = [] := by simpa only [closes, hr, ite_true, List.isEmpty_iff] using h
        subst xs
        simp [closes, hr]
      | succ d =>
        simp only [List.cons_append, closes, hr, ite_true] at h ⊢
        exact ih h
    · have hr' := Bool.eq_false_iff.mpr hr
      cases hc : isCall x.2 <;>
        simp only [List.cons_append, closes, hr', hc, Bool.false_eq_true, ite_false, ite_true] at h ⊢
      · exact ih h
      · exact ih h

theorem OpenPrefix.call {x : Val × Instr} {trace : List (Val × Instr)}
    (hc : isCall x.2 = true) (hr : isReturn x.2 = false) (h : closes 0 trace = true) :
    OpenPrefix (x :: trace) := by
  intro tail ht
  simp only [List.cons_append, closes, hr, hc, Bool.false_eq_true, ite_false, ite_true]
  exact (closes_under_call h tail).trans ht

/-- State immediately after a real wrapper CALL retires. -/
def called (s : Cpu) (base : Val) : Cpu :=
  { s with
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + 5)
    regs := s.regs.set .rsp (s.regs.get .rsp - 8)
    rip := leafBase base }

def leafEnv (e : Env) (s : Cpu) : Env :=
  { base := leafBase e.base
    textSize := 31
    fetch := fetchAt leafBytes leafInstructions (leafBase e.base)
    loaded := bytesLoaded leafBytes (leafBase e.base)
    valid := True
    calleeName := fun _ => ""
    cpu := called s e.base
    authority := e.authority
    bound := 8
    entryOffset := 0 }

theorem leafMatch {e : Env} {s : Cpu} : lantern_all_zero.Match (leafEnv e s) := by
  exact ⟨rfl, by exact lantern_all_zero.imageSize.symm, rfl, rfl, rfl⟩

private theorem returnStoppedAt {fetch : Cpu → Option Instr}
    {s f : Cpu} {trace : List (Val × Instr)}
    (run : Lantern.Models.X86_64.Run fetch s trace f) {depth : Nat}
    (closed : closes depth trace = true) (stopped : ¬Live f) :
    ∃ u i, fetch u = some i ∧ u.rip = f.rip := by
  induction run generalizing depth with
  | nil => simp [closes] at closed
  | @step s i tail f hs hi ht ih =>
    cases tail with
    | nil =>
      have hret : isReturn i = true := by
        cases h : isReturn i with
        | true => rfl
        | false =>
          cases hcall : isCall i <;> simp [closes, h, hcall] at closed
      cases ht
      obtain ⟨op, len⟩ := i
      have hop : op = .ret := by cases op <;> simp_all [isReturn]
      subst op
      cases hc : canonical (s.readMem .q (s.regs.get .rsp)) with
      | false => exact ⟨s, ⟨.ret, len⟩, hi, (step_ret_refused_frame hs hc).2.1.symm⟩
      | true =>
        exfalso
        apply stopped
        rw [step_ret_taken hs hc]
        exact hs
    | cons head tail =>
      by_cases hret : isReturn i = true
      · cases depth with
        | zero => simp [closes, hret] at closed
        | succ d =>
          refine ih (depth := d) ?_ stopped
          simpa [closes, hret] using closed
      · have hr := Bool.eq_false_iff.mpr hret
        by_cases hcall : isCall i = true
        · refine ih (depth := depth + 1) ?_ stopped
          simpa [closes, hr, hcall] using closed
        · refine ih (depth := depth) ?_ stopped
          have hcall' := Bool.eq_false_iff.mpr hcall
          simpa [closes, hr, hcall'] using closed

/-- The wrapper must establish the pointer ABI in the retired CALL state.
The checked leaf theorem supplies the complete run, return and frame. -/
theorem linkCall {p : Preset} {e : Env} {s : Cpu} {o : Nat} (hm : Match p e)
    (ho : o ∈ callSites) (hc : loaded p e.base s.mem)
    (hr : s.rip = e.base + addr o) (hlive : Live s)
    (hret : (called s e.base).mem.readSize .q ((called s e.base).regs.get .rsp) = s.rip + 5)
    (args : AllZero.Args)
    (he : AllZero.Entry (called s e.base).mem.read args)
    (ha : Admissible (AllZero.argsList args)
      (AllZero.readable (called s e.base).mem.read args)
      (AllZero.writable (called s e.base).mem.read args)
      (leafEnv e s) (called s e.base).mem.read) :
    ∃ f tr run, Lantern.Models.X86_64.Run e.fetch s ((s.rip, ⟨.call (.rel (callDisp o)), 5⟩) :: tr) f ∧
      closes 0 tr = true ∧
      AllZero.spec.Guarantees .x86_64 lantern_all_zero.stepBound
        (stack (leafEnv e s)) (called s e.base).mem.read args run ∧
      Leaf.returned (leafEnv e s) f ∧ Live f ∧ run = project (leafEnv e s) f tr ∧
      X86.step ⟨.call (.rel (callDisp o)), 5⟩ s = called s e.base ∧
      tr = lantern_all_zero.linkedTrace (leafBase e.base) (AllZero.count (called s e.base).mem.read args) ∧
      accessList (observe (called s e.base) (tr.map Prod.snd)) =
        lantern_all_zero.linkedAccesses ((called s e.base).regs.get .rsp) args
          (AllZero.count (called s e.base).mem.read args) ∧
      (∀ x ∈ observe (called s e.base) (tr.map Prod.snd), x.1.regs.get .rsp = (called s e.base).regs.get .rsp) := by
  have hi : instrAt p o = some ⟨.call (.rel (callDisp o)), 5⟩ := by
    simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> cases p <;> decide
  have hn : o + 5 ≤ 225 := by
    simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide
  have hfetch := wrapperFetch hm hc hr hi hn (by omega)
  have heq : s.rip + 5#64 + callDisp o = leafBase e.base := by
    rw [hr]
    exact (callTarget _ ho).1
  have hcan : canonical (s.rip + 5#64 + callDisp o) = true := by
    rw [heq]
    simpa using bytesLoaded_canonical_at hc.2 0 (by decide)
  have hcall : X86.step ⟨.call (.rel (callDisp o)), 5⟩ s = called s e.base := by
    rw [step_call_rel (callDisp o) hlive hcan]
    change s.rip + BitVec.ofNat 64 5 + callDisp o = leafBase e.base at heq
    rw [heq]
    rfl
  obtain ⟨⟨f, run, hx⟩, hcorrect⟩ :=
    lantern_all_zero.equal (leafEnv e s) (called s e.base).mem.read args he ⟨leafMatch, ha⟩
  obtain ⟨tr, htr, hcl, hproject⟩ := hx
  have htr' : Lantern.Models.X86_64.Run e.fetch (called s e.base) tr f :=
    runTransport (fun _ _ h => leafFetch hm h) htr
  have hwhole : Lantern.Models.X86_64.Run e.fetch s ((s.rip, ⟨.call (.rel (callDisp o)), 5⟩) :: tr) f :=
    .step hlive hfetch (hcall ▸ htr')
  have hc := hcorrect f run ⟨tr, htr, hcl, hproject⟩
  have hl : Live f := by
    by_cases hf : Live f
    · exact hf
    exfalso
    obtain ⟨u, i, hu, hup⟩ := returnStoppedAt htr hcl hf
    have hleaf := leafFetchInside hu
    rw [hup] at hleaf
    have hp : f.rip = s.rip + 5 := hc.2.1.1.trans hret
    have hwrap : (f.rip - e.base).toNat < 225 := by
      rw [hp, hr]
      have hcalc : e.base + addr o + 5 - e.base = addr (o + 5) := by
        rw [BitVec.add_assoc, BitVec.add_comm e.base, BitVec.add_sub_cancel]
        exact (BitVec.ofNat_add o 5).symm
      rw [hcalc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> decide
    exact leafFetchNotWrapper hleaf hwrap
  obtain ⟨ht, ha', hs⟩ := lantern_all_zero.linkedObservations (leafEnv e s)
    (called s e.base).mem.read args he ⟨leafMatch, ha⟩ htr hcl
  exact ⟨f, tr, run, hwhole, hcl, hc.1, hc.2, hl, hproject, hcall, ht, ha', hs⟩

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete
