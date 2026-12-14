import LanternProofs.X86_64.lantern_zero_deltas.Result

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def filterData (e : Env) (b : Bool) (events : List DataAccess) : List Val :=
  (((events.filter (·.write == b)).flatMap DataAccess.addresses).filter
    fun p => !(decide (stack e p)) && !(decide (code e p)))

theorem filterEvents {e : Env} {f : Cpu} {tr : List (Val × Instr)} {events : List DataAccess}
    (hp : Prefix e f tr events) (b : Bool) :
    dataBytes e b (observe e.cpu (tr.map Prod.snd)) = filterData e b events := by
  unfold dataBytes filterData
  rw [hp.accesses]

theorem filterDataAppend (e : Env) (b : Bool) (xs ys : List DataAccess) :
    filterData e b (xs ++ ys) = filterData e b xs ++ filterData e b ys := by
  simp only [filterData, List.filter_append, List.flatMap_append]

theorem filterStack (e : Env) (p : Val) (b w : Bool)
    (h : ∀ i < 8, stack e (p + addr i)) :
    filterData e b [⟨w, p, 8⟩] = [] := by
  cases b <;> cases w <;> simp [filterData, DataAccess.addresses, List.filter_eq_nil_iff]
  all_goals intro i hi hn; exact False.elim (hn (h i hi))

abbrev invalidTrace (e : Env) :=
  countPath e ++ [(e.base + 20, jumpInvalid), (e.base + 69, setInvalid),
        (e.base + 74, skipShort)] ++ epiloguePath e

abbrev shortTrace (e : Env) :=
  countPath e ++ [(e.base + 20, jumpInvalid), (e.base + 22, requiredSize),
        (e.base + 30, compareSize), (e.base + 33, jumpShort), (e.base + 76, setShort)] ++ epiloguePath e

theorem failedReads {e : Env} {c : Val} (hm : Match e c) {a : Args} {m : Memory}
    (he : Entry m a) (b : Bool) (p : Val)
    (hp : p ∈ filterData e false ([⟨false, addr a.countPtr, 8⟩] ++
      (if b then [⟨false, addr a.list, 8⟩] else []) ++ [⟨false, sp e, 8⟩])) :
    readable m a p := by
  rw [filterDataAppend, filterStack e (sp e) false false (fun _ hi => entryStackByte hm hi),
      List.append_nil, filterDataAppend, List.mem_append] at hp
  rcases hp with h | h
  · left
    simp only [filterData, DataAccess.addresses, beq_self_eq_true, List.filter_cons, ↓reduceIte,
      List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact within_of_add he.countFits (List.mem_range.mp hi)
  · cases b
    · simp [filterData] at h
    · right
      simp only [filterData, DataAccess.addresses, beq_self_eq_true, List.filter_cons, ↓reduceIte,
        List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      have hfit : Fits a.list 8 := by
        have hf := he.listFits; have hh := he.headerFits; unfold Fits at *; omega
      exact within_of_add hfit (List.mem_range.mp hi)

theorem failedWriteEmpty (e : Env) (a : Args) (b : Bool) :
    filterData e true ([⟨false, addr a.countPtr, 8⟩] ++
      (if b then [⟨false, addr a.list, 8⟩] else []) ++ [⟨false, sp e, 8⟩]) = [] := by
  cases b <;> rfl

theorem failedCalls (e : Env) (b : Bool) :
    calls e (observe e.cpu ((if b then shortTrace e else invalidTrace e).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have h := observe_mem_snd hx
  have hnc (i : Instr) (hi : i ∈ (if b then shortTrace e else invalidTrace e).map Prod.snd) :
      isCall i = false := by
    cases b <;> simp [countPath, epiloguePath] at hi
    · rcases hi with h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
    · rcases hi with h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
  exact hnc _ h

theorem failedReturned (e : Env) (m : Memory) (a : Args) (b : Bool)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    machine.returned e (frameReturn e (if b then failedShort e m a else failedInvalid e m a)) := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, put, Regs.get_set_same]
  · intro g hg
    have hsp : .rsp ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hdx : .rdx ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hax : .rax ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hcx : .rcx ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, failedInvalid, failedShort, checkedSize, checkedCount,
        countArgs, atPC, put, Regs.get_set_ne _ _ _ _ hsp, Regs.get_set_ne _ _ _ _ hdx,
        Regs.get_set_ne _ _ _ _ hax, Regs.get_set_ne _ _ _ _ hcx]
  · cases b <;> exact ha.direction
  · cases b <;> rfl

theorem failedGuarantees (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (b : Bool) (h : if b then count m a ≤ validatorLimit ∧ a.extent < required m a
      else validatorLimit < count m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a
        (project e (frameReturn e (if b then failedShort e m a else failedInvalid e m a))
         (if b then shortTrace e else invalidTrace e)) := by
  let f := frameReturn e (if b then failedShort e m a else failedInvalid e m a)
  let tr := if b then shortTrace e else invalidTrace e
  let events : List DataAccess := [⟨false, addr a.countPtr, 8⟩] ++
      (if b then [⟨false, addr a.list, 8⟩] else []) ++ [⟨false, sp e, 8⟩]
  have hp : Prefix e f tr events := by
    cases b
    · exact invalidPath e m a he hm ha h
    · exact shortPath e m a he hm ha h.1 h.2
  have hmem (p : Val) : f.mem.read p = m p := by cases b <;> exact ha.memory p
  have hstatus : (f.regs.get .rax).toNat = expectedStatus m a := by
    cases b
    · change 70 = expectedStatus m a
      exact (ite_eq_left (show validatorLimit < count m a from h)).symm
    · change 1 = expectedStatus m a
      obtain ⟨hn, hs⟩ := (show count m a ≤ validatorLimit ∧ a.extent < required m a from h)
      simp [expectedStatus, Nat.not_lt.mpr hn, hs, Status.BUFFER_TOO_SMALL]
  have hnz : expectedStatus m a ≠ Status.OK := by
    cases b
    · simp [expectedStatus, show validatorLimit < count m a from h, invalidIndex, Status.OK]
    · obtain ⟨hn, hs⟩ := (show count m a ≤ validatorLimit ∧ a.extent < required m a from h)
      simp [expectedStatus, Nat.not_lt.mpr hn, hs, Status.OK, Status.BUFFER_TOO_SMALL]
  refine
    { result := ⟨hstatus, ?_⟩
      writes := ?_
      reads := ?_
      unchanged := fun p _ _ _ => hmem p
      rollback := fun _ p _ => hmem p
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := stackUse_le_of_all _ _ _ hp.stack
      steps := ?_
      effects := rfl }
  · change (if (f.regs.get .rax).toNat = Status.OK then _ else _)
    rw [hstatus, ite_eq_right hnz]
    exact fun p _ => hmem p
  · intro p hw
    change p ∈ dataBytes e true _ at hw
    rw [filterEvents hp, failedWriteEmpty e a b] at hw
    contradiction
  · intro p hr
    change p ∈ dataBytes e false _ at hr
    rw [filterEvents hp] at hr
    exact .inl (failedReads hm he b p hr)
  · intro s hs
    change s ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hs
    rw [failedCalls e b] at hs
    contradiction
  · change tr.length ≤ stepBound m a
    rw [stepBound, ite_eq_right hnz]
    cases b
    · change 9 ≤ 11; decide
    · change 11 ≤ 11; decide

end Lantern.Proofs.X86_64.lantern_zero_deltas
