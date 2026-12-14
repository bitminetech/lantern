import LanternProofs.X86_64.lantern_pubkey_cache_init.Complete
import LanternProofs.X86_64.lantern_pubkey_cache_init.Witness
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def finalExit (a : Args) (n : Nat) : Exit :=
  if maxValidators a.preset < n then .overflow
  else if a.extent < exactSize a.preset n then .short
  else .fitted

def beforeReturn (e : Env) (a : Args) (n : Nat) : List (Val × Instr) :=
  firstTrace e a.preset ++
    (if maxValidators a.preset < n then [] else
      extentTrace e a.preset ++
        if a.extent < exactSize a.preset n then [] else
          fixedTrace e a.preset ++ cursorTrace e a.preset ++ loopTrace e n) ++
    [(e.base + addr (finalExit a n).start, (finalExit a n).assign)]

theorem trace_parts (e : Env) (a : Args) (n : Nat) :
    trace e a n = beforeReturn e a n ++ [(e.base + addr (finalExit a n).end, ret)] := by
  by_cases ho : maxValidators a.preset < n
  · simp [trace, beforeReturn, finalExit, Exit.trace, ho, List.append_assoc]
  · by_cases hs : a.extent < exactSize a.preset n <;>
      simp [trace, beforeReturn, finalExit, Exit.trace, ho, hs, List.append_assoc]

private theorem noNested {e : Env} {a : Args} {n : Nat} {row : Val × Instr}
    (hrow : row ∈ beforeReturn e a n) : isCall row.2 = false ∧ isReturn row.2 = false := by
  by_cases ho : maxValidators a.preset < n
  · simp only [beforeReturn, finalExit, ho, ite_true, List.append_nil, List.mem_append,
      firstTrace, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with (rfl | rfl | rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩
  · by_cases hs : a.extent < exactSize a.preset n
    · simp only [beforeReturn, finalExit, ho, hs, ite_false, ite_true, List.append_nil, List.mem_append,
        firstTrace, extentTrace, List.mem_cons, List.not_mem_nil, or_false] at hrow
      repeat' rcases hrow with hrow | hrow
      all_goals exact ⟨rfl, rfl⟩
    · simp only [beforeReturn, finalExit, ho, hs, ite_false, List.mem_append,
        firstTrace, extentTrace, fixedTrace, cursorTrace, List.mem_cons, List.not_mem_nil, or_false] at hrow
      repeat' rcases hrow with hrow | hrow
      all_goals first | exact ⟨rfl, rfl⟩ | exact loopNoCallsOrReturns hrow

theorem traceCloses (e : Env) (a : Args) (n : Nat) : closes 0 (trace e a n) = true := by
  rw [trace_parts]
  exact closes_append_ret (fun _ hx => noNested hx) rfl

theorem traceLength (e : Env) (a : Args) (n : Nat) :
    (trace e a n).length ≤ 20 + 4 * n := by
  by_cases ho : maxValidators a.preset < n
  · simp [trace, ho, firstTrace, Exit.trace]
    omega
  · by_cases hs : a.extent < exactSize a.preset n <;>
      simp [trace, ho, hs, firstTrace, extentTrace, fixedTrace, cursorTrace, loopTrace_len, Exit.trace] <;> omega

theorem noCalls (e : Env) (a : Args) (n : Nat) :
    calls e (observe e.cpu ((trace e a n).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨row, hr, h⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [trace_parts] at hr
  rcases List.mem_append.mp hr with hr | hr
  · rw [← h]
    exact (noNested hr).1
  · simp only [List.mem_singleton] at hr
    rw [← h, hr]
    rfl

theorem inWord {base j : Nat} (hb : Fits base 8) (hj : j < 8) :
    Within base 8 (addr base + addr j) := by
  unfold Fits at hb
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem wordAddresses {base : Nat} {write : Bool} {p : Reference.Address}
    (fits : Fits base 8) (hp : p ∈ (⟨write, addr base, 8⟩ : DataAccess).addresses) :
    Within base 8 p := by
  change p ∈ (List.range 8).map (fun j => addr base + addr j) at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  exact inWord fits (List.mem_range.mp hj)

theorem loopWrites_map (a : Args) (index n : Nat) :
    loopWrites a index n = (List.range' index n).map
      (fun i => writeBytes (a.cache + entryStatus a.preset i)) := by
  induction n generalizing index with
  | zero => rfl
  | succ n ih => rw [loopWrites, List.range'_succ, List.map_cons, ih]

theorem cacheWrites_map (a : Args) (n : Nat) :
    cacheWrites a n = (fixedWrites a.preset n ++ entryWrites a.preset n).map
      (fun w => writeBytes (a.cache + w.1)) := by
  rw [cacheWrites, loopWrites_map, entryWrites, List.map_append, List.map_map, List.range_eq_range']
  rfl

theorem cacheWrites_writes {a : Args} {n : Nat} {x : DataAccess} (h : x ∈ cacheWrites a n) :
    x.write = true := by
  rw [cacheWrites_map] at h
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem cacheWrites_allowed {a : Args} {m : Memory} {n : Nat} {x : DataAccess}
    (he : Entry m a) (hsize : exactSize a.preset n ≤ a.extent) (h : x ∈ cacheWrites a n)
    {p : Reference.Address} (hp : p ∈ x.addresses) : writable m a p := by
  rw [cacheWrites_map] at h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  have allowed := wordWithin hsize (base := a.cache) hw
  have hfit : Fits (a.cache + w.1) 8 := by
    have ha := he.cacheFit
    have hb := allowed.2.2.1
    unfold Fits at *
    omega
  exact allowed.2.2.2 _ (wordAddresses hfit hp)

theorem schedule_read {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : Entry m a)
    {x : DataAccess} {p : Reference.Address} (hx : x ∈ dataSchedule e a (u64At m a.validators))
    (hread : x.write = false) (hp : p ∈ x.addresses) (noStack : ¬stack e p) : readable m a p := by
  simp only [dataSchedule, List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | hx) | rfl
  · exact .inl (wordAddresses he.validatorsFit hp)
  · split at hx
    · exact (List.not_mem_nil hx).elim
    · simp only [List.singleton_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hfit : Fits a.cache 8 := by
          have h1 := he.cacheFit
          have h2 := he.headerFit
          unfold Fits at *
          omega
        exact .inr (wordAddresses hfit hp)
      · split at hx
        · exact (List.not_mem_nil hx).elim
        · rw [cacheWrites_writes hx] at hread
          contradiction
  · change p ∈ (List.range 8).map (fun j => e.cpu.regs.get .rsp + addr j) at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact (noStack (returnSlotIsStack e ha.1.bound (List.mem_range.mp hj))).elim

theorem schedule_write {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    {x : DataAccess} {p : Reference.Address} (hx : x ∈ dataSchedule e a (u64At m a.validators))
    (hwrite : x.write = true) (hp : p ∈ x.addresses) : writable m a p := by
  simp only [dataSchedule, List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | hx) | rfl
  · contradiction
  · split at hx
    · exact (List.not_mem_nil hx).elim
    · simp only [List.singleton_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · contradiction
      · split at hx
        · exact (List.not_mem_nil hx).elim
        · rename_i _ hsize
          exact cacheWrites_allowed he (Nat.le_of_not_gt hsize) hx hp
  · contradiction

theorem projectAccess {e : Env} {m : Memory} {a : Args} (replay : Replay e m a)
    (wr : Bool) {p : Reference.Address}
    (hp : p ∈ dataBytes e wr (observe e.cpu ((trace e a (u64At m a.validators)).map Prod.snd))) :
    ∃ x ∈ dataSchedule e a (u64At m a.validators), x.write = wr ∧ p ∈ x.addresses ∧ ¬ stack e p := by
  unfold dataBytes at hp
  rw [replay.run.accesses] at hp
  obtain ⟨hmem, hfilter⟩ := List.mem_filter.mp hp
  obtain ⟨x, hx, hword⟩ := List.mem_flatMap.mp hmem
  obtain ⟨hx, hw⟩ := List.mem_filter.mp hx
  have noStack : ¬stack e p := by
    intro hs
    simp [hs] at hfilter
  exact ⟨x, hx, by simpa using hw, hword, noStack⟩

private theorem assembleGuarantees (e : Env) (m : Memory) (a : Args) (r : Lantern.Contract.Run)
    (hr : result m a r.status r.after) (hw : ∀ p ∈ r.writes, writable m a p)
    (hd : ∀ p ∈ r.reads, readable m a p) (hf : ∀ p, ¬writable m a p → r.after p = m p)
    (hc : r.calls = []) (he : r.effects = []) (hs : r.stack ≤ 8) (hn : r.steps ≤ stepBound m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a r := by
  refine ⟨hr, fun p hp => .inl (hw p hp), fun p hp => .inl (hd p hp),
    fun p hp _ _ => hf p hp, fun _ _ h => h.elim, fun _ => he, ?_, hs, hn, he⟩
  intro c h
  rw [hc] at h
  exact (List.not_mem_nil h).elim

private theorem projectWrites (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).writes = dataBytes e true (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectReads (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).reads = dataBytes e false (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectCalls (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).calls = calls e (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectStack (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).stack = stackUse e (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem replayStack {e : Env} {m : Memory} {a : Args} (r : Replay e m a) :
    stackUse e (observe e.cpu ((trace e a (u64At m a.validators)).map Prod.snd)) ≤ 8 := by
  apply stackUse_le_of_all
  intro x hx
  rw [r.run.rsp _ hx, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 by bv_omega]
  decide

theorem projectGuarantees {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (trace e a (u64At m a.validators))) := by
  let n := u64At m a.validators
  let rows := trace e a n
  let run := project e r.final rows
  change spec.Guarantees .x86_64 stepBound (stack e) m a run
  have hcalls : run.calls = [] := (projectCalls e r.final rows).trans (noCalls e a n)
  have hstack : run.stack ≤ 8 := (projectStack e r.final rows).symm ▸ replayStack r
  have hsteps : run.steps ≤ stepBound m a := traceLength e a n
  apply assembleGuarantees e m a run r.result ?_ ?_ ?_ hcalls rfl hstack hsteps
  · change ∀ p ∈ (project e r.final rows).writes, writable m a p
    rw [projectWrites]
    intro p hp
    obtain ⟨x, hx, hw, hword, _⟩ := projectAccess r true hp
    exact schedule_write he hx hw hword
  · change ∀ p ∈ (project e r.final rows).reads, readable m a p
    rw [projectReads]
    intro p hp
    obtain ⟨x, hx, hr, hword, hns⟩ := projectAccess r false hp
    exact schedule_read ha he hx hr hword hns
  · intro p h
    change r.final.mem.read p = m p
    rw [r.after]
    exact outputUnchanged m a p h

theorem agreeTrace {e : Env} {m : Memory} {a : Args} (r : Replay e m a) {f : Cpu}
    {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (trace e a (u64At m a.validators)) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.run.walked (traceCloses e a _)
  exact ⟨rfl, hp⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := allExecution ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.run.walked, traceCloses e a _, rfl⟩⟩, ?_⟩
  intro f run exec
  obtain ⟨hf, hrun⟩ := agreeTrace r exec
  exact ⟨hrun.symm ▸ projectGuarantees ha he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨re₁⟩ := allExecution ha₁ he₁
  obtain ⟨re₂⟩ := allExecution ha₂ he₂
  obtain ⟨_, hr₁⟩ := agreeTrace re₁ ex₁
  obtain ⟨_, hr₂⟩ := agreeTrace re₂ ex₂
  rw [hr₁, hr₂]
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have h : readable m₁ a (addr (a.validators + j)) := by
      apply Or.inl
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact inWord he₁.validatorsFit hj
    exact hmem _ h (fun ns => ns h)
  change Env at e₁ e₂
  rcases hpub with ⟨hbase, htext, _, hbound, _, hsp, _⟩
  have hfilter : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    simp [stack, stackLow, code, hbase, htext, hsp, hbound]
  have haddrs : dataSchedule e₁ a (u64At m₁ a.validators) = dataSchedule e₂ a (u64At m₂ a.validators) := by
    simp only [hn, dataSchedule, hsp]
  have htrace : trace e₁ a (u64At m₁ a.validators) = trace e₂ a (u64At m₂ a.validators) := by
    have hlo : ∀ n, loopTrace e₁ n = loopTrace e₂ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [loopTrace, ih, loopBlock, hbase]
    simp only [hn, trace, firstTrace, extentTrace, fixedTrace, cursorTrace, Exit.trace, hbase, hlo]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]
    rw [re₁.run.accesses, re₂.run.accesses, haddrs, hfilter]
  · dsimp only [project, dataBytes]
    rw [re₁.run.accesses, re₂.run.accesses, haddrs, hfilter]
  · have hc₁ := (projectCalls e₁ re₁.final (trace e₁ a (u64At m₁ a.validators))).trans (noCalls e₁ a _)
    have hc₂ := (projectCalls e₂ re₂.final (trace e₂ a (u64At m₂ a.validators))).trans (noCalls e₂ a _)
    exact hc₁.trans hc₂.symm
  · dsimp only [project]
    rw [htrace]

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init

namespace Lantern.X86_64.lantern_pubkey_cache_init

abbrev machine := Lantern.Proofs.X86_64.lantern_pubkey_cache_init.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_pubkey_cache_init.stepBound

theorem equal : Lantern.Reference.PubkeyCacheInit.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_pubkey_cache_init.equal

theorem publicTrace : Lantern.Reference.PubkeyCacheInit.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_pubkey_cache_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.PubkeyCacheInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_pubkey_cache_init.nonVacuity

end Lantern.X86_64.lantern_pubkey_cache_init
