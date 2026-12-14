import LanternProofs.X86_64.lantern_pubkey_cache_size.Replay
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private abbrev events (e : Env) (a : Args) (fit : Bool) :=
  observe e.cpu ((path e a fit).map Prod.snd)

private theorem inWord {base j : Nat} (hb : Fits base 8) (hj : j < 8) :
    Within base 8 (addr base + addr j) := by
  unfold Fits at hb
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stackSlotFiltered (e : Env) (hb : e.bound = 32) :
    (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
      (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  change p ∈ (List.range 8).map (fun j => e.cpu.regs.get .rsp + addr j) at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  simp [returnSlotIsStack e hb (List.mem_range.mp hj)]

private theorem readBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) (hb : e.bound = 32) :
    dataBytes e false (events e a (decide (ok m a))) =
      (DataAccess.addresses ⟨false, addr a.validators, 8⟩).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
  unfold dataBytes
  rw [r.accesses]
  by_cases h : ok m a <;>
    simp [observedAccess, h, List.filter_append, List.flatMap_append, stackSlotFiltered e hb]

private theorem writeBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    dataBytes e true (events e a (decide (ok m a))) =
      if ok m a then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) else [] := by
  unfold dataBytes
  rw [r.accesses]
  by_cases h : ok m a <;> simp [observedAccess, h]

private theorem noCalls (e : Env) (a : Args) (fit : Bool) : calls e (events e a fit) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨row, hr, heq⟩ := List.mem_map.mp (observe_mem_snd hx)
  cases fit <;> simp [path] at hr <;> rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [← heq] <;> rfl

private theorem stackFits (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    stackUse e (events e a (decide (ok m a))) ≤ 32 := by
  apply stackUse_le_of_all
  intro x hx
  have hs : x.1.regs.get .rsp ∈ observedSp e (decide (ok m a)) := by
    rw [← r.sp]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hor : x.1.regs.get .rsp = e.cpu.regs.get .rsp ∨ x.1.regs.get .rsp = savedSp e := by
    by_cases h : ok m a <;>
      simp [observedSp, h, or_assoc, or_left_comm, or_comm] at hs ⊢ <;> exact hs
  rcases hor with hh | hh
  · rw [hh]
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; decide
  · rw [hh]
    have : e.cpu.regs.get .rsp + 8 - savedSp e = 32#64 := by unfold savedSp; bv_omega
    rw [this]; decide

private theorem agreeTrace (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e a (decide (ok m a))) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.walked (pathCloses e a _)
  exact ⟨rfl, hp⟩

private theorem projectedResult (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.regs.get .rax).toNat r.final.mem.read := by
  rw [result_iff]
  change if ok m a then _ else _
  rw [r.status, r.memory]
  by_cases h : ok m a
  · simp only [h, ite_true]
    have hs := (exactSize_lt_iff _ _).2 h
    refine ⟨rfl, hs, ?_⟩
    rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  · simp only [h, ite_false]
    exact ⟨rfl, fun p _ => ha.2.memory p⟩

private theorem projectedRead (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (hbound : e.bound = 32) (r : Replay e m a) (p : Reference.Address)
    (hp : p ∈ dataBytes e false (events e a (decide (ok m a)))) : readable m a p := by
  rw [readBytes e m a r hbound] at hp
  have hp' := (List.mem_filter.mp hp).1
  change p ∈ (List.range 8).map (fun j => addr a.validators + addr j) at hp'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
  exact inWord he.2.1 (List.mem_range.mp hi)

private theorem projectedWrite (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (r : Replay e m a) (p : Reference.Address) (hp : p ∈ dataBytes e true (events e a (decide (ok m a)))) :
    writable m a p := by
  rw [writeBytes e m a r] at hp
  by_cases h : ok m a
  · rw [ite_eq_left h] at hp
    have hp' := (List.mem_filter.mp hp).1
    change p ∈ (List.range 8).map (fun j => addr a.size + addr j) at hp'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
    exact inWord he.2.2.2.1 (List.mem_range.mp hi)
  · rw [ite_eq_right h] at hp
    exact (List.not_mem_nil hp).elim

private theorem projectedUnchanged (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Reference.Address) (hp : ¬writable m a p) :
    r.final.mem.read p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : ok m a
  · rw [ite_eq_left h]
    exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hp
  · rw [ite_eq_right h]

private theorem pathLength (e : Env) (a : Args) (fit : Bool) :
    (path e a fit).length ≤ 11 := by cases fit <;> simp [path]

private theorem assembleGuarantees (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (hr : result m a run.status run.after)
    (hwrite : ∀ p ∈ run.writes, writable m a p)
    (hread : ∀ p ∈ run.reads, readable m a p)
    (hstable : ∀ p, ¬writable m a p → run.after p = m p)
    (hc : run.calls = []) (he : run.effects = []) (hstack : run.stack ≤ 32) (hs : run.steps ≤ 11) :
    spec.Guarantees .x86_64 stepBound (stack e) m a run := by
  refine ⟨hr, fun p hp => Or.inl (hwrite p hp), fun p hp => Or.inl (hread p hp),
    fun p hp _ _ => hstable p hp, fun _ _ h => h.elim, fun _ => he, ?_, hstack, hs, he⟩
  intro c h
  rw [hc] at h
  exact (List.not_mem_nil h).elim

private theorem projectStatus (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).status = (f.regs.get .rax).toNat := rfl

private theorem projectAfter (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).after = f.mem.read := rfl

private theorem projectWrites (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).writes = dataBytes e true (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectReads (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).reads = dataBytes e false (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectCalls (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).calls = calls e (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectStack (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).stack = stackUse e (observe e.cpu (rows.map Prod.snd)) := rfl

private theorem projectSteps (e : Env) (f : Cpu) (rows : List (Val × Instr)) :
    (project e f rows).steps = rows.length := rfl

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e a (decide (ok m a)))) := by
  have hb : e.bound = 32 := ha.1.2.2.2.1
  let fit := decide (ok m a)
  let rows := path e a fit
  have writeEquality := projectWrites e r.final rows
  have readEquality := projectReads e r.final rows
  have hcalls := (projectCalls e r.final rows).trans (noCalls e a fit)
  have hstack : (project e r.final rows).stack ≤ 32 := by rw [projectStack]; exact stackFits e m a r
  have hsteps : (project e r.final rows).steps ≤ 11 := by rw [projectSteps]; exact pathLength e a fit
  apply assembleGuarantees e m a _ ?_ ?_ ?_ ?_ hcalls rfl hstack hsteps
  · rw [projectStatus, projectAfter]
    exact projectedResult e m a he ha r
  · rw [writeEquality]
    exact projectedWrite e m a he r
  · rw [readEquality]
    exact projectedRead e m a he hb r
  · rw [projectAfter]
    exact projectedUnchanged e m a he ha r

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked, pathCloses e a _, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hrun⟩ := agreeTrace e m a r hex
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

theorem publicPCs (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (hbase : e₁.base = e₂.base)
    (hn : u64At m₁ a.validators = u64At m₂ a.validators) :
    (path e₁ a (decide (ok m₁ a))).map Prod.fst = (path e₂ a (decide (ok m₂ a))).map Prod.fst := by
  have hf : ok m₁ a = ok m₂ a := congrArg (fun n => n ≤ maxValidators a.preset) hn
  have hd : decide (ok m₁ a) = decide (ok m₂ a) := by by_cases h : ok m₂ a <;> simp only [hf, h, decide_true, decide_false]
  rw [hd]
  unfold path
  simp only [hbase]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨re₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨re₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := agreeTrace e₁ m₁ a re₁ ex₁
  obtain ⟨_, hr₂⟩ := agreeTrace e₂ m₂ a re₂ ex₂
  rw [hr₁, hr₂]
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    apply hmem
    · change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact inWord he₁.2.1 hj
    · exact not_false
  change Env at e₁ e₂
  rcases hpub with ⟨hbase, htext, _, hbound, _, hsp, _⟩
  have hp : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    simp [stack, stackLow, code, hbase, htext, hsp, hbound]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]
    rw [readBytes e₁ m₁ a re₁ ha₁.1.2.2.2.1, readBytes e₂ m₂ a re₂ ha₂.1.2.2.2.1, hp]
  · dsimp only [project]
    rw [writeBytes e₁ m₁ a re₁, writeBytes e₂ m₂ a re₂, hp]
    have hf : ok m₁ a = ok m₂ a := congrArg (fun n => n ≤ maxValidators a.preset) hn
    by_cases h : ok m₂ a <;> simp only [hf, h, ite_true, ite_false]
  · have hc₁ := (projectCalls e₁ re₁.final (path e₁ a (decide (ok m₁ a)))).trans (noCalls e₁ a (decide (ok m₁ a)))
    have hc₂ := (projectCalls e₂ re₂.final (path e₂ a (decide (ok m₂ a)))).trans (noCalls e₂ a (decide (ok m₂ a)))
    exact hc₁.trans hc₂.symm
  · change (path e₁ a (decide (ok m₁ a))).length = (path e₂ a (decide (ok m₂ a))).length
    simpa only [List.length_map] using congrArg List.length (publicPCs e₁ e₂ m₁ m₂ a hbase hn)

private def sample : Args := ⟨.minimal, .phase0, 0x2000, 0x2010⟩
private def sampleBase : Val := 0x4bf5e0
private def sampleSp : Val := 0x3008
private def sampleMem : Mem := mkCodeMem sampleBase (presetBytes sample.preset)
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 55
  fetch := fetchAt (presetBytes sample.preset) (instrAt sample.preset) sampleBase
  loaded := bytesLoaded (presetBytes sample.preset) sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.validators)).set .rsi (addr sample.size)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 32
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change entry sampleMem.read sample
    unfold entry Fits Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · exact ⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨trivial, mkCodeMem_bytesLoaded _ _ (by decide) (by decide), rfl, by decide,
        fun _ => rfl, by decide, by decide, ?_, rfl, by decide, by decide, by decide, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => change i + 2 < 2 at hi; omega
      · intro p hp
        change (p - 0x2ff0#64).toNat < 32 at hp
        rw [BitVec.toNat_sub, show (0x2ff0#64).toNat = 0x2ff0 from rfl] at hp
        have hp' : 0x2ff0 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - sampleBase).toNat < 55 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4bf5e0 from rfl] at hc
          have := p.isLt
          omega
        · intro hw
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2008 at hw
          omega
        · intro hw
          change 0x2010 ≤ p.toNat ∧ p.toNat < 0x2018 at hw
          omega
      · intro p hp hc
        change 0x2010 ≤ p.toNat ∧ p.toNat < 0x2018 at hp
        change (p - sampleBase).toNat < 55 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4bf5e0 from rfl] at hc
        have := p.isLt
        omega

end Lantern.Proofs.X86_64.lantern_pubkey_cache_size

namespace Lantern.X86_64.lantern_pubkey_cache_size

abbrev machine := Lantern.Proofs.X86_64.lantern_pubkey_cache_size.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_pubkey_cache_size.stepBound

theorem equal : Lantern.Reference.PubkeyCacheSize.spec.Equal .x86_64 stepBound machine := Lantern.Proofs.X86_64.lantern_pubkey_cache_size.equal
theorem publicTrace : Lantern.Reference.PubkeyCacheSize.spec.PublicTrace machine := Lantern.Proofs.X86_64.lantern_pubkey_cache_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.PubkeyCacheSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.X86_64.lantern_pubkey_cache_size.nonVacuity

end Lantern.X86_64.lantern_pubkey_cache_size
