import LanternProofs.X86_64.lantern_committee_cache_size.Replay
import LanternReference.SaturatingSub
import LanternProofs.X86_64.lantern_committee_cache_size.ABI

namespace Lantern.Proofs.X86_64.lantern_committee_cache_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [← heq] <;> rfl

private theorem stackFits (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    stackUse e (events e a (decide (ok m a))) ≤ 32 := by
  apply stackUse_le_of_all
  intro x hx
  have hs : x.1.regs.get .rsp ∈ observedSp e (decide (ok m a)) := by
    rw [← r.sp]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hor : x.1.regs.get .rsp = e.cpu.regs.get .rsp ∨ x.1.regs.get .rsp = savedSp e := by
    simp only [observedSp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (List.eq_of_mem_replicate h)
    · exact Or.inl h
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

private theorem checkedOutcome (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : abiMachine.admissible e m a) (r : Replay e m a) :
    result m a (r.final.regs.get .rax).toNat r.final.mem.read := by
  rw [r.status, r.memory]
  by_cases h : ok m a
  · simp only [h, ite_true]
    have hs := (fits_iff _ _).2 h
    apply (result_ok hs).2
    refine ⟨rfl, hs, ?_⟩
    change readLE (e.cpu.mem.writeN (addr a.size) (addr (byteSize a.preset (u64At m a.validators))) 8).read a.size 8 = _
    rw [readLE_write8 _ _ _ he.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  · simp only [h, ite_false]
    apply (result_overflow (fun hs => h ((fits_iff _ _).1 hs))).2
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem checkedWrites (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (r : Replay e m a) :
    ∀ p ∈ dataBytes e true (events e a (decide (ok m a))), writable m a p ∨ spec.resourceFootprint m a p := by
  intro p hp
  rw [writeBytes e m a r] at hp
  by_cases h : ok m a
  · rw [ite_eq_left h] at hp
    have hp' := (List.mem_filter.mp hp).1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
    exact Or.inl (inWord he.2.2.2.1 (List.mem_range.mp hi))
  · simp [h] at hp

private theorem checkedReads (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : abiMachine.admissible e m a) (r : Replay e m a) :
    ∀ p ∈ dataBytes e false (events e a (decide (ok m a))), readable m a p ∨ writable m a p ∨ spec.resourceFootprint m a p := by
  intro p hp
  rw [readBytes e m a r ha.1.2.2.2.1] at hp
  have hp' := (List.mem_filter.mp hp).1
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
  exact Or.inl (inWord he.2.1 (List.mem_range.mp hi))

private theorem checkedOutside (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : abiMachine.admissible e m a) (r : Replay e m a) :
    ∀ p, ¬writable m a p → ¬stack e p → r.final.mem.read p = m p := by
  intro p hp _
  rw [r.memory, ← ha.2.memory p]
  by_cases h : ok m a
  · rw [ite_eq_left h]
    exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hp
  · rw [ite_eq_right h]

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : abiMachine.admissible e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a
      (project e r.final (path e a (decide (ok m a)))) := by
  constructor
  · exact checkedOutcome e m a he ha r
  · simpa only [project, spec, events] using checkedWrites e m a he r
  · simpa only [project, spec, events] using checkedReads e m a he ha r
  · intro p hw _ hs
    simpa only [project] using checkedOutside e m a he ha r p hw hs
  · intro _ p hp
    exact hp.elim
  · intros
    rfl
  · intro c hc
    simp only [project] at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · simpa only [project, spec, events] using stackFits e m a r
  · simp only [project]
    change (path e a (decide (ok m a))).length ≤ 12
    by_cases h : ok m a <;> simp [path, h]
  · rfl

theorem equal : spec.Equal .x86_64 stepBound abiMachine := by
  intro e m a he ha
  obtain ⟨rr⟩ := replay e m a ha he
  let expected := project e rr.final (path e a (decide (ok m a)))
  have exec : Exec e rr.final expected := ⟨_, rr.walked, pathCloses e a _, rfl⟩
  refine ⟨⟨rr.final, expected, exec⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hr⟩ := agreeTrace e m a rr hex
  rw [hf, hr]
  exact ⟨projectedGuarantees e m a he ha rr, rr.returnAbi, rr.mxcsr, rr.fsBase, rr.gsBase⟩

theorem publicPCs (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (hbase : e₁.base = e₂.base)
    (hn : u64At m₁ a.validators = u64At m₂ a.validators) :
    (path e₁ a (decide (ok m₁ a))).map Prod.fst = (path e₂ a (decide (ok m₂ a))).map Prod.fst := by
  have hb : decide (ok m₁ a) = decide (ok m₂ a) := by
    apply decide_eq_decide.mpr
    simp only [ok, hn]
  simp only [path, hbase, hb]

theorem publicTrace : spec.PublicTrace abiMachine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change Env at e₁ e₂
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
    · intro hsecret
      apply hsecret
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact inWord he₁.2.1 hj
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
    have h : ok m₁ a ↔ ok m₂ a := by simp only [ok, hn]
    by_cases k : ok m₁ a
    · rw [ite_eq_left k, ite_eq_left (h.mp k)]
    · rw [ite_eq_right k, ite_eq_right (fun h' => k (h.mpr h'))]
  · dsimp only [project]
    change calls e₁ (events e₁ a _) = calls e₂ (events e₂ a _)
    rw [noCalls, noCalls]
  · change (path e₁ a (decide (ok m₁ a))).length = (path e₂ a (decide (ok m₂ a))).length
    simpa only [List.length_map] using congrArg List.length (publicPCs e₁ e₂ m₁ m₂ a hbase hn)

private def sample : Args := ⟨.minimal, .phase0, 0x2000, 0x2010⟩
private def sampleBase : Val := 0x4bf550
private def sampleSp : Val := 0x3008
private def sampleResume : Val := 0x47e61f
private def sampleCode : Mem := mkCodeMem sampleBase (presetBytes sample.preset)
private def sampleMem : Mem := sampleCode.writeN sampleSp sampleResume 8

private theorem sampleLoaded : bytesLoaded (presetBytes sample.preset) sampleBase sampleMem := by
  obtain ⟨hfit, hwords⟩ := mkCodeMem_bytesLoaded sampleBase (presetBytes sample.preset) (by decide) (by decide)
  refine ⟨hfit, fun k => ⟨(hwords k).1, ?_⟩⟩
  change (sampleCode.writeN (addr 0x3008) sampleResume 8).read _ = _
  rw [writeN_read_outside_within _ _ 8 0x3008 (by decide)]
  · exact (hwords k).2
  · unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x4bf550 from rfl]
    have hk : k.val < 48 := k.isLt
    rw [Nat.mod_eq_of_lt (show k.val < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 48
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

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ abiMachine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change 8192 % 8 = 0 ∧ Fits 8192 8 ∧ 8208 % 8 = 0 ∧ Fits 8208 8 ∧ Apart 8208 8 8192 8
    refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide, ?_⟩
    unfold Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · exact ⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨trivial, sampleLoaded, rfl, by decide,
        fun _ => rfl, by decide, by decide, ?_, rfl, by decide, by decide, by decide, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => simp [argsList] at hi; omega
      · intro p hp
        change (p - 0x2ff0#64).toNat < 32 at hp
        rw [BitVec.toNat_sub, show (0x2ff0#64).toNat = 0x2ff0 from rfl] at hp
        have hp' : 0x2ff0 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - sampleBase).toNat < 48 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4bf550 from rfl] at hc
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
        change (p - sampleBase).toNat < 48 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4bf550 from rfl] at hc
        have := p.isLt
        omega

end Lantern.Proofs.X86_64.lantern_committee_cache_size

namespace Lantern.X86_64.lantern_committee_cache_size

abbrev abiMachine := Lantern.Proofs.X86_64.lantern_committee_cache_size.abiMachine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_committee_cache_size.stepBound

theorem equal : Lantern.Reference.CommitteeCacheSize.spec.Equal .x86_64 stepBound abiMachine :=
  Lantern.Proofs.X86_64.lantern_committee_cache_size.equal

theorem publicTrace : Lantern.Reference.CommitteeCacheSize.spec.PublicTrace abiMachine :=
  Lantern.Proofs.X86_64.lantern_committee_cache_size.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeCacheSize.spec.entry m a ∧ abiMachine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_committee_cache_size.nonVacuity

end Lantern.X86_64.lantern_committee_cache_size
