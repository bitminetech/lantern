import LanternProofs.X86_64.lantern_is_merge_transition_complete.Equal

namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

private abbrev imageLeaf := Lantern.Models.X86_64.lantern_all_zero.bytes0
private abbrev stateStart : Nat := 0x10000000000
private abbrev outStart : Nat := 0x10000800000
private abbrev stackStart : Nat := 0x10000900008
private abbrev returnTo : Nat := 0x10000a00000

private def sampleArgs (p : Preset) : Args := ⟨p, stateStart, outStart, stateFixed p + headerFixed⟩

private def sampleData (p : Preset) : Mem :=
  let m := Mem.empty.writeN (addr (stateStart + headerPart p)) (addr (stateFixed p)) 8
  let m := m.writeN (addr (stateStart + headerPart p + 8)) 1 8
  let m := m.writeN (addr stateStart) (addr (stateFixed p + headerFixed)) 8
  let m := m.writeN (addr (stateStart + stateFixed p)) (addr headerFixed) 8
  let m := m.writeN (addr (stateStart + stateFixed p + 0x1c0)) (addr headerFixed) 8
  m.writeN (addr stackStart) (addr returnTo) 8

private def prependCode (base : Val) (bytes : ByteArray) (m : Mem) : Mem :=
  ⟨(mkCodeMem base bytes).bytes ++ m.bytes⟩

private theorem subtractOffset {base : Val} {i : Nat} (hi : i < 2^64) :
    (base + addr i - base).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

private theorem prependOutside {base : Val} {bytes : ByteArray} {m : Mem} {q : Val}
    (hfit : base.toNat + bytes.size ≤ 2^64) (hq : ¬(q - base).toNat < bytes.size) :
    (prependCode base bytes m).read q = m.read q := by
  simp only [prependCode, Mem.read, List.find?_append]
  have hn : ((mkCodeMem base bytes).bytes.find? (fun b => b.1 == q)) = none := by
    apply List.find?_eq_none.mpr
    intro row hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    intro h
    have h := beq_iff_eq.mp h
    change base + addr i.val = q at h
    apply hq
    rw [← h, subtractOffset (by have := i.isLt; omega)]
    exact i.isLt
  rw [hn]
  rfl

private theorem prependLoaded {base : Val} {bytes : ByteArray} (m : Mem)
    (hcanon : base.toNat + bytes.size ≤ 2^47) :
    bytesLoaded bytes base (prependCode base bytes m) := by
  have hfit : base.toNat + bytes.size ≤ 2^64 := by omega
  have h := mkCodeMem_bytesLoaded base bytes hfit hcanon
  refine ⟨hfit, fun i => ⟨(h.2 i).1, ?_⟩⟩
  let q := base + addr i.val
  have hread := (h.2 i).2
  change (mkCodeMem base bytes).read q = _ at hread
  change (prependCode base bytes m).read q = _
  simp only [prependCode, Mem.read, List.find?_append]
  unfold Mem.read at hread
  cases hs : (mkCodeMem base bytes).bytes.find? (fun b => b.1 == q) with
  | some _ => simpa only [hs, Option.some_or] using hread
  | none =>
    have hi : (q, BitVec.ofNat 8 bytes[i.val].toNat) ∈ (mkCodeMem base bytes).bytes :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hn := List.find?_eq_none.mp hs _ hi
    simp at hn

@[irreducible] private def sampleMemory (p : Preset) (b : Val) : Mem :=
  prependCode b (linkedBytes p) (prependCode (leafBase b) imageLeaf (sampleData p))

private theorem relativeRange {base q : Val} {n : Nat} (hfit : base.toNat + n ≤ 2 ^ 64)
    (h : (q - base).toNat < n) : base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + n := by
  have := q.isLt
  rw [BitVec.toNat_sub] at h
  omega

private theorem baseLeaf {b : Val} (hlo : 0x4000 ≤ b.toNat) :
    (leafBase b).toNat = b.toNat - 32 := by
  unfold leafBase
  rw [BitVec.toNat_sub, show (32#64).toNat = 32 from rfl]
  have hb := b.isLt
  omega

private theorem sampleLoaded (p : Preset) (b : Val) (hlo : 0x4000 ≤ b.toNat) (hhi : b.toNat < 2^39) :
    loaded p b (sampleMemory p b) := by
  have hh := baseLeaf hlo
  have hl : (leafBase b).toNat + imageLeaf.size ≤ 2 ^ 47 := by
    rw [hh, show imageLeaf.size = 31 from rfl]
    omega
  have hf : b.toNat + (linkedBytes p).size ≤ 2 ^ 64 := by rw [linkedSize]; omega
  refine ⟨?_, ?_⟩
  · rw [sampleMemory]
    exact prependLoaded _ (by rw [linkedSize]; omega)
  · have hw := prependLoaded (sampleData p) hl
    refine ⟨hw.1, fun i => ⟨(hw.2 i).1, ?_⟩⟩
    rw [sampleMemory, prependOutside hf]
    · exact (hw.2 i).2
    · intro h
      have hp := (relativeRange hf h).1
      have hi : i.val < 31 := i.isLt
      have haddr : (leafBase b + addr i.val).toNat = (leafBase b).toNat + i.val := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr, hh] at hp
      omega

private theorem sampleReadHigh {p : Preset} {b q : Val}
    (hlo : 0x4000 ≤ b.toNat) (hhi : b.toNat < 2 ^ 39) (hq : 2 ^ 40 ≤ q.toNat) :
    (sampleMemory p b).read q = (sampleData p).read q := by
  have hb : b.toNat + (linkedBytes p).size ≤ 2^64 := by rw [linkedSize]; omega
  have hl : (leafBase b).toNat + imageLeaf.size ≤ 2 ^ 64 := by
    rw [baseLeaf hlo, show imageLeaf.size = 31 from rfl]
    omega
  rw [sampleMemory, prependOutside hb, prependOutside hl]
  · intro h
    have ht := (relativeRange hl h).2
    rw [baseLeaf hlo, show imageLeaf.size = 31 from rfl] at ht
    omega
  · intro h
    have ht := (relativeRange hb h).2
    rw [linkedSize] at ht
    omega

private theorem sampleWord {p : Preset} {b : Val} {location : Nat}
    (hlo : 0x4000 ≤ b.toNat) (hhi : b.toNat < 2 ^ 39)
    (hm : 2 ^ 40 ≤ location) (hf : Fits location 8) :
    u64At (sampleMemory p b).read location = u64At (sampleData p).read location := by
  apply AllZero.readLE_agree
  intro i hi
  have hi₆₄ : location + i < 2 ^ 64 := by unfold Fits at hf; omega
  apply sampleReadHigh hlo hhi
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi₆₄]
  omega

private theorem sampleEntry (p : Preset) (b : Val) (hlo : 0x4000 ≤ b.toNat) (hhi : b.toNat < 2^39) :
    Entry (sampleMemory p b).read (sampleArgs p) := by
  have hbase : headerOffset (sampleMemory p b).read (sampleArgs p) = stateFixed p := by
    unfold headerOffset
    rw [sampleWord hlo hhi (by cases p <;> decide) (by unfold Fits; cases p <;> decide)]
    cases p <;> decide
  have hd : headerBase (sampleMemory p b).read (sampleArgs p) = stateStart + stateFixed p := by
    change stateStart + headerOffset (sampleMemory p b).read (sampleArgs p) = _
    rw [hbase]
  have hword₀ := sampleWord (p := p) (location := stateStart) hlo hhi (by decide) (by unfold Fits; decide)
  have hword₁ := sampleWord (p := p) (location := stateStart + headerPart p + 8) hlo hhi
    (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have hword₂ := sampleWord (p := p) (location := stateStart + stateFixed p) hlo hhi
    (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have hword₃ := sampleWord (p := p) (location := stateStart + stateFixed p + 0x1c0) hlo hhi
    (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have hword₄ := sampleWord (p := p) (location := stateStart + stateFixed p + 0x1c8) hlo hhi
    (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  refine ⟨by change stateStart % 8 = 0; decide, by change outStart % 8 = 0; decide,
    by unfold Fits; cases p <;> decide, by change outStart + 8 ≤ 2^64; decide,
    by unfold Apart; cases p <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u64At (sampleMemory p b).read stateStart ≤ _
    rw [hword₀]
    cases p <;> decide
  · change stateFixed p ≤ headerOffset (sampleMemory p b).read (sampleArgs p)
    exact hbase ▸ Nat.le_refl _
  · rw [hbase]
    cases p <;> decide
  · change u64At (sampleMemory p b).read (stateStart + headerPart p + 8) = 1
    rw [hword₁]
    cases p <;> decide
  · change headerOffset (sampleMemory p b).read (sampleArgs p) +
      u64At (sampleMemory p b).read (headerBase (sampleMemory p b).read (sampleArgs p)) ≤
      u64At (sampleMemory p b).read stateStart
    rw [hbase, hd, hword₀, hword₂]
    cases p <;> decide
  · unfold extraOffset
    rw [hd, hword₃]
    cases p <;> decide
  · unfold extraOffset
    rw [hd, hword₃]
    cases p <;> decide
  · unfold extraCount
    rw [hd, hword₄]
    cases p <;> decide
  · unfold extraOffset extraCount
    rw [hd, hword₂, hword₃, hword₄]
    cases p <;> decide

private def sampleEnv (p : Preset) (b : Val) : Env where
  base := b
  textSize := 225
  fetch := fetch p b
  loaded := loaded p b
  valid := True
  calleeName := fun q => if q = leafBase b then "lantern_all_zero" else ""
  cpu := {
    regs := ((({} : Regs).set .rsp (addr stackStart)).set .rdi (addr stateStart)).set .rsi (addr outStart)
    rip := b
    flags := {}
    mem := sampleMemory p b
    ms := none
  }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 136
  entryOffset := 0

private theorem sampleStack {p : Preset} {b q : Val} (h : stack (sampleEnv p b) q) :
    stackStart - 128 ≤ q.toNat ∧ q.toNat < stackStart + 8 := by
  unfold stack stackLow at h
  have hsp : (sampleEnv p b).cpu.regs.get .rsp = addr stackStart := rfl
  have hb : (sampleEnv p b).bound = 136 := rfl
  rw [hsp, hb, show addr stackStart + 8 - addr 136 = addr (stackStart - 128) by decide] at h
  have hr := relativeRange (n := 136) (q := q) (base := addr (stackStart - 128))
    (by decide) h
  exact hr

private theorem sampleAdmit (p : Preset) (b : Val) (hlo : 0x4000 ≤ b.toNat) (hhi : b.toNat < 2^39) :
    Admit (sampleEnv p b) (sampleMemory p b).read (sampleArgs p) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [sampleEnv], fun _ _ => ⟨trivial, trivial⟩⟩, ?_, ?_⟩
  · refine ⟨trivial, sampleLoaded p b hlo hhi, rfl, by change b = b + 0#64; simp,
      fun _ => rfl, by change 2 ≤ 6; decide, ?_, ?_, rfl,
      by change stackStart % 16 = 8; decide,
      by change 136 ≤ stackStart + 8 ∧ stackStart + 8 ≤ 2^64; decide, ?_, ?_, ?_,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
    · intro x hx
      change x ∈ ([stateStart, outStart] : List Nat) at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · intro i hi
      change i < 2 at hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 => omega
    · change canonical ((sampleMemory p b).readSize .q (addr stackStart)) = true
      rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits; decide)]
      rw [sampleWord hlo hhi (by decide) (by unfold Fits; decide)]
      cases p <;> decide
    · intro q hst
      have hs := sampleStack hst
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        change (q - b).toNat < 225 at hc
        have hc' := (relativeRange (by omega) hc).2
        unfold stackStart at hs
        omega
      · intro r
        change stateStart ≤ q.toNat ∧ q.toNat < stateStart + (stateFixed p + headerFixed) at r
        cases p <;> simp only [stateFixed, headerPart, headerFixed, stateStart] at r <;> unfold stackStart at hs <;> omega
      · intro w
        change outStart ≤ q.toNat ∧ q.toNat < outStart + 8 at w
        unfold stackStart at hs
        unfold outStart at w
        omega
    · intro q w c
      change outStart ≤ q.toNat ∧ q.toNat < outStart + 8 at w
      change (q - b).toNat < 225 at c
      have hc := (relativeRange (by omega) c).2
      unfold outStart at w
      omega
  · intro q hc
    have hw : (leafBase b).toNat + 31 ≤ 2 ^ 64 := by rw [baseLeaf hlo]; omega
    have hc' := (relativeRange hw hc).2
    rw [baseLeaf hlo] at hc'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs := sampleStack h
      unfold stackStart at hs
      omega
    · change outStart ≤ q.toNat ∧ q.toNat < outStart + 8 at h
      unfold outStart at h
      omega

/-- Every placement accepted by the x86-64 artifact matrix admits a concrete call.
The artifact certificate checks the exact virtual addresses against this range. -/
theorem placementWitness (p : Preset) (b : Val) (hlo : 0x4000 ≤ b.toNat) (hhi : b.toNat < 2^39) :
    ∃ e m a f run, e.base = b ∧ a.preset = p ∧ Entry m a ∧ Admit e m a ∧ Exec e f run := by
  have he := sampleEntry p b hlo hhi
  have ha := sampleAdmit p b hlo hhi
  obtain ⟨f, trace, hr, hc, _⟩ := execution he ha
  exact ⟨sampleEnv p b, _, sampleArgs p, f, project (sampleEnv p b) f trace, rfl, rfl,
    he, ha, trace, hr, hc, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, he, ha, _⟩ := placementWitness .mainnet 0x4e6920#64 (by decide) (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

namespace Lantern.X86_64.lantern_is_merge_transition_complete

abbrev machine := Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.stepBound

theorem equal : Lantern.Reference.IsMergeTransitionComplete.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.equal
theorem publicTrace : Lantern.Reference.IsMergeTransitionComplete.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.IsMergeTransitionComplete.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.nonVacuity

theorem controlTrace :
    ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
      (a : Lantern.Reference.IsMergeTransitionComplete.Args) (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
      Lantern.Reference.IsMergeTransitionComplete.spec.entry m₁ a → Lantern.Reference.IsMergeTransitionComplete.spec.entry m₂ a →
      machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
      (∀ p, Lantern.Reference.IsMergeTransitionComplete.spec.readable m₁ a p → ¬Lantern.Reference.IsMergeTransitionComplete.spec.secret m₁ a p → m₁ p = m₂ p) →
      Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.controlExecution e₁ f₁ pcs₁ → Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  fun _ _ _ _ _ _ _ _ _ => Lantern.Proofs.X86_64.lantern_is_merge_transition_complete.controlTrace

end Lantern.X86_64.lantern_is_merge_transition_complete
