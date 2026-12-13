import LanternProofs.ARM64.lantern_is_merge_transition_complete.Equal

/-! An admissible execution at each linked ARM64 address and exact intervening bytes. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

private abbrev stateStart : Nat := 0x10000000000
private abbrev outStart : Nat := 0x10000800000
private abbrev stackStart : Nat := 0x10000900000
private abbrev returnTo : Nat := 0x10000a00000

private def sampleArgs (p : Preset) : Args := ⟨p, stateStart, outStart, stateFixed p+headerFixed⟩

private def sampleData (p : Preset) : Arm64.Memory :=
  let m := Arm64.Memory.empty.write64 (addr (stateStart + headerPart p)) (addr (stateFixed p))
  let m := m.write64 (addr (stateStart + headerPart p + 8)) 1#64
  let m := m.write64 (addr stateStart) (addr (stateFixed p + headerFixed))
  let m := m.write64 (addr (stateStart + stateFixed p)) (addr headerFixed)
  m.write64 (addr (stateStart + stateFixed p + 0x1c0)) (addr headerFixed)

private def sampleMem (p : Preset) (pr : Program) : Arm64.Memory :=
  Arm64.Memory.ofFn
    (fun q => if (q-pr.base).toNat < pr.code.length then pr.code[(q-pr.base).toNat]! else (sampleData p).read8 q)
    (fun q => some (if (q-pr.base).toNat < pr.code.length then Perm.rx else Perm.rw))

private def sampleEnv (p : Preset) (b : Lantern.Reference.Address) (gap : Fin 3 → BitVec 32) : Env :=
  let pr := assembly p b gap
  let s : State := { sp := addr stackStart, pc := b+64#64, mem := sampleMem p pr }
  { state := ((s.writeReg64 (.gpr 0#5) (addr stateStart)).writeReg64 (.gpr 1#5) (addr outStart)).writeReg64
        (.gpr 30#5) (addr returnTo)
    prog := pr
    base := b
    textBytes := pr.code.length
    calleeName := fun _ => "lantern_all_zero"
    mkEvent := lantern_all_zero.event
    stackBytes := 128
    entryOffset := 64 }

private theorem imageSize (p : Preset) (b : Lantern.Reference.Address) (gap : Fin 3 → BitVec 32) :
    (assembly p b gap).code.length = if p = .mainnet then 296 else 288 := by
  unfold assembly
  rw [ofWords_code_length, List.length_append, List.length_append, List.length_ofFn]
  cases p <;> decide

private theorem offsetIndex (base : Lantern.Reference.Address) {i : Nat} (hi : i < 2^64) :
    (base + addr i - base).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

private theorem sampleCode (p : Preset) (pr : Program) (hf : pr.base.toNat+pr.code.length ≤ 2^64)
    (ha : pr.base.toNat % 4 = 0) :
    pr.CodeLoaded (sampleMem p pr) := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨ha, hf, ?_⟩
  intro i hi
  have ho := offsetIndex pr.base (show i < 2^64 by omega)
  simp only [sampleMem, Arm64.Memory.ofFn, Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
    ho, hi, ite_true, getElem!_pos]
  exact ⟨True.intro, rfl, rfl⟩

private theorem distinctImage {pr : Program} {q : Lantern.Reference.Address}
    (hf : pr.base.toNat+pr.code.length < 2^40) (hq : 2^40 ≤ q.toNat) :
    ¬ (q-pr.base).toNat < pr.code.length := by
  have h : pr.base.toNat ≤ q.toNat := by omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]
  omega

private theorem sampleWord (p : Preset) (pr : Program) (hf : pr.base.toNat+pr.code.length < 2^40)
    (pos : Nat) (hp : 2^40 ≤ pos) (ht : Fits pos 8) :
    u64At (sampleMem p pr).read8 pos = u64At (sampleData p).read8 pos := by
  apply AllZero.readLE_agree
  intro j hj
  have hfit : pos+j < 2^64 := by unfold Fits at ht; omega
  have hq : 2^40 ≤ (addr (pos+j)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
    omega
  simp only [sampleMem, Arm64.Memory.ofFn, Arm64.Memory.read8, distinctImage hf hq, ite_false]

private theorem sampleEntry (p : Preset) (pr : Program) (hf : pr.base.toNat+pr.code.length < 2^40) :
    Entry (sampleMem p pr).read8 (sampleArgs p) := by
  have hbase : headerOffset (sampleMem p pr).read8 (sampleArgs p) = stateFixed p := by
    unfold headerOffset
    rw [sampleWord _ _ hf _ (by cases p <;> decide) (by unfold Fits; cases p <;> decide)]
    cases p <;> decide
  have hd : headerBase (sampleMem p pr).read8 (sampleArgs p) = stateStart+stateFixed p := by
    change stateStart + headerOffset (sampleMem p pr).read8 (sampleArgs p) = _
    rw [hbase]
  have hword₀ := sampleWord p pr hf stateStart (by decide) (by unfold Fits; decide)
  have hword₁ := sampleWord p pr hf (stateStart+headerPart p+8) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have hword₂ := sampleWord p pr hf (stateStart+stateFixed p) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have hword₃ := sampleWord p pr hf (stateStart+stateFixed p+0x1c0) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have hword₄ := sampleWord p pr hf (stateStart+stateFixed p+0x1c8) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  refine ⟨by change stateStart % 8 = 0; decide, by change outStart % 8 = 0; decide,
    by unfold Fits; cases p <;> decide, by change outStart + 8 ≤ 2^64; decide, by unfold Apart; cases p <;> decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u64At (sampleMem p pr).read8 stateStart ≤ _
    rw [hword₀]
    cases p <;> decide
  · change stateFixed p ≤ headerOffset (sampleMem p pr).read8 (sampleArgs p)
    exact hbase ▸ Nat.le_refl _
  · rw [hbase]; cases p <;> decide
  · change u64At (sampleMem p pr).read8 (stateStart+headerPart p+8) = 1
    rw [hword₁]; cases p <;> decide
  · change headerOffset (sampleMem p pr).read8 (sampleArgs p) +
      u64At (sampleMem p pr).read8 (headerBase (sampleMem p pr).read8 (sampleArgs p)) ≤ _
    rw [hbase, hd]
    change _ ≤ u64At (sampleMem p pr).read8 stateStart
    rw [hword₀, hword₂]; cases p <;> decide
  · unfold extraOffset; rw [hd, hword₃]; cases p <;> decide
  · unfold extraOffset; rw [hd, hword₃]; cases p <;> decide
  · unfold extraCount; rw [hd, hword₄]; cases p <;> decide
  · unfold extraOffset extraCount; rw [hd, hword₂, hword₃, hword₄]; cases p <;> decide

private theorem memRead (p : Preset) (pr : Program) (q : Lantern.Reference.Address) :
    (sampleMem p pr).canRead q 1 = true := by
  by_cases h : (q-pr.base).toNat < pr.code.length <;>
    simp only [sampleMem, Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h, ite_true, ite_false] <;> rfl

private theorem memWrite (p : Preset) (pr : Program) (q : Lantern.Reference.Address)
    (hf : pr.base.toNat+pr.code.length < 2^40) (hq : 2^40 ≤ q.toNat) :
    (sampleMem p pr).canWrite q 1 = true := by
  simp only [sampleMem, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.ofFn, Arm64.Memory.perm,
    distinctImage hf hq, ite_false]
  rfl

theorem placementWitness (p : Preset) (b : Lantern.Reference.Address) (gap : Fin 3 → BitVec 32)
    (hal : b.toNat % 4 = 0) (hhi : b.toNat < 2^39) :
    ∃ f ev, let e := sampleEnv p b gap
      let m := e.state.mem.read8
      let a := sampleArgs p
      Entry m a ∧ Admit e m a ∧ Executed e m a f ev := by
  let e := sampleEnv p b gap
  let pr := assembly p b gap
  let m := e.state.mem.read8
  let a := sampleArgs p
  have hlo : pr.base.toNat + pr.code.length < 2^40 := by
    change b.toNat + (assembly p b gap).code.length < 2^40
    rw [imageSize]
    cases p <;> simp <;> omega
  have hf : pr.base.toNat + pr.code.length ≤ 2^64 := by omega
  have he : Entry m a := sampleEntry p pr hlo
  have hmatching : Match a.preset e := ⟨rfl, rfl, rfl, ⟨gap, rfl⟩⟩
  have ha : Admit e m a := by
    refine ⟨hmatching, rfl, ?_⟩
    refine ⟨sampleCode p pr hf hal, hf, rfl, rfl, fun _ => rfl, by change 2 ≤ 8; decide, ?_, ?_,
      by change stackStart % 16 = 0; decide, rfl, by change 128 ≤ stackStart; decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      change i < 2 at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    · intro v hv
      change v ∈ [stateStart, outStart] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide
    · intro q hq
      change stackStart-128 ≤ q.toNat ∧ q.toNat < stackStart at hq
      change ¬(b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + pr.code.length) ∧
        ¬(stateStart ≤ q.toNat ∧ q.toNat < stateStart + (stateFixed p+headerFixed)) ∧
        ¬(outStart ≤ q.toNat ∧ q.toNat < outStart+8)
      change b.toNat + pr.code.length < 2^40 at hlo
      have hsz : stateFixed p+headerFixed ≤ 0x800000 := by cases p <;> decide
      simp only [stateStart, outStart, stackStart] at hq ⊢
      exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    · intro q hq
      change outStart ≤ q.toNat ∧ q.toNat < outStart+8 at hq
      change ¬(b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + pr.code.length)
      change b.toNat + pr.code.length < 2^40 at hlo
      simp only [outStart] at hq
      omega
    · intro q hq
      change stackStart-128 ≤ q.toNat ∧ q.toNat < stackStart at hq
      exact ⟨memRead p pr _, memWrite p pr _ hlo (by simp only [stackStart] at hq; omega)⟩
    · intro q _
      exact memRead p pr q
    · intro q hq
      change outStart ≤ q.toNat ∧ q.toNat < outStart+8 at hq
      exact ⟨memRead p pr _, memWrite p pr _ hlo (by simp only [outStart] at hq; omega)⟩
  obtain ⟨f, ev, h⟩ := execution he ha
  exact ⟨f, ev, he, ha, h⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨_, _, he, ha, _⟩ := placementWitness .mainnet 0x4a1580#64
    (fun i => (#[0xd503201f#32, 0xd503201f#32, 0xd503201f#32])[i.val]!) (by decide) (by decide)
  exact ⟨_, _, _, he, ha⟩

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

namespace Lantern.ARM64.lantern_is_merge_transition_complete

abbrev machine := Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.stepBound

theorem equal : Lantern.Reference.IsMergeTransitionComplete.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.equal
theorem publicTrace : Lantern.Reference.IsMergeTransitionComplete.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.IsMergeTransitionComplete.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_is_merge_transition_complete.controlTrace

end Lantern.ARM64.lantern_is_merge_transition_complete
