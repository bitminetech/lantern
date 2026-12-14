import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Equal

/-! Sail RAM at the exact uniformly translated linked ELF placement. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private abbrev stateStart : Nat := 0x90000000
private abbrev outStart : Nat := 0x90800000
private abbrev frameStart : Nat := 0x90900000
private abbrev returnTo : Addr := 0x90a00000#64

private def sampleArgs (p : Preset) : Args := ⟨p, stateStart, outStart, stateFixed p+headerFixed⟩

private def dataMem (p : Preset) : Memory :=
  let m := store64Mem (fun _ => 0#8) (addr (stateStart+headerPart p)) (addr (stateFixed p))
  let m := store64Mem m (addr (stateStart+headerPart p+8)) 1#64
  let m := store64Mem m (addr stateStart) (addr (stateFixed p+headerFixed))
  let m := store64Mem m (addr (stateStart+stateFixed p)) (addr headerFixed)
  store64Mem m (addr (stateStart+stateFixed p+0x1c0)) (addr headerFixed)

private def sampleMem (p : Preset) (b : Addr) (gap : Fin 12 → BitVec 8) (tail : Fin 2 → BitVec 8) (q : Addr) :
    BitVec 8 :=
  let n := (q-leafBase b).toNat
  if n < 52 then Lantern.Proofs.RISCV64.lantern_all_zero.linkedByte n
  else if h : n < 64 then gap ⟨n-52, by omega⟩
  else if n < 64+(linkedBytes p).size then linkedByte p (n-64)
  else if h : n < 66+(linkedBytes p).size then tail ⟨n-64-(linkedBytes p).size, by omega⟩
  else dataMem p q

private def fillRam (m : Memory) : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => ∅
  | n+1 => (fillRam m n).insert (0x80000000+n) (m (addr (0x80000000+n)))

private theorem fillRamGet (m : Memory) (n q : Nat) (hlo : 0x80000000 ≤ q) (hhi : q < 0x80000000+n) :
    (fillRam m n).get? q = some (m (addr q)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fillRam]
    change ((fillRam m n).insert (0x80000000+n) (m (addr (0x80000000+n))))[q]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    by_cases hq : 0x80000000+n = q
    · simp [hq]
    · have hn : (0x80000000+n == q) = false :=
        Bool.eq_false_iff.mpr (fun h => hq (beq_iff_eq.mp h))
      simp only [hn, Bool.false_eq_true, ite_false]
      exact ih (by omega)

attribute [irreducible] fillRam

private def sampleCPU (p : Preset) (b : Addr) (gap : Fin 12 → BitVec 8) (tail : Fin 2 → BitVec 8) : CPU :=
  { pc := b
    regs := fun r =>
      if r = 1#5 then returnTo
      else if r = 2#5 then addr (frameStart+128)
      else if r = 10#5 then addr stateStart
      else if r = 11#5 then addr outStart
      else 0#64
    mem := sampleMem p b gap tail }

@[irreducible] private def sampleSail (s : CPU) : SailMachine :=
  scalarStateInit s.pc s.reg (fillRam s.mem 0x80000000)

private theorem sampleView (s : CPU) : StateAgrees ramWindowPred (sampleSail s) s := by
  rw [sampleSail]
  refine ⟨scalarStateInit_regsAgree _ _, ?_⟩
  intro q hq
  have h : RAMWindow q 1 := of_decide_eq_true hq
  change (fillRam s.mem 0x80000000).get? q.toNat = some (s.mem q)
  simpa only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    fillRamGet s.mem 0x80000000 q.toNat h.1 (by have := h.2; omega)

private theorem sampleBoard (s : CPU) : ScalarBoard (sampleSail s) := by
  rw [sampleSail]
  exact scalarStateInit_board _ _ _

private theorem offsetIndex (p : Preset) (b : Addr) (hlo : 64 ≤ b.toNat)
    (hp : b.toNat + (linkedBytes p).size + 2 < stateStart) (q : Addr) (hq : stateStart ≤ q.toNat) :
    66+(linkedBytes p).size ≤ (q-leafBase b).toNat := by
  have hs : (leafBase b).toNat = b.toNat-64 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlo)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

private theorem sampleWord (p : Preset) (b : Addr) (gap : Fin 12 → BitVec 8) (tail : Fin 2 → BitVec 8)
    (hb : 64 ≤ b.toNat) (hp : b.toNat+(linkedBytes p).size+2 < stateStart) (pos : Nat) (hlo : stateStart ≤ pos) (hf : Fits pos 8) :
    u64At (sampleMem p b gap tail) pos = u64At (dataMem p) pos := by
  apply AllZero.readLE_agree
  intro j hj
  have hq : stateStart ≤ (addr (pos+j)).toNat := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have h := offsetIndex p b hb hp _ hq
  unfold sampleMem
  rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]

private theorem sampleEntry (p : Preset) (b : Addr) (gap : Fin 12 → BitVec 8) (tail : Fin 2 → BitVec 8)
    (hb : 64 ≤ b.toNat) (hp : b.toNat+(linkedBytes p).size+2 < stateStart) :
    Entry (sampleMem p b gap tail) (sampleArgs p) := by
  let m := sampleMem p b gap tail
  let a := sampleArgs p
  have hbase : headerOffset m a = stateFixed p := by
    change u64At m (stateStart+headerPart p) = _
    rw [sampleWord _ _ _ _ hb hp _ (by cases p <;> decide) (by unfold Fits; cases p <;> decide)]
    cases p <;> decide
  have hd : headerBase m a = stateStart+stateFixed p := by
    change stateStart+headerOffset m a = _
    rw [hbase]
  have h₀ := sampleWord p b gap tail hb hp stateStart (by decide) (by unfold Fits; decide)
  have h₁ := sampleWord p b gap tail hb hp (stateStart+headerPart p+8) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have h₂ := sampleWord p b gap tail hb hp (stateStart+stateFixed p) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have h₃ := sampleWord p b gap tail hb hp (stateStart+stateFixed p+0x1c0) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  have h₄ := sampleWord p b gap tail hb hp (stateStart+stateFixed p+0x1c8) (by cases p <;> decide) (by unfold Fits; cases p <;> decide)
  refine ⟨by change stateStart % 8 = 0; decide, by change outStart % 8 = 0; decide,
    by unfold Fits; cases p <;> decide, by change outStart+8 ≤ 2^64; decide, by unfold Apart; cases p <;> decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u64At m stateStart ≤ _
    rw [h₀]; cases p <;> decide
  · change stateFixed p ≤ headerOffset m a
    rw [hbase]
  · change headerOffset m a % 8 = 0
    rw [hbase]; cases p <;> decide
  · change u64At m (stateStart+headerPart p+8) = 1
    rw [h₁]; cases p <;> decide
  · change headerOffset m a + u64At m (headerBase m a) ≤ u64At m stateStart
    rw [hbase, hd, h₀, h₂]; cases p <;> decide
  · unfold extraOffset; rw [hd, h₃]; cases p <;> decide
  · unfold extraOffset; rw [hd, h₃]; cases p <;> decide
  · unfold extraCount; rw [hd, h₄]; cases p <;> decide
  · unfold extraOffset extraCount; rw [hd, h₂, h₃, h₄]; cases p <;> decide

theorem placementWitness (p : Preset) (b : Addr) (gap : Fin 12 → BitVec 8) (tail : Fin 2 → BitVec 8)
    (hal : b.toNat % 4 = 0) (hlo : 0x80000040 ≤ b.toNat)
    (hhi : b.toNat+(linkedBytes p).size+2 < stateStart) :
    ∃ u f, let s := sampleCPU p b gap tail
      let a := sampleArgs p
      let sm := sampleSail s
      Entry s.mem a ∧ Active b p sm s ∧ FrameEntry b s.mem a frameStart s ∧
        Completed b s.mem a frameStart sm s u f := by
  let s := sampleCPU p b gap tail
  let a := sampleArgs p
  change b.toNat + (linkedBytes p).size + 2 < 0x90000000 at hhi
  have hn : (leafBase b).toNat = b.toNat - 64 :=
    BitVec.toNat_sub_of_le (show (64#64 : Addr) ≤ b from BitVec.le_def.mpr (by change 64 ≤ b.toNat; omega))
  have hwin : RAMWindow b ((linkedBytes p).size+2) := ⟨by omega, by omega⟩
  have hleaf : RAMWindow (leafBase b) 52 := ⟨by rw [hn]; omega, by rw [hn]; omega⟩
  have hw (i : Nat) (hi : i < (linkedBytes p).size) :
      s.mem (b+addr i) = linkedByte p i := by
    have he : (b + addr i - leafBase b).toNat = 64 + i := by
      rw [BitVec.toNat_sub_of_le, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : b.toNat + i < 2^64), hn]
      · omega
      · apply BitVec.le_def.mpr
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega : b.toNat + i < 2^64), hn]
        omega
    change sampleMem p b gap tail (b+addr i) = _
    simp only [sampleMem, he, Nat.add_sub_cancel_left,
      ite_eq_right (show ¬(64 + i < 52) by omega), dite_eq_right (show ¬(64 + i < 64) by omega),
      ite_eq_left (show 64 + i < 64 + (linkedBytes p).size by omega)]
  have hl (i : Nat) (hi : i < 52) :
      s.mem (leafBase b+addr i) = Lantern.Proofs.RISCV64.lantern_all_zero.linkedByte i := by
    have he : (leafBase b + addr i - leafBase b).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change sampleMem p b gap tail (leafBase b+addr i) = _
    simp only [sampleMem, he, hi, ite_true]
  have hplaced : lantern_all_zero.Placed ramWindowPred (leafBase b) s.mem :=
    ⟨hleaf, by rw [hn]; omega, hl, fun q hq =>
      decide_eq_true ⟨by unfold Within at hq; have := hleaf.1; omega,
        by unfold Within at hq; have := hleaf.2; omega⟩⟩
  have ha : Active b p (sampleSail s) s :=
    ⟨hwin, by omega, sampleBoard s, sampleView s, hw⟩
  have he : Entry s.mem a := sampleEntry p b gap tail (by omega) hhi
  have hsize : stateFixed p+headerFixed ≤ 0x800000 := by cases p <;> decide
  have hf : FrameEntry b s.mem a frameStart s := by
    refine ⟨rfl, by decide, by decide, by unfold Fits; decide, ?_, ?_, ?_,
      by change RAMWindow (addr outStart) 8; decide, ?_, hplaced, rfl, rfl, rfl,
      by change returnTo.toNat % 2 = 0; decide⟩
    · intro q hq
      change frameStart ≤ q.toNat ∧ q.toNat < frameStart+128 at hq
      change ¬Within stateStart (stateFixed p+headerFixed) q ∧ ¬Within outStart 8 q
      unfold Within
      simp only [frameStart, stateStart, outStart] at hq ⊢
      exact ⟨by omega, by omega⟩
    · intro q hq
      change frameStart ≤ q.toNat ∧ q.toNat < frameStart+128 at hq
      change ¬Within (leafBase b).toNat 52 q ∧ ¬Within b.toNat (linkedBytes p).size q
      unfold Within
      rw [hn]
      simp only [frameStart] at hq
      exact ⟨by omega, by omega⟩
    · intro q hq
      change Within stateStart (stateFixed p+headerFixed) q at hq
      unfold Within at hq
      simp only [stateStart] at hq
      exact decide_eq_true ⟨by omega, by omega⟩
    · intro q hq
      change Within outStart 8 q at hq
      change ¬Within b.toNat (linkedBytes p).size q
      unfold Within at hq ⊢
      simp only [outStart] at hq
      omega
  obtain ⟨u, f, hr⟩ := execute he hf ha rfl
  exact ⟨u, f, he, ha, hf, hr⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let p : Preset := .mainnet
  let b : Addr := 0x80197d20#64
  let gap : Fin 12 → BitVec 8 := fun i => (#[0x13#8, 0x00#8, 0x00#8, 0x00#8, 0x13#8, 0x00#8, 0x00#8, 0x00#8, 0x13#8, 0x00#8, 0x00#8, 0x00#8])[i.val]!
  let tail : Fin 2 → BitVec 8 := fun i => (#[0x00#8, 0x00#8])[i.val]!
  let s := sampleCPU p b gap tail
  obtain ⟨_, _, he, ha, hf, _⟩ := placementWitness p b gap tail (by decide) (by decide) (by decide)
  exact ⟨⟨sampleSail s, s, b, p, frameStart⟩, s.mem, sampleArgs p, he, ⟨rfl, ha, hf, rfl⟩⟩

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

namespace Lantern.RISCV64.lantern_is_merge_transition_complete

abbrev machine := Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.stepBound

theorem equal : Lantern.Reference.IsMergeTransitionComplete.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.equal
theorem publicTrace : Lantern.Reference.IsMergeTransitionComplete.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.IsMergeTransitionComplete.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.nonVacuity

theorem controlTrace :
    ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
      (a : Lantern.Reference.IsMergeTransitionComplete.Args) (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
      Lantern.Reference.IsMergeTransitionComplete.spec.entry m₁ a → Lantern.Reference.IsMergeTransitionComplete.spec.entry m₂ a →
      machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
      (∀ p, Lantern.Reference.IsMergeTransitionComplete.spec.readable m₁ a p → ¬Lantern.Reference.IsMergeTransitionComplete.spec.secret m₁ a p → m₁ p = m₂ p) →
      Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.controlExecution e₁ f₁ pcs₁ → Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete.controlTrace

end Lantern.RISCV64.lantern_is_merge_transition_complete
