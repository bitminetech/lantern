import LanternProofs.ARM64.lantern_zero_deltas.Prefix

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private inductive Case | ok | short | invalid
  deriving DecidableEq

private def extent (t : Case) : Nat := if t = .short then 8 else 32
private def n (t : Case) : Nat := if t = .invalid then 2^40 + 1 else 1
private def wBase : BitVec 64 := 0x1000#64
private def wCallee : BitVec 64 := 0x2000#64
private def wSP : BitVec 64 := 0x400000#64
private def wArgs (t : Case) : Args := ⟨0x3000, 0x4000, extent t⟩
private def wWords : Array (BitVec 32) := linkedWords (callImm wBase wCallee)
private def wProg : Program := Program.ofWords wBase wWords.toList
private def wLeaf : Program := Program.ofWords wCallee calleeWords.toList

private def byte (v i : Nat) : BitVec 8 := BitVec.ofNat 8 (v >>> (8 * i))

private def wMem (t : Case) : Arm64.Memory :=
  { cells := fun p =>
      if Within (wSP.toNat - 32) 32 p then some (some Perm.rw, 0#8)
      else if Within 0x3000 8 p then some (some Perm.rw, byte (n t) (p.toNat - 0x3000))
      else if Within 0x4000 (extent t) p then some (some Perm.rw, byte (extent t) (p.toNat - 0x4000))
      else if Within wCallee.toNat (4 * calleeWords.size) p then (mkCodeMem wCallee wLeaf).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState (t : Case) : State :=
  let s : State := default
  let s := s.writeReg64 (r 0) 0x3000
  let s := s.writeReg64 (r 1) 0x4000
  let s := s.writeReg64 (r 30) 0x5000
  let s := s.writeReg64 .sp wSP
  { s with pc := wBase, mem := wMem t, status := .Running }

private def wEnv (t : Case) : Env :=
  ⟨wState t, wProg, wBase, 92, (fun p => if p = wCallee then "lantern_zero" else ""), mkEvent, 32, 0⟩

private theorem extent_le (t : Case) : extent t ≤ 32 := by cases t <;> decide

private theorem nonDataCell (t : Case) (p : Lantern.Reference.Address) (h₀ : p.toNat < 0x3000) :
    (wMem t).cells p =
      if Within wCallee.toNat (4 * calleeWords.size) p then (mkCodeMem wCallee wLeaf).cells p
      else (mkCodeMem wBase wProg).cells p := by
  have hs : ¬Within (wSP.toNat - 32) 32 p := by unfold Within; have : wSP.toNat = 0x400000 := rfl; omega
  have hc : ¬Within 0x3000 8 p := by unfold Within; omega
  have hl : ¬Within 0x4000 (extent t) p := by unfold Within; omega
  simp only [wMem, ite_eq_right hs, ite_eq_right hc, ite_eq_right hl]

private theorem loaded_of_cells (p : Program) (mem mem' : Arm64.Memory)
    (h : p.CodeLoaded mem) (hc : ∀ i < p.code.length, mem'.cells (p.base + addr i) = mem.cells (p.base + addr i)) :
    p.CodeLoaded mem' := by
  unfold Program.CodeLoaded at *
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hs := h.2.2 i hi
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc i hi] using hs

private theorem displacedNat (base : BitVec 64) (i : Nat) (h : base.toNat + i < 2 ^ 64) :
    (base + addr i).toNat = base.toNat + i := by
  rw [BitVec.toNat_add, show (addr i).toNat = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]

private theorem callerLoaded (t : Case) : wProg.CodeLoaded (wMem t) := by
  apply loaded_of_cells _ _ _ (mkCodeMem_codeLoaded wBase wWords (by decide) (by decide))
  intro i hi
  have hlen : wProg.code.length = 92 := by decide
  change i < wProg.code.length at hi
  change (wMem t).cells (wProg.base + addr i) = (mkCodeMem wBase wProg).cells (wProg.base + addr i)
  rw [hlen] at hi
  have hp : (wProg.base + addr i).toNat = 0x1000 + i := by
    apply displacedNat _ _
    change 0x1000 + i < _
    omega
  have hn : ¬Within wCallee.toNat (4 * calleeWords.size) (wProg.base + addr i) := by
    unfold Within
    rw [hp]
    change ¬(0x2000 ≤ 0x1000 + i ∧ _)
    omega
  rw [nonDataCell t _ (by rw [hp]; omega), ite_eq_right hn]

private theorem leafLoaded (t : Case) : wLeaf.CodeLoaded (wMem t) := by
  apply loaded_of_cells _ _ _ (mkCodeMem_codeLoaded wCallee calleeWords (by decide) (by decide))
  intro i hi
  have hlen : wLeaf.code.length = 4 * calleeWords.size := by
    rw [wLeaf, ofWords_code_length, Array.length_toList]
  have hh : 4 * calleeWords.size < 0x1000 := by decide
  change i < wLeaf.code.length at hi
  change (wMem t).cells (wLeaf.base + addr i) = (mkCodeMem wCallee wLeaf).cells (wLeaf.base + addr i)
  rw [hlen] at hi
  have hp : (wLeaf.base + addr i).toNat = 0x2000 + i := by
    apply displacedNat _ _
    change 0x2000 + i < _
    omega
  have hn : Within wCallee.toNat (4 * calleeWords.size) (wLeaf.base + addr i) := by
    unfold Within
    rw [hp]
    change 0x2000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x2000 + _
    omega
  rw [nonDataCell t _ (by rw [hp]; omega), ite_eq_left hn]

private theorem rwAccess (mem : Arm64.Memory) (p : Lantern.Reference.Address) (v : BitVec 8)
    (h : mem.cells p = some (some Perm.rw, v)) :
    mem.canRead p 1 = true ∧ mem.canWrite p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  decide

private theorem wStack (t : Case) (p : Lantern.Reference.Address) :
    stack (wEnv t) p ↔ Within (wSP.toNat - 32) 32 p := by
  change (0x400000 - 32 ≤ p.toNat ∧ p.toNat < 0x400000) ↔
    (0x400000 - 32 ≤ p.toNat ∧ p.toNat < 0x400000 - 32 + 32)
  omega

private theorem stackAccess (t : Case) (p : Lantern.Reference.Address)
    (hp : Within (wSP.toNat - 32) 32 p) :
    (wMem t).canRead p 1 = true ∧ (wMem t).canWrite p 1 = true := by
  apply rwAccess _ _ 0
  simp only [wMem, ite_eq_left hp]
  rfl

private theorem countAccess (t : Case) (p : Lantern.Reference.Address) (hp : Within 0x3000 8 p) :
    (wMem t).canRead p 1 = true := by
  have hs : ¬Within (wSP.toNat - 32) 32 p := by
    change ¬(0x400000 - 32 ≤ p.toNat ∧ p.toNat < 0x400000 - 32 + 32)
    unfold Within at hp
    omega
  exact (rwAccess _ _ (byte (n t) (p.toNat - 0x3000))
    (by simp only [wMem, ite_eq_right hs, ite_eq_left hp])).1

private theorem listAccess (t : Case) (p : Lantern.Reference.Address) (hp : Within 0x4000 (extent t) p) :
    (wMem t).canRead p 1 = true ∧ (wMem t).canWrite p 1 = true := by
  have h := extent_le t
  have hs : ¬Within (wSP.toNat - 32) 32 p := by
    change ¬(0x400000 - 32 ≤ p.toNat ∧ p.toNat < 0x400000 - 32 + 32)
    unfold Within at hp
    omega
  have hc : ¬Within 0x3000 8 p := by unfold Within at *; omega
  exact rwAccess _ _ (byte (extent t) (p.toNat - 0x4000))
    (by simp only [wMem, ite_eq_right hs, ite_eq_right hc, ite_eq_left hp])

private theorem matchWitness (t : Case) : Match (wEnv t) wCallee := by
  refine ⟨rfl, rfl, rfl, by change wBase + 64#64 + ((callImm wBase wCallee).signExtend 64 <<< 2) = wCallee; decide, rfl, leafLoaded t, ?_, ?_, rfl⟩
  · intro p hp
    change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 4 * calleeWords.size at hp
    change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 92)
    omega
  · intro p hp
    have h : 4 * calleeWords.size < 0x1000 := by decide
    have hr : p.toNat < 0x3000 := by
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 4 * calleeWords.size at hp
      omega
    change (wMem t).canWrite p 1 = false
    unfold Arm64.Memory.canWrite Arm64.Memory.allPerm Arm64.Memory.perm
    rw [nonDataCell t p hr, ite_eq_left hp]
    have hp' : wCallee.toNat ≤ p.toNat ∧ p.toNat < wCallee.toNat + wLeaf.code.length := by
      have hl : wLeaf.code.length = 4 * calleeWords.size := by
        rw [wLeaf, ofWords_code_length, Array.length_toList]
      rw [hl]
      exact hp
    simp [mkCodeMem, hp', Perm.rx, Perm.rwx]

private theorem entryWitness (t : Case) : Entry (wMem t).read8 (wArgs t) := by
  constructor
  all_goals try unfold Fits
  all_goals try unfold Apart
  all_goals cases t <;> decide

private theorem admittedWitness (t : Case) : Admitted (wEnv t) (wMem t).read8 (wArgs t) := by
  refine ⟨callerLoaded t, by change 0x1000 + 92 ≤ 2^64; decide, rfl, rfl, (fun _ => rfl),
    by change 2 ≤ 8; decide, ?_, ?_, by change 0x400000 % 16 = 0; decide, rfl,
    by change 32 ≤ 0x400000; decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : (argsList (wArgs t)).length = 2 := rfl
    rw [h] at hi
    interval_cases i <;> rfl
  · intro x hx
    change x ∈ [0x3000, 0x4000] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro p hp
    have h := extent_le t
    have hs : 0x400000 - 32 ≤ p.toNat := hp.1
    change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 92) ∧
      ¬((0x3000 ≤ p.toNat ∧ p.toNat < 0x3000 + 8) ∨
        (0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + 8)) ∧
      ¬(0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + extent t)
    omega
  · intro p hp
    change 0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + extent t at hp
    change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 92)
    omega
  · intro p hp
    exact stackAccess t p ((wStack t p).mp hp)
  · intro p hp
    rcases hp with h | h
    · exact countAccess t p h
    · have he : 8 ≤ extent t := by cases t <;> decide
      have hh : Within 0x4000 (extent t) p := by change Within 0x4000 8 p at h; unfold Within at *; omega
      exact (listAccess t p hh).1
  · exact listAccess t

theorem witnessPaths :
    ∀ s, s = 0 ∨ s = 1 ∨ s = 70 →
      ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = s := by
  have hw (t : Case) (s : Nat) (h : expectedStatus (wMem t).read8 (wArgs t) = s) :
      ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = s :=
    ⟨wEnv t, (wMem t).read8, wArgs t, entryWitness t, ⟨⟨wCallee, matchWitness t⟩, admittedWitness t⟩, h⟩
  intro s h
  rcases h with rfl | rfl | rfl
  · exact hw .ok 0 (by decide)
  · exact hw .short 1 (by decide)
  · exact hw .invalid 70 (by decide)

end Lantern.Proofs.ARM64.lantern_zero_deltas
