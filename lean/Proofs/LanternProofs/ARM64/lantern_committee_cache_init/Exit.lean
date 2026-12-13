import LanternProofs.ARM64.lantern_committee_cache_init.Markers

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open lantern_committee_cache_size (r mkEvent spFrame frameMem frameRestore frameAligned frameSlots frameWrite
  wordInRange readFrame canRead_of_perm_mono isSPAligned doPop popFrame returnInst liftStep BytesRelation)

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def closeEvents (e : Env) : List Event :=
  let sp := spFrame e.state
  [⟨e.base + 104, sp, [⟨false, sp, 8⟩, ⟨false, sp + 8#64, 8⟩], none⟩,
   ⟨e.base + 108, e.state.sp, [], none⟩]

theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hs : admitted e m a) (s : State)
    (pc : s.pc = e.base + 104) (sp : s.sp = spFrame e.state) (running : s.status = .Running)
    (hcode : e.prog.CodeLoaded s.mem) (value : BitVec 64)
    (hm : BytesRelation (frameMem e.state) s.mem (writable m a)) (hg : s.readReg64 (r 0) = value)
    (preserved : ∀ k, ((19 ≤ k ∧ k ≤ 28) ∨ k = 18) →
      s.readReg64 (r k) = e.state.readReg64 (r k))
    (vec : s.vregs = e.state.vregs) (fp : s.fpsr = e.state.fpsr) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (closeEvents e) ∧ Returned e f ∧
      f.readReg64 (r 30) = e.state.readReg64 (r 30) ∧ f.mem = s.mem ∧
      f.readReg64 (r 0) = value ∧ f.vregs = e.state.vregs ∧ f.fpsr = e.state.fpsr := by
  obtain ⟨hmatch, adm⟩ := hs
  let b := spFrame e.state
  obtain ⟨hf0, hf1, hstk0, hstk1⟩ := frameSlots adm.stackBytes adm.stackRoom
  have F := frameWrite adm.stackBytes adm.stackRoom
  have hslot := readFrame adm.stackBytes adm.stackRoom
  have hrd0 := canRead8_of_canRead1 e.state.mem b
    (fun i hi => (adm.stackPerm _ (hstk0 _ (wordInRange hf0 hi))).1)
  have hrd1 := canRead8_of_canRead1 e.state.mem (b + 8#64)
    (fun i hi => (adm.stackPerm _ (hstk1 _ (wordInRange hf1 hi))).1)
  have hrd0' := canRead_of_perm_mono F.perm F.lazy _ _ hrd0
  have hrd1' := canRead_of_perm_mono F.perm F.lazy _ _ hrd1
  have hrd := canRead_of_perm_mono hm.perm hm.lazy _ _ hrd0'
  have hrd' := canRead_of_perm_mono hm.perm hm.lazy _ _ hrd1'
  have hslot0 := (hm.read64 hf0 (fun q hq => (adm.stackApart q (hstk0 q hq)).2.2)).trans hslot.1
  have hslot1 := (hm.read64 hf1 (fun q hq => (adm.stackApart q (hstk1 q hq)).2.2)).trans hslot.2
  have ha : s.spAligned = true := isSPAligned s (by
    rw [sp]; exact frameAligned e.state adm.spAligned adm.stackRoom)
  let restored := (((s.writeReg64 (r 29) (e.state.readReg64 (r 29))).writeReg64 (r 30)
    (e.state.readReg64 (r 30))).writeReg64 .sp e.state.sp).advancePC
  have hpop : e.prog.evalInst popFrame s = restored := by
    rw [doPop _ _ ha (by rw [sp]; exact hrd) (by rw [sp]; exact hrd'), sp, hslot0, hslot1, frameRestore]
  let final := restored.setPC (e.state.readReg64 (r 30))
  have hret : e.prog.evalInst returnInst restored = final := rfl
  have hpc14 : restored.pc = e.base + addr (4 * 27) := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have hpopFetch := fetch hmatch hcode ⟨26, by decide⟩ pc rfl
  have hretFetch := fetch hmatch (show e.prog.CodeLoaded restored.mem from hcode) ⟨27, by decide⟩ hpc14 rfl
  have href : DWalk e.prog e.mkEvent 0 restored final [e.mkEvent returnInst restored] := by
    rw [← hret]
    exact .last running hretFetch rfl running
  refine ⟨final, ?_, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl, hg, vec, fp⟩
  · have walk := liftStep hpop running hpopFetch rfl rfl href
    have ev₁ : e.mkEvent popFrame s = (closeEvents e)[0]'(by simp [closeEvents]) := by
      rw [hmatch.2.2.2.2]
      simp [mkEvent, closeEvents, pc, sp, dataAccesses, evalAddrMode, State.readReg64]
    have ev₂ : e.mkEvent returnInst restored = (closeEvents e)[1]'(by simp [closeEvents]) := by
      rw [hmatch.2.2.2.2]
      change mkEvent returnInst restored = _
      have hsp : restored.sp = e.state.sp := rfl
      simp [mkEvent, closeEvents, hsp, hpc14, dataAccesses]
    rw [ev₁, ev₂] at walk
    exact walk
  · intro k hlo hhi
    by_cases hk : k = 29
    · subst k; rfl
    · have hk29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hn
        omega
      have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro h; have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hn
        omega
      change final.readReg64 (r k) = _
      change (((s.writeReg64 (r 29) _).writeReg64 (r 30) _).readReg64 (r k)) = _
      rw [writeReg64_readReg64_diff _ _ _ _ hk30, writeReg64_readReg64_diff _ _ _ _ hk29]
      exact preserved k (Or.inl ⟨hlo, by omega⟩)
  · change s.readReg64 (r 18) = _
    exact preserved 18 (Or.inr rfl)

end Lantern.Proofs.ARM64.lantern_committee_cache_init
