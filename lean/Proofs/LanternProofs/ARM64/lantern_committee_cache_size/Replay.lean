import LanternProofs.ARM64.lantern_committee_cache_size.Prefix

namespace Lantern.Proofs.ARM64.lantern_committee_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.CommitteeCacheSize

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def resultMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Arm64.Memory :=
  if ok m a then (frameMem e.state).write64 (addr a.size) (addr (byteSize a.preset (u64At m a.validators)))
  else frameMem e.state

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  returnAbi : Returned e final
  linkRegister : final.readReg64 (r 30) = e.state.readReg64 (r 30)
  memory : final.mem = resultMem e m a
  status : final.readReg64 (r 0) = if ok m a then 0 else 4
  vectors : final.vregs = e.state.vregs
  fpStatus : final.fpsr = e.state.fpsr

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hs : admitted e m a) (he : entry m a) (s : State)
    (pc : s.pc = e.base + 52) (sp : s.sp = spFrame e.state) (running : s.status = .Running)
    (hm : s.mem = resultMem e m a) (hg : s.readReg64 (r 0) = if ok m a then 0 else 4)
    (preserved : ∀ k, ((19 ≤ k ∧ k ≤ 28) ∨ k = 18) →
      s.readReg64 (r k) = e.state.readReg64 (r k))
    (vec : s.vregs = e.state.vregs) (fp : s.fpsr = e.state.fpsr) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (suffixEvents e) ∧ Returned e f ∧
      f.readReg64 (r 30) = e.state.readReg64 (r 30) ∧ f.mem = resultMem e m a ∧
      f.readReg64 (r 0) = (if ok m a then 0 else 4) ∧ f.vregs = e.state.vregs ∧ f.fpsr = e.state.fpsr := by
  obtain ⟨hmatch, adm⟩ := hs
  let b := spFrame e.state
  obtain ⟨hf0, hf1, hstk0, hstk1⟩ := frameSlots adm.stackBytes adm.stackRoom
  have F := frameWrite adm.stackBytes adm.stackRoom
  have frLoaded := F.load hmatch adm.placed (fun q hq => (adm.stackApart q hq).1) adm.loaded
  have hslot := readFrame adm.stackBytes adm.stackRoom
  have hrd0 := canRead8_of_canRead1 e.state.mem b
    (fun i hi => (adm.stackPerm _ (hstk0 _ (wordInRange hf0 hi))).1)
  have hrd1 := canRead8_of_canRead1 e.state.mem (b + 8#64)
    (fun i hi => (adm.stackPerm _ (hstk1 _ (wordInRange hf1 hi))).1)
  have hrd0' := canRead_of_perm_mono F.perm F.lazy _ _ hrd0
  have hrd1' := canRead_of_perm_mono F.perm F.lazy _ _ hrd1
  have hprops : e.prog.CodeLoaded s.mem ∧ s.mem.canRead b 8 = true ∧ s.mem.canRead (b + 8#64) 8 = true ∧
      s.mem.read64 b = e.state.readReg64 (r 29) ∧ s.mem.read64 (b + 8#64) = e.state.readReg64 (r 30) := by
    rw [hm]
    by_cases h : ok m a
    · simp only [resultMem, h, ite_true]
      have ha : (addr a.size).toNat = a.size := by
        have hh := he.2.2.2.1; unfold Fits at hh
        exact Nat.mod_eq_of_lt (by omega)
      have W := wordWrite (frameMem e.state) (addr a.size) (by rw [ha]; exact he.2.2.2.1) (addr (byteSize a.preset (u64At m a.validators)))
      simp only [ha] at W
      refine ⟨W.load hmatch adm.placed adm.dataApart frLoaded,
        canRead_of_perm_mono W.perm W.lazy _ _ hrd0', canRead_of_perm_mono W.perm W.lazy _ _ hrd1', ?_, ?_⟩
      · rw [W.read64 hf0 (fun q hq => (adm.stackApart q (hstk0 q hq)).2.2), hslot.1]
      · rw [W.read64 hf1 (fun q hq => (adm.stackApart q (hstk1 q hq)).2.2), hslot.2]
    · simp only [resultMem, h, ite_false]
      exact ⟨frLoaded, hrd0', hrd1', hslot.1, hslot.2⟩
  obtain ⟨hloaded, hrd, hrd', hslot0, hslot1⟩ := hprops
  have ha : s.spAligned = true := isSPAligned s (by
    rw [sp]; exact frameAligned e.state adm.spAligned adm.stackRoom)
  let restored := (((s.writeReg64 (r 29) (e.state.readReg64 (r 29))).writeReg64 (r 30)
    (e.state.readReg64 (r 30))).writeReg64 .sp e.state.sp).advancePC
  have hpop : e.prog.evalInst popFrame s = restored := by
    rw [doPop _ _ ha (by rw [sp]; exact hrd) (by rw [sp]; exact hrd'), sp, hslot0, hslot1, frameRestore]
  let final := restored.setPC (e.state.readReg64 (r 30))
  have hret : e.prog.evalInst returnInst restored = final := rfl
  have hpc14 : restored.pc = e.base + addr (4 * 14) := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have hpopFetch := fetch hmatch hloaded ⟨13, by decide⟩ pc rfl
  have hretFetch := fetch hmatch (show e.prog.CodeLoaded restored.mem from hloaded) ⟨14, by decide⟩ hpc14 rfl
  have href : DWalk e.prog e.mkEvent 0 restored final [e.mkEvent returnInst restored] := by
    rw [← hret]
    exact .last running hretFetch rfl running
  refine ⟨final, ?_, ⟨rfl, rfl, ?_, ?_⟩, rfl, hm, hg, vec, fp⟩
  · have walk := liftStep hpop running hpopFetch rfl rfl href
    have ev₁ : e.mkEvent popFrame s = (suffixEvents e)[0]'(by simp [suffixEvents]) := by
      rw [hmatch.2.2.2.2]
      simp [mkEvent, suffixEvents, pc, sp, dataAccesses, evalAddrMode, State.readReg64]
    have ev₂ : e.mkEvent returnInst restored = (suffixEvents e)[1]'(by simp [suffixEvents]) := by
      rw [hmatch.2.2.2.2]
      change mkEvent returnInst restored = _
      have hsp : restored.sp = e.state.sp := rfl
      simp [mkEvent, suffixEvents, hsp, hpc14, dataAccesses]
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

private theorem advance_read (s : State) (reg : Reg) :
    s.advancePC.readReg64 reg = s.readReg64 reg := by cases reg <;> rfl

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨pref⟩ := replayPrefix e m a ha he
  obtain ⟨hmatch, adm⟩ := ha
  let s9 := pref.s
  let b := spFrame e.state
  let F := frameMem e.state
  let n := u64At m a.validators
  let v := addr (byteSize a.preset n)
  have rel := frameWrite adm.stackBytes adm.stackRoom
  have hloaded := rel.load hmatch adm.placed (fun q hq => (adm.stackApart q hq).1) adm.loaded
  have hnlt : n < 2^64 := pref.countFits
  have pc9 : s9.pc = e.base + 36 := pref.pc
  have hs9 : s9.sp = b := pref.sp
  have hm9 : s9.mem = F := pref.mem
  have hr9 : s9.status = .Running := pref.running
  have hout := (canWrite_of_perm_eq rel.perm (addr a.size) 8).trans
    (canWrite8_of_canWrite1 e.state.mem (addr a.size) (fun j hj => (adm.writePerm _ (wordAddr he.2.2.2.1 hj)).2))
  have sumWord : addr (baseBytes a.preset) + (addr n <<< (5 : Nat)) = v := by
    have hshift : addr n <<< (5 : Nat) = addr (32 * n) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, Nat.mul_comm n]
    rw [hshift, BitVec.add_comm, ← BitVec.ofNat_add]
    unfold v
    rw [byteSize_eq]
  by_cases good : ok m a
  · let s10 := s9.advancePC
    let s11 := (s10.writeReg64 (r 9) v).advancePC
    let s12 := (s11.setMem (F.write64 (addr a.size) v)).advancePC
    let s13 := (s12.writeReg64 (r 0) 0).advancePC
    have hstep9 : e.prog.evalInst branchOverflow s9 = s10 := pref.branch.trans (ite_eq_left good)
    have hstep10 : e.prog.evalInst addSize s10 = s11 := by
      refine (doAdd e.prog s10).trans ?_
      have h9 : s10.readReg64 (r 9) = addr n := pref.countWord
      have h10 : s10.readReg64 (r 10) = addr (baseBytes a.preset) := pref.baseWord
      rw [h9, h10, sumWord]
    have hstep11 : e.prog.evalInst storeSize s11 = s12 := by
      have h11 : s11.readReg64 (r 1) = addr a.size :=
        (writeReg64_readReg64_diff s10 9#5 1 v (by decide)).trans pref.writeArg
      have hm : s11.mem = F := hm9
      have hv : s11.readReg64 (r 9) = v := writeReg64_readReg64_same s10 9 (by decide) v
      have hp : s11.mem.canWrite (s11.readReg64 (r 1)) 8 = true := by rwa [h11, hm]
      rw [doStore e.prog s11 hp, hm, h11, hv]
    have hstep12 : e.prog.evalInst setSuccess s12 = s13 := rfl
    have pc10 : s10.pc = e.base + addr (4 * 10) := by
      change s9.pc + 4#64 = _
      rw [pc9, BitVec.add_assoc]
      rfl
    have pc11 : s11.pc = e.base + addr (4 * 11) := by
      change s10.pc + 4#64 = _
      rw [pc10, BitVec.add_assoc]
      rfl
    have pc12 : s12.pc = e.base + addr (4 * 12) := by
      change s11.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    have pc13 : s13.pc = e.base + addr (4 * 13) := by
      change s12.pc + 4#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    have hf10 := fetch hmatch (show e.prog.CodeLoaded s10.mem by change e.prog.CodeLoaded s9.mem; rwa [hm9]) ⟨10, by decide⟩ pc10 (i := addSize) rfl
    have hf11 := fetch hmatch (show e.prog.CodeLoaded s11.mem by change e.prog.CodeLoaded s9.mem; rwa [hm9]) ⟨11, by decide⟩ pc11 (i := storeSize) rfl
    have hf12 : e.prog.fetchMem s12.mem s12.pc = some setSuccess := by
      have haa : (addr a.size).toNat = a.size := by
        have hfit := he.2.2.2.1; unfold Fits at hfit; exact Nat.mod_eq_of_lt (by omega)
      have W := wordWrite F (addr a.size) (by rw [haa]; exact he.2.2.2.1) v
      rw [haa] at W
      exact fetch hmatch (W.load hmatch adm.placed adm.dataApart hloaded) ⟨12, by decide⟩ pc12 rfl
    have kept : ∀ k, ((19 ≤ k ∧ k ≤ 28) ∨ k = 18) →
        s13.readReg64 (r k) = e.state.readReg64 (r k) := by
      intro k hk
      have hne (i : Nat) (hi : i ≤ 9) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 i := by
        intro h
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hn
        omega
      calc s13.readReg64 (r k) = s12.readReg64 (r k) := by
             simpa only [s13, advance_read, r] using
               writeReg64_readReg64_diff s12 0#5 (BitVec.ofNat 5 k) 0 (hne 0 (by decide))
        _ = s11.readReg64 (r k) := rfl
        _ = s10.readReg64 (r k) := by
             simpa only [s11, advance_read, r] using
               writeReg64_readReg64_diff s10 9#5 (BitVec.ofNat 5 k) v (hne 9 (by decide))
        _ = s9.readReg64 (r k) := rfl
        _ = _ := pref.preserved k hk
    have pMem : s13.mem = resultMem e m a := (ite_eq_left good).symm
    have pStatus : s13.readReg64 (r 0) = (if ok m a then 0 else 4) := by
      simpa only [s13, advance_read, r, good, ite_true] using
        writeReg64_readReg64_same s12 0#5 (by decide) 0
    have pSp : s13.sp = spFrame e.state := hs9
    have pRun : s13.status = .Running := hr9
    have pVec : s13.vregs = e.state.vregs := pref.vectors
    have pFp : s13.fpsr = e.state.fpsr := pref.fpStatus
    obtain ⟨f, hw, hf, hlink, hmem, hstatus, hvec, hfp⟩ :=
      finish (e := e) (m := m) (a := a) ⟨hmatch, adm⟩ he s13 pc13 pSp pRun pMem pStatus kept pVec pFp
    refine ⟨⟨f, ?_, hf, hlink, hmem, hstatus, hvec, hfp⟩⟩
    have wstop := liftStep hstep12 hr9 hf12 rfl rfl hw
    have wstore := liftStep hstep11 hr9 hf11 rfl rfl wstop
    have wadd := liftStep hstep10 hr9 hf10 rfl rfl wstore
    have heq : [e.mkEvent addSize s10, e.mkEvent storeSize s11, e.mkEvent setSuccess s12] = successEvents e a := by
      rw [hmatch.2.2.2.2]
      have harg : s11.readReg64 (r 1) = addr a.size :=
        (writeReg64_readReg64_diff s10 9#5 1 v (by decide)).trans pref.writeArg
      have h10 : s10.sp = b := hs9
      have h11 : s11.sp = b := hs9
      have h12 : s12.sp = b := hs9
      simp only [mkEvent, successEvents, pc10, pc11, pc12, h10, h11, h12, dataAccesses, addSize, storeSize, setSuccess,
        evalAddrMode, harg, MemWidth.bytes, b]
      simp
    have wgood := pref.walk hstep9 wadd
    simpa [events, good, ← heq] using wgood
  · let s13 := s9.setPC (s9.pc + 16)
    have hstep9 : e.prog.evalInst branchOverflow s9 = s13 := pref.branch.trans (ite_eq_right good)
    have pc13 : s13.pc = e.base + 52 := by
      change s9.pc + 16 = _
      rw [pc9, BitVec.add_assoc]
      rfl
    have pMem : s13.mem = resultMem e m a := hm9.trans (ite_eq_right good).symm
    have pStatus : s13.readReg64 (r 0) = (if ok m a then 0 else 4) :=
      pref.failed.trans (ite_eq_right good).symm
    have pSp : s13.sp = spFrame e.state := hs9
    have pRun : s13.status = .Running := hr9
    have pVec : s13.vregs = e.state.vregs := pref.vectors
    have pFp : s13.fpsr = e.state.fpsr := pref.fpStatus
    obtain ⟨f, hw, hf, hlink, hmem, hstatus, hvec, hfp⟩ :=
      finish (e := e) (m := m) (a := a) ⟨hmatch, adm⟩ he s13 pc13 pSp pRun pMem pStatus pref.preserved pVec pFp
    refine ⟨⟨f, ?_, hf, hlink, hmem, hstatus, hvec, hfp⟩⟩
    simpa [events, good] using pref.walk hstep9 hw


end Lantern.Proofs.ARM64.lantern_committee_cache_size
