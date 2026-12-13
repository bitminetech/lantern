import LanternProofs.ARM64.lantern_is_merge_transition_complete.Core
import LanternProofs.ARM64.lantern_is_merge_transition_complete.Save

/-! Restore all eleven callee-saved registers and the caller's link register. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def restoreRow (e : Env) (p : Preset) (j : Nat) : Event :=
  let b := 16*(5-j)
  row e (atMain p 0xcc + 4*j)
    [⟨false, addr (frameBase e+b), 8⟩, ⟨false, addr (frameBase e+(b+8)), 8⟩]

def restoreTrace (e : Env) (p : Preset) : Nat → List Event
  | 0 => []
  | n+1 => restoreTrace e p n ++ [restoreRow e p n]

def returnTrace (e : Env) (p : Preset) : List Event :=
  [row e (atMain p 0xe0) [⟨false, addr (frameBase e), 8⟩, ⟨false, addr (frameBase e+8), 8⟩],
   ⟨wrapperPC e (atMain p 0xe4), e.state.sp, [], none⟩]

def restorePair (k : Nat) : Instr :=
  .ldp .W64 false (savedReg (2*k)) (savedReg (2*k+1)) (.Offset .sp (addr (16*k)))

def closeFrame : Instr := .ldp .W64 false (savedReg 0) (savedReg 1) (.PostIndex .sp 128#64)
def toCaller : Instr := .ret (savedReg 1)

theorem frameDecoded (p : Preset) (j : Fin 5) :
    let o := atMain p 0xcc + 4*j.val
    o % 4 = 0 ∧ o / 4 < (linkedWords p).size ∧
      Arm64.decode (linkedWords p)[o / 4]! = some (restorePair (5-j.val)) := by
  cases p <;> decide +revert

theorem evalRestorePair (prog : Program) (s : State) (k : Nat) (hal : s.spAligned = true)
    (h₁ : s.mem.canRead (s.sp + addr (16*k)) 8 = true)
    (h₂ : s.mem.canRead (s.sp + addr (16*k) + 8#64) 8 = true) :
    prog.evalInst (restorePair k) s =
      ((s.writeReg64 (savedReg (2*k)) (s.mem.read64 (s.sp + addr (16*k)))).writeReg64
        (savedReg (2*k+1)) (s.mem.read64 (s.sp + addr (16*k) + 8#64))).advancePC := by
  dsimp only [restorePair, Arm64.Program.evalInst, execInstWithSvc, execLdp]
  rw [show checkAddrSPAligned s (.Offset .sp (addr (16*k))) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [h₁, h₂, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem restorePairRun {e m a mem₀} {s : State} (ha : Admit e m a)
    (hm : FrameMemory e mem₀ s.mem) (hs : SavedWords e s 12)
    (hsp : s.sp = addr (frameBase e)) (hr : s.status = .Running) (j : Fin 5)
    (hpc : s.pc = wrapperPC e (atMain a.preset 0xcc + 4*j.val)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 1 ∧ f.pc = wrapperPC e (atMain a.preset 0xcc + 4*(j.val+1)) ∧
      f.mem = s.mem ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ r, f.readReg64 (.gpr r) =
        if .gpr r = savedReg (2*(5-j.val)) ∨ .gpr r = savedReg (2*(5-j.val) + 1)
        then e.state.readReg64 (.gpr r) else s.readReg64 (.gpr r)) ∧
      lantern_all_zero.floatingState f = lantern_all_zero.floatingState s ∧ ev = [restoreRow e a.preset j.val] := by
  let k := 5-j.val
  let b := 16*k
  let r₀ := BitVec.ofNat 5 (17+2*k)
  let r₁ := BitVec.ofNat 5 (17+(2*k+1))
  let f := ((s.writeReg64 (.gpr r₀) (e.state.readReg64 (.gpr r₀))).writeReg64
    (.gpr r₁) (e.state.readReg64 (.gpr r₁))).advancePC
  have hk : 1 ≤ k ∧ k ≤ 5 := by have := j.isLt; dsimp [k]; omega
  have hb₀ : b+8 ≤ 128 := by dsimp [b]; omega
  have hb₁ : (b+8)+8 ≤ 128 := by dsimp [b]; omega
  have haddr : s.sp + addr b = addr (frameBase e + b) := by rw [hsp, frameAddress]
  have haddr' : s.sp + addr b + 8#64 = addr (frameBase e + (b+8)) := by rw [haddr, nextWord]
  have h₀ : b = 8*(2*k) := by dsimp [b]; omega
  have h₁ : b+8 = 8*(2*k+1) := by dsimp [b]; omega
  have g₀ : savedReg (2*k) = .gpr (BitVec.ofNat 5 (17+2*k)) := by simp [savedReg, show ¬ 2*k < 2 by omega]
  have g₁ : savedReg (2*k+1) = .gpr (BitVec.ofNat 5 (17+(2*k+1))) := by simp [savedReg, show ¬ 2*k+1 < 2 by omega]
  have non₀ : BitVec.ofNat 5 (17+2*k) ≠ 31#5 := by
    intro h
    have hnat := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 17+2*k < 2^5)] at hnat
    change 17+2*k = 31 at hnat
    omega
  have non₁ : BitVec.ofNat 5 (17+(2*k+1)) ≠ 31#5 := by
    intro h
    have hnat := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 17+(2*k+1) < 2^5)] at hnat
    change 17+(2*k+1) = 31 at hnat
    omega
  have gd : BitVec.ofNat 5 (17+2*k) ≠ BitVec.ofNat 5 (17+(2*k+1)) := by
    intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 17+2*k < 2^5),
      Nat.mod_eq_of_lt (by omega : 17+(2*k+1) < 2^5)] at hnat
    omega
  have hstep : e.prog.evalInst (restorePair k) s = f := by
    rw [evalRestorePair _ _ _ (frameSpAligned ha hsp) (haddr ▸ slotCanRead ha hm hb₀)
      (haddr' ▸ slotCanRead ha hm hb₁), haddr', haddr, h₁, h₀, hs _ (by omega), hs _ (by omega), g₀, g₁]
  obtain ⟨hAlign, hSize, hDecode⟩ := frameDecoded a.preset j
  have hf : Prefix e s f [e.mkEvent (restorePair k) s] :=
    flatOne ha.matching hm.loaded hr hpc hAlign hSize hDecode rfl rfl hstep
  refine ⟨f, _, hf, rfl, ?_, rfl, rfl, hr, ?_, rfl, ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, advancePc]
    congr 1
  · intro r
    change ((s.writeReg64 (.gpr r₀) _).writeReg64 (.gpr r₁) _).readReg64 (.gpr r) = _
    change _ = if .gpr r = savedReg (2*k) ∨ .gpr r = savedReg (2*k+1)
      then _ else _
    rw [g₀, g₁]
    simp only [Reg.gpr.injEq]
    by_cases h₂ : r = BitVec.ofNat 5 (17+(2*k+1))
    · subst r
      rw [writeReg64_readReg64_same _ _ non₁, ite_eq_left (.inr rfl)]
    · rw [writeReg64_readReg64_diff _ _ _ _ h₂]
      by_cases h₁ : r = BitVec.ofNat 5 (17+2*k)
      · subst r
        rw [writeReg64_readReg64_same _ _ non₀, ite_eq_left (.inl rfl)]
      · rw [writeReg64_readReg64_diff _ _ _ _ h₁, ite_eq_right (fun h => h.elim h₁ h₂)]
  · rw [ha.matching.mkEvent]
    change ([⟨s.pc, s.sp, [⟨false, s.sp + addr b, 8⟩, ⟨false, s.sp + addr b + 8#64, 8⟩], none⟩] : List Event) = _
    rw [haddr', haddr, hpc, hsp]
    rfl

theorem restoreRun {e m a mem₀} {s : State} (ha : Admit e m a)
    (hm : FrameMemory e mem₀ s.mem) (hsv : SavedWords e s 12)
    (hsp : s.sp = addr (frameBase e)) (hr : s.status = .Running)
    (hp : s.pc = wrapperPC e (atMain a.preset 0xcc)) (n : Nat) (hn : n ≤ 5) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = n ∧ f.pc = wrapperPC e (atMain a.preset 0xcc + 4*n) ∧
      f.mem = s.mem ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ r : BitVec 5, f.readReg64 (.gpr r) =
        if 29 - 2*n ≤ r.toNat ∧ r.toNat ≤ 28
        then e.state.readReg64 (.gpr r) else s.readReg64 (.gpr r)) ∧
      lantern_all_zero.floatingState f = lantern_all_zero.floatingState s ∧ ev = restoreTrace e a.preset n := by
  induction n with
  | zero =>
    refine ⟨s, [], fun _ _ h => h, rfl, ?_, rfl, rfl, hr, ?_, rfl, rfl⟩
    · simpa only [Nat.mul_zero, Nat.add_zero] using hp
    · intro r
      rw [ite_eq_right (by omega : ¬(29-2*0 ≤ r.toNat ∧ r.toNat ≤ 28))]
  | succ n ih =>
    obtain ⟨u, eu, hu, hle, hpc, hm', hsp', hr', hru, hfu, heu⟩ := ih (by omega)
    have hsv' : SavedWords e u 12 := fun j hj => by
      have h := hsv j hj
      rw [← hm'] at h
      exact h
    obtain ⟨f, ef, hf, hlf, hpc', hmem, hsp'', hrs, hrf, hfp, hef⟩ :=
      restorePairRun ha (hm' ▸ hm) hsv' (hsp'.trans hsp) hr' ⟨n, by omega⟩ hpc
    refine ⟨f, eu ++ ef, hu.append hf, by simp only [List.length_append, hle, hlf], hpc',
      hmem.trans hm', hsp''.trans hsp', hrs, ?_, hfp.trans hfu, by rw [heu, hef, restoreTrace]⟩
    intro r
    have hfit₀ : 17+2*(5-n) < 32 := by omega
    have hfit₁ : 17+(2*(5-n)+1) < 32 := by omega
    have ha₀ : (.gpr r : Reg) = savedReg (2*(5-n)) ↔ r.toNat = 17+2*(5-n) := by
      rw [savedReg, ite_eq_right (by omega), Reg.gpr.injEq]
      constructor
      · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit₀]
      · intro h; exact BitVec.eq_of_toNat_eq (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit₀])
    have ha₁ : (.gpr r : Reg) = savedReg (2*(5-n)+1) ↔ r.toNat = 17+(2*(5-n)+1) := by
      rw [savedReg, ite_eq_right (by omega), Reg.gpr.injEq]
      constructor
      · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit₁]
      · intro h; exact BitVec.eq_of_toNat_eq (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit₁])
    rw [hrf r]
    change (if .gpr r = savedReg (2*(5-n)) ∨ .gpr r = savedReg (2*(5-n)+1) then _ else _) = _
    rw [hru r]
    by_cases hp : .gpr r = savedReg (2*(5-n)) ∨ .gpr r = savedReg (2*(5-n)+1)
    · have hv := (or_congr ha₀ ha₁).mp hp
      rw [ite_eq_left hp, ite_eq_left (by omega : 29 - 2 * (n+1) ≤ r.toNat ∧ r.toNat ≤ 28)]
    · have hv := mt (or_congr ha₀ ha₁).mpr hp
      rw [ite_eq_right hp]
      by_cases h : 29 - 2*n ≤ r.toNat ∧ r.toNat ≤ 28
      · rw [ite_eq_left h, ite_eq_left (by omega : 29 - 2 * (n+1) ≤ r.toNat ∧ r.toNat ≤ 28)]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬(29 - 2 * (n+1) ≤ r.toNat ∧ r.toNat ≤ 28))]

theorem evalClose (p : Program) (s : State) (hal : s.spAligned = true)
    (h₁ : s.mem.canRead s.sp 8 = true) (h₂ : s.mem.canRead (s.sp+8#64) 8 = true) :
    p.evalInst closeFrame s =
      (((s.writeReg64 .sp (s.sp+128#64)).writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64
        (.gpr 30#5) (s.mem.read64 (s.sp+8#64))).advancePC := by
  dsimp only [closeFrame, Arm64.Program.evalInst, execInstWithSvc, execLdp]
  rw [show checkAddrSPAligned s (.PostIndex .sp 128#64) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [h₁, h₂, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem closeAndReturn {e m a mem₀} {s : State} (ha : Admit e m a)
    (hm : FrameMemory e mem₀ s.mem) (hsv : SavedWords e s 12)
    (hsp : s.sp = addr (frameBase e)) (hr : s.status = .Running)
    (hp : s.pc = wrapperPC e (atMain a.preset 0xe0))
    (hs : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 →
      s.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) :
    ∃ f ev, DWalk e.prog e.mkEvent 0 s f ev ∧ ev.length = 2 ∧ Returned e f ∧
      f.mem = s.mem ∧ f.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
      lantern_all_zero.floatingState f = lantern_all_zero.floatingState s ∧ ev = returnTrace e a.preset := by
  let t₀ := s.writeReg64 .sp e.state.sp
  let t₁ := t₀.writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))
  let t := (t₁.writeReg64 (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).advancePC
  let f := t.setPC (ret e)
  have hpos : s.sp + 128#64 = e.state.sp := by rw [hsp, ← initialFrameAddress ha, BitVec.add_assoc]; simp
  have hadr : s.sp + 8#64 = addr (frameBase e + 8) := by rw [hsp, frameAddress]
  have h₀ : s.mem.read64 (addr (frameBase e)) = e.state.readReg64 (.gpr 29#5) := by
    have hv := hsv 0 (by decide)
    exact hv
  have h₁ : s.mem.read64 (addr (frameBase e + 8)) = e.state.readReg64 (.gpr 30#5) := by
    exact hsv 1 (by decide)
  have hrd : s.mem.canRead s.sp 8 = true := by
    rw [hsp]
    exact slotCanRead ha hm (k := 0) (by decide)
  have hrd' : s.mem.canRead (s.sp+8#64) 8 = true := hadr ▸ slotCanRead ha hm (k := 8) (by decide)
  have hstep : e.prog.evalInst closeFrame s = t := by
    rw [evalClose _ _ (frameSpAligned ha hsp) hrd hrd', hpos, hadr, hsp, h₀, h₁]
  have hpre := flatOne ha.matching hm.loaded hr hp (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl hstep
  have hpc : t.pc = wrapperPC e (atMain a.preset 0xe4) := by
    change s.pc + 4#64 = _
    rw [hp, advancePc]
    cases a.preset <;> rfl
  have hret : t.readReg64 (.gpr 30#5) = ret e := writeReg64_readReg64_same t₁ _ (by decide) _
  have hretStep : e.prog.evalInst toCaller t = f := by
    change t.setPC (t.readReg64 (.gpr 30#5)) = f
    rw [hret]
  have hfetch : e.prog.fetchMem t.mem t.pc = some toCaller := by
    rw [wrapperFetch ha.matching (show e.prog.CodeLoaded t.mem from hm.loaded)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) hpc]
    cases a.preset <;> decide
  have hlast : DWalk e.prog e.mkEvent 0 t f [e.mkEvent toCaller t] := by
    rw [← hretStep]
    exact .last hr hfetch rfl (hretStep ▸ hr)
  have hreg (r : BitVec 5) (hr₀ : r ≠ 29#5) (hr₁ : r ≠ 30#5) :
      f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    change (t₁.writeReg64 (.gpr 30#5) _).readReg64 (.gpr r) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hr₁]
    change (t₀.writeReg64 (.gpr 29#5) _).readReg64 (.gpr r) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hr₀]
    rfl
  refine ⟨f, _, hpre f _ hlast, rfl, ⟨rfl, rfl, ?_, ?_⟩, rfl, hreg _ (by decide) (by decide), rfl, ?_⟩
  · intro q hq hq'
    by_cases h : q = 29
    · subst q
      change (t₁.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 29#5) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide : (29#5 : BitVec _) ≠ 30#5)]
      exact writeReg64_readReg64_same t₀ _ (by decide) _
    · let r := BitVec.ofNat 5 q
      have hval : r.toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h₀ : r ≠ 29#5 := by
        intro hh; apply h; rw [← hval, hh]; rfl
      have h₁ : r ≠ 30#5 := by
        intro hh; have hc : q = 30 := by rw [← hval, hh]; rfl
        omega
      exact (hreg r h₀ h₁).trans (hs r (by rw [hval]; omega) (by rw [hval]; omega))
  · exact (hreg _ (by decide) (by decide)).trans (hs 18#5 (by decide) (by decide))
  · rw [ha.matching.mkEvent]
    change ([⟨s.pc, s.sp, [⟨false, s.sp, 8⟩, ⟨false, s.sp+8#64, 8⟩], none⟩,
      ⟨t.pc, t.sp, [], none⟩] : List Event) = _
    rw [hadr, hp, hsp, hpc, show t.sp = e.state.sp from rfl]
    rfl

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
