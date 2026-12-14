import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Scratch

/-! Execute a complete aligned span test in the linked RV64 machine. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep retireSaveSlot retireLoadSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def loadAt (p : Preset) (sc : Scan) : Nat := stageAt p sc + 22

theorem scanResultAt {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (win : RAMWindow base ((linkedBytes p).size+2)) (align : base.toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (loaded : wrapperLoaded p base s)
    (sc : Scan) (hpc : s.pc = base + addr (loadAt p sc))
    (hw : RAMWindow (s.reg 2#5 + 16#64) 8) (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ u, stepScalar.run m = .ok (some (stackLoad 2#6 10#5)) u ∧ ScalarBoard u ∧
      StateAgrees ramWindowPred u (cpuStep s (stackLoad 2#6 10#5)) ∧ SystemRegistersAgree m u := by
  obtain ⟨u, hret, hb, ha, hs⟩ := retireLoadSlot m s board agree 2#6 10#5 hw hal
  obtain ⟨he, hsz, _, _, _, _, _, hword⟩ := stageWords p sc
  exact ⟨u, step16At win align board agree loaded (loadAt p sc) (by unfold loadAt; omega)
    (by unfold loadAt; omega) hpc 0x6542#16 _ hword (by decide) (decodeScanResult m board) hret, hb, ha, hs⟩

def eventEnv (base : Addr) (frame : Nat) : Env :=
  let origin : CPU := ⟨0#64, fun _ => addr frame, fun _ => 0#8⟩
  leafEnv base 0 (scalarStateInit 0#64 origin.reg ∅) origin

def scanEvents (base : Addr) (m : Memory) (a : Args) (frame : Nat) (sc : Scan) : List Event :=
  ((stagingEvents base (addr frame) a.preset sc ++ callEvents base (addr frame) (linkAt a.preset sc)) ++
    lantern_all_zero.events (eventEnv base frame) (callArgs m a sc frame) sc.length) ++
    [stackRow base frame (loadAt a.preset sc) 16 false]

open Classical in
structure ScanExecuted (base : Addr) (m : Memory) (a : Args) (sc : Scan)
    (frame : Nat) (sail : SailMachine) (s : CPU) (final : SailMachine) (f : CPU) : Prop where
  path : ∃ (pre m₁ m₂ : SailMachine) (mid : Final) (evs : List Event),
    RetireList sail pre (stageInstructions sc) ∧
    stepScalar.run pre = .ok (some auipc) m₁ ∧
    stepScalar.run m₁ = .ok (some (jalr (linkAt a.preset sc))) m₂ ∧
    lantern_all_zero.SailWalk ramWindowPred m₂ (calledState base (linkAt a.preset sc) (afterStage sc s))
      mid.sail mid.cpu evs ∧ evs.length ≤ 6*sc.length+8 ∧
    stepScalar.run mid.sail = .ok (some (stackLoad 2#6 10#5)) final ∧
    f = cpuStep mid.cpu (stackLoad 2#6 10#5)
  board : ScalarBoard final
  view : StateAgrees ramWindowPred final f
  pc : f.pc = base + addr (stageAt a.preset sc + 24)
  value : f.reg 10#5 = addr (if sc.zero m a then 1 else 0)
  mem : f.mem = store64Mem (afterStage sc s).mem (addr (frame+16)) (addr (if sc.zero m a then 1 else 0))
  observed : RunEvents base sail final (scanEvents base m a frame sc)
  stable : StableRegs s f

open Classical in
theorem runScan {base : Addr} {m : Memory} {a : Args} {frame : Nat} {sail : SailMachine} {s : CPU}
    (he : Entry m a) (hf : ScanFrame base m a frame s)
    (win : RAMWindow base ((linkedBytes a.preset).size+2)) (align : base.toNat % 2 = 0)
    (board : ScalarBoard sail) (agree : StateAgrees ramWindowPred sail s)
    (loaded : wrapperLoaded a.preset base s) (sc : Scan)
    (hpc : s.pc = base + addr (stageAt a.preset sc)) :
    ∃ u f, ScanExecuted base m a sc frame sail s u f ∧ ScanFrame base m a frame f ∧
      wrapperLoaded a.preset base f := by
  let p := a.preset
  let t := afterStage sc s
  let c := callArgs m a sc frame
  let value := addr (if sc.zero m a then 1 else 0)
  have hw : RAMWindow base (linkedBytes p).size := ⟨win.1, by have h := win.2; change base.toNat + (linkedBytes p).size ≤ _; dsimp only [p]; omega⟩
  obtain ⟨hw₁, ha₁⟩ := hf.slot (k := 8) (by decide) (by decide)
  obtain ⟨hw₂, ha₂⟩ := hf.slot (k := 16) (by decide) (by decide)
  have hAddr (k : Nat) : s.reg 2#5 + addr k = addr (frame+k) := by rw [hf.sp, frameAddr]
  have hKeep (v : Addr) : wrapperLoaded p base {s with mem := store64Mem s.mem (s.reg 2#5+8#64) v} := by
    have h : s.reg 2#5 + 8#64 = addr (frame+8) := hAddr 8
    rw [h]
    exact hf.keepWrapper hw loaded (by decide : 8+8 ≤ 128) _
  have hAddr₁ : s.reg 2#5 + 8#64 = addr (frame+8) := hAddr 8
  obtain ⟨pre, hpre, hstaging, hb, hview, hload, hpc'⟩ :=
    stageInstructionsRun win align board agree loaded sc hpc (hAddr₁ ▸ hw₁) (hAddr₁ ▸ ha₁) hKeep
  have hp := actualArgs hf sc
  have hleafA : (leafBase base).toNat % 2 = 0 := by have h := hp.leafPlaced.aligned; omega
  have hcall := preparedEntry (off := linkAt p sc) he hp
  obtain ⟨m₁, m₂, mid, h₁, h₂, hmid, hboard, hagree, hpcMid, _, hRegs, hmem, hcallObs, hleafSys, hentryView⟩ :=
    runLinkedLeaf hw align hleafA hb hview hload (stageCall p sc) hpc' c hcall
      (fun target b v => preparedAdmit he hp align
        (by
          unfold Fits linkAt
          have h := win.2
          have hsize := (stageWords p sc).2.1
          change base.toNat + (stageAt p sc + 14 + 9) ≤ 2^64
          dsimp only [p] at hsize ⊢
          omega)
        (by unfold linkAt; have h := (stageWords p sc).1; omega) target b v)
  have hfval : AllZero.flag t.mem c = if sc.zero m a then 1 else 0 := by
    exact preparedFlag he hp
  change mid.cpu.mem = store64Mem t.mem (addr (frame+16)) (addr (AllZero.flag t.mem c)) at hmem
  rw [hfval] at hmem
  have htMem := stageCountMem sc frame hf.sp
  have hMidSp : mid.cpu.reg 2#5 = addr frame := (hRegs 2 (by decide)).trans hp.sp
  have hMidAddr : mid.cpu.reg 2#5 + 16#64 = addr (frame+16) := by rw [hMidSp, frameAddr]
  have htFrame : ScanFrame base m a frame t := by
    refine ⟨?_, hp.sp, hf.aligned, hf.room, hf.fits, hf.frameApart, hf.imageApart, hf.readPerm, hp.leafPlaced, hp.fixed⟩
    let x := afterLength sc (afterSpan sc s)
    let y := cpuStep x (stackStore 1#6 11#5)
    let z := cpuPut (cpuAdvance y 2) 11#5 (y.reg 2#5 + 8#64)
    change (cpuPut (cpuAdvance z 2) 12#5 _).reg 9#5 = _
    simp only [cpuPut_reg, cpuAdvance_reg, show (9#5 : Reg) ≠ 0 by decide,
      show (9#5 : Reg) ≠ 12#5 by decide, ite_false]
    change (cpuPut (cpuAdvance y 2) 11#5 _).reg 9#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg, pushReg]
    simp [x, afterLength, afterSpan, cpuPut_reg, hf.header]
  have hloadMid : wrapperLoaded p base mid.cpu := by
    intro i hi
    rw [hmem]
    exact htFrame.keepWrapper hw hload (by decide : 16+8 ≤ 128) value i hi
  have hpcLoad : mid.cpu.pc = base + addr (loadAt p sc) := by
    rw [hpcMid, loadAt, linkAt]
  obtain ⟨u, hlu, hbu, hav, hloadSys⟩ := scanResultAt win align hboard hagree hloadMid sc hpcLoad
    (hMidAddr ▸ hw₂) (hMidAddr ▸ ha₂)
  let f := cpuStep mid.cpu (stackLoad 2#6 10#5)
  have hfMem : f.mem = mid.cpu.mem := rfl
  have hfVal : f.reg 10#5 = value := by
    change (cpuPut (cpuAdvance mid.cpu 2) 10#5 (read64Mem mid.cpu.mem (mid.cpu.reg 2#5 + 16#64))).reg 10#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide : (10#5 : Reg) ≠ 0), ite_eq_left rfl, hMidAddr,
      read64Mem_eq_ofNat_u64At _ _ (stepSlotFits hf.fits (by decide : 16+8 ≤ 128)), hmem,
      u64At_store64Mem _ _ _ (stepSlotFits hf.fits (by decide : 16+8 ≤ 128))]
    exact (BitVec.ofNat_toNat 64 value)
  have hLeafPlaced : lantern_all_zero.Placed ramWindowPred (leafBase base) f.mem := by
    rw [hfMem, hmem]
    exact htFrame.keepLeaf (by decide : 16+8 ≤ 128) _
  refine ⟨u, f, ⟨?_, hbu, hav, ?_, hfVal, hfMem.trans hmem, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨pre, m₁, m₂, mid, _, hpre, h₁, h₂, hmid, ?_, hlu, rfl⟩
    rw [lantern_all_zero.eventsLength]
    have hh : AllZero.count (calledState base (linkAt p sc) t).mem c = sc.length := hp.count
    rw [hh]
  · change mid.cpu.pc + addr 2 = _
    rw [hpcLoad, loadAt, pcAdvance]
  · have hLen : AllZero.count (calledState base (linkAt p sc) t).mem c = sc.length := hp.count
    have hSp' : (leafEnv base (linkAt p sc) m₂ t).cpu.reg 2#5 = (eventEnv base frame).cpu.reg 2#5 := by
      change (calledState base (linkAt p sc) t).reg 2#5 = _
      have hreg : (calledState base (linkAt p sc) t).reg 2#5 = t.reg 2#5 := by
        rw [calledState, cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide)]
        rfl
      rw [hreg, hp.sp]
      rfl
    have hobsEq := lantern_all_zero.eventsCongr
      (e₁ := leafEnv base (linkAt p sc) m₂ t) (e₂ := eventEnv base frame) rfl hSp' c sc.length
    have hLeafObs : lantern_all_zero.SailWalk ramWindowPred m₂ (calledState base (linkAt p sc) t) mid.sail mid.cpu
        (lantern_all_zero.events (eventEnv base frame) c sc.length) := by
      rwa [hLen, hobsEq] at hmid
    have hReload : Observed mid.sail u [stackRow base frame (loadAt p sc) 16 false] :=
      .nextAt hlu hloadSys hagree.regs (by
        simp only [cpuObservation, stackLoad, instructionAccesses, instructionCall, stackRow, row, hpcLoad,
          hMidSp, show (2#6 +++ 0#3).zeroExtend 64 = addr 16 from rfl, frameAddr]) (.done _)
    rw [hf.sp] at hstaging
    change Observed pre m₂ (callEvents base (t.reg 2#5) (linkAt p sc)) at hcallObs
    rw [hp.sp] at hcallObs
    have hsize := (stageWords a.preset sc).2.1
    have hstagingPC : ∀ x ∈ stagingEvents base (addr frame) p sc, wrapperPC base x := by
      intro x hx
      simp only [stagingEvents, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact wrapperRow win (by dsimp only [p]; omega) _ _ _
    have hcallPC : ∀ x ∈ callEvents base (addr frame) (linkAt p sc), wrapperPC base x := by
      intro x hx
      simp only [callEvents, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact wrapperRow win (by unfold linkAt; dsimp only [p]; omega) _ _ _
    have hleafPC : ∀ x ∈ lantern_all_zero.events (eventEnv base frame) c sc.length, ¬wrapperPC base x := by
      intro x hx
      obtain ⟨off, hOff, hp⟩ := lantern_all_zero.eventOffsets _ _ _ _ hx
      change x.pc = leafBase base + addr off at hp
      unfold wrapperPC
      rw [hp]
      exact Nat.not_le.mpr (leafRow win hOff)
    have hreloadPC : ∀ x ∈ [stackRow base frame (loadAt p sc) 16 false], wrapperPC base x := by
      intro x hx
      have hh := List.mem_singleton.mp hx
      subst x
      exact wrapperRow win (by unfold loadAt; dsimp only [p]; omega) _ _ _
    exact (((RunEvents.direct hstaging hstagingPC).append (.direct hcallObs hcallPC)).append
      (.leaf hLeafObs hentryView hleafPC hleafSys)).append (.direct hReload hreloadPC)
  · have hs₁ : StableRegs s (afterSpan sc s) := cpuPut_stable _ _ _ _ (by decide)
    have hs₂ : StableRegs (afterSpan sc s) (afterLength sc (afterSpan sc s)) := cpuPut_stable _ _ _ _ (by decide)
    let t₂ := afterLength sc (afterSpan sc s)
    let t₃ := cpuStep t₂ (stackStore 1#6 11#5)
    let t₄ := cpuStep t₃ (stackPtr 3#3 2#8)
    have h₃ : StableRegs t₂ t₃ := fun _ _ => rfl
    have h₄ : StableRegs t₃ t₄ := cpuPut_stable _ _ _ _ (by decide)
    have h₅ : StableRegs t₄ t := cpuPut_stable _ 2 12#5 _ (by decide)
    have hh : StableRegs t mid.cpu := by
      intro r hr
      obtain ⟨n, hn, rfl⟩ := stableNat hr
      exact hRegs n hn
    exact (((((hs₁.trans hs₂).trans h₃).trans h₄).trans h₅).trans hh).trans
      (cpuPut_stable _ 2 10#5 _ (by decide))
  · refine ⟨?_, ?_, hf.aligned, hf.room, hf.fits, hf.frameApart, hf.imageApart, hf.readPerm, hLeafPlaced, ?_⟩
    · change (cpuPut (cpuAdvance mid.cpu 2) 10#5 _).reg 9#5 = _
      simp only [cpuPut_reg, cpuAdvance_reg, show (9#5 : Reg) ≠ 0 by decide, show (9#5 : Reg) ≠ 10#5 by decide, ite_false]
      exact (hRegs 9 (by decide)).trans htFrame.header
    · change (cpuPut (cpuAdvance mid.cpu 2) 10#5 _).reg 2#5 = _
      simp only [cpuPut_reg, cpuAdvance_reg, show (2#5 : Reg) ≠ 0 by decide, show (2#5 : Reg) ≠ 10#5 by decide, ite_false]
      exact hMidSp
    · intro q hq
      rw [hfMem, hmem, store64Mem_outside _ _ _ (stepSlotFits hf.fits (by decide : 16+8 ≤ 128))]
      · exact htFrame.fixed q hq
      · exact fun hh => hq (stepSlotInside (by decide : 16+8 ≤ 128) hh)
  · exact hloadMid

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
