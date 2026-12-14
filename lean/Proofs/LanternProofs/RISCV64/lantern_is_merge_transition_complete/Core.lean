import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Extra

/-! Compose the actual linked scans through all short-circuit paths. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

inductive ExecutedPrefix (base : Addr) (m : Memory) (a : Args) (frame : Nat) :
    SailMachine → SailMachine → Nat → Prop
  | direct {s t is} : RetireList s t is → ExecutedPrefix base m a frame s t is.length
  | scan {s t u f sc} : ScanExecuted base m a sc frame s u t f →
      ExecutedPrefix base m a frame s t (6*sc.length+16)
  | append {s t u n k} :
      ExecutedPrefix base m a frame s t n → ExecutedPrefix base m a frame t u k →
      ExecutedPrefix base m a frame s u (n+k)

def OffScratch (frame : Nat) (s t : CPU) : Prop :=
  ∀ q, ¬Within (frame+8) 8 q → ¬Within (frame+16) 8 q → t.mem q = s.mem q

theorem OffScratch.trans {frame s t u} (h₁ : OffScratch frame s t) (h₂ : OffScratch frame t u) :
    OffScratch frame s u := fun q h₃ h₄ => (h₂ q h₃ h₄).trans (h₁ q h₃ h₄)

theorem OffScratch.ofMem {frame s t} (h : t.mem = s.mem) : OffScratch frame s t :=
  fun q _ _ => congrArg (fun mm : Memory => mm q) h

theorem ScanExecuted.outside {base m a sc frame sm s out f}
    (h : ScanExecuted base m a sc frame sm s out f) (hfr : ScanFrame base m a frame s) :
    OffScratch frame s f := by
  intro q hq₁ hq₂
  rw [h.mem, stageCountMem _ _ hfr.sp,
    store64Mem_outside _ _ _ (stepSlotFits hfr.fits (by decide : 16+8 ≤ 128)) _ hq₂,
    store64Mem_outside _ _ _ (stepSlotFits hfr.fits (by decide : 8+8 ≤ 128)) _ hq₁]

def gateEvents (base : Addr) (frame : Nat) (p : Preset) (g : Gate) : List Event :=
  [row base (addr frame) (gateAt p g)]

open Classical in
noncomputable def lastScanEvents (base : Addr) (m : Memory) (a : Args) (frame : Nat) : List Event :=
  (scanEvents base m a frame .feeAndHash ++ gateEvents base frame a.preset .shared) ++
    (if Scan.feeAndHash.zero m a then scanEvents base m a frame .transactions else [])

open Classical in
noncomputable def coreEvents (base : Addr) (m : Memory) (a : Args) (frame : Nat) : List Event :=
  (scanEvents base m a frame .packed ++ gateEvents base frame a.preset .packed) ++
    if Scan.packed.zero m a then
      (scanEvents base m a frame .words ++ gateEvents base frame a.preset .words) ++
        if Scan.words.zero m a then
          extraEvents base m a frame ++
            if extraCount m a = 0 then lastScanEvents base m a frame else gateEvents base frame a.preset .shared
        else gateEvents base frame a.preset .shared
    else gateEvents base frame a.preset .shared

open Classical in
theorem applyScan {base m a frame sm s} (he : Entry m a) (hf : ScanFrame base m a frame s)
    (h : Active base a.preset sm s) (sc : Scan) (hp : s.pc = base+addr (stageAt a.preset sc)) :
    ∃ u f, ExecutedPrefix base m a frame sm u (6*sc.length+16) ∧ Active base a.preset u f ∧
      ScanFrame base m a frame f ∧ OffScratch frame s f ∧
      f.reg 10#5 = addr (if sc.zero m a then 1 else 0) ∧
      f.pc = base+addr (stageAt a.preset sc+24) ∧ RunEvents base sm u (scanEvents base m a frame sc) ∧ StableRegs s f := by
  classical
  obtain ⟨u, f, hr, hff, hl⟩ := runScan he hf h.window h.aligned h.board h.view h.loaded sc hp
  exact ⟨u, f, .scan hr, ⟨h.window, h.aligned, hr.board, hr.view, hl⟩, hff, hr.outside hf, hr.value, hr.pc, hr.observed, hr.stable⟩

theorem applyGate {base m a frame sm s} (hf : ScanFrame base m a frame s)
    (h : Active base a.preset sm s) (g : Gate) (hp : s.pc = base+addr (gateAt a.preset g))
    (v : Addr) (hv : s.reg 10#5 = v) :
    ∃ u f, ExecutedPrefix base m a frame sm u 1 ∧ Active base a.preset u f ∧
      ScanFrame base m a frame f ∧ OffScratch frame s f ∧ f.reg 10#5 = v ∧
      f.pc = base+addr (if v = 0#64 then gateTarget a.preset g else gateAt a.preset g+2) ∧
      RunEvents base sm u (gateEvents base frame a.preset g) ∧ StableRegs s f := by
  obtain ⟨u, f, hr, ht, hm, hreg, hc, hsys⟩ := gateRun h g hp
  rw [hv] at hc
  exact ⟨u, f, .direct (.next hr (.done _)), ht, hf.withRegs hm (hreg _) (hreg _), OffScratch.ofMem hm,
    (hreg _).trans hv, hc, .direct (.nextAt hr hsys h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, row, hp, hf.sp]) (.done _))
      (fun x hx => by
        have hh := List.mem_singleton.mp hx
        subst x
        have hfit := (gateWords a.preset g).2.2.1
        exact wrapperRow h.window (by omega) _ _ _), fun r _ => hreg r⟩

def finishAt (p : Preset) : Nat := atMain p 0x9c

theorem skipScans {base m a frame sm s} (hf : ScanFrame base m a frame s)
    (h : Active base a.preset sm s) (hp : s.pc = base+addr (gateAt a.preset .shared))
    (hv : s.reg 10#5 = 0#64) :
    ∃ u f, ExecutedPrefix base m a frame sm u 1 ∧ Active base a.preset u f ∧
      ScanFrame base m a frame f ∧ OffScratch frame s f ∧ f.reg 10#5 = 0#64 ∧
      f.pc = base+addr (finishAt a.preset) ∧ RunEvents base sm u (gateEvents base frame a.preset .shared) ∧ StableRegs s f := by
  obtain ⟨u, f, hr, ht, hf, hh, hv, hp, ho, hg⟩ := applyGate hf h .shared hp 0#64 hv
  exact ⟨u, f, hr, ht, hf, hh, hv, by simpa only [ite_true, gateTarget, finishAt] using hp, ho, hg⟩

open Classical in
theorem finishScans {base m a frame sm s} (he : Entry m a) (hf : ScanFrame base m a frame s)
    (h : Active base a.preset sm s) (hp : s.pc = base + addr (stageAt a.preset .feeAndHash)) :
    ∃ u f n, ExecutedPrefix base m a frame sm u n ∧ n ≤ 609 ∧ Active base a.preset u f ∧
      ScanFrame base m a frame f ∧ OffScratch frame s f ∧
      f.reg 10#5 = addr (if Scan.feeAndHash.zero m a ∧ Scan.transactions.zero m a then 1 else 0) ∧
      f.pc = base+addr (finishAt a.preset) ∧ RunEvents base sm u (lastScanEvents base m a frame) ∧ StableRegs s f := by
  obtain ⟨mid, u, hu, hact, hfr, hm, hv, hp, ho, hg⟩ := applyScan he hf h .feeAndHash hp
  have hp' : u.pc = base+addr (gateAt a.preset .shared) := by
    have hc : stageAt a.preset .feeAndHash+24 = gateAt a.preset .shared := by cases a.preset <;> decide
    rwa [hc] at hp
  by_cases hz : Scan.feeAndHash.zero m a
  · rw [ite_eq_left hz] at hv
    obtain ⟨v, t, ht, ha, hf, hmem, _, hpc, hop, hgp⟩ := applyGate hfr hact .shared hp' 1#64 hv
    have hp : t.pc = base+addr (stageAt a.preset .transactions) := by
      have hh : gateAt a.preset .shared+2 = stageAt a.preset .transactions := by cases a.preset <;> decide
      simpa only [ite_eq_right (show (1#64 : Addr) ≠ 0#64 by decide), hh] using hpc
    obtain ⟨w, f, hy, hfA, hfF, hfm, hfv, hfp, hof, hgf⟩ := applyScan he hf ha .transactions hp
    refine ⟨w, f, _, (hu.append ht).append hy, by decide, hfA, hfF, (hm.trans hmem).trans hfm, ?_, ?_, ?_, (hg.trans hgp).trans hgf⟩
    · simpa only [hz, true_and] using hfv
    · have hh : stageAt a.preset .transactions+24 = finishAt a.preset := by cases a.preset <;> decide
      rwa [hh] at hfp
    · simpa only [lastScanEvents, hz, ite_true] using (ho.append hop).append hof
  · rw [ite_eq_right hz] at hv
    obtain ⟨w, f, hs, ha, hf, hh, hv, hp, hos, hgs⟩ := skipScans hfr hact hp' hv
    exact ⟨w, f, _, hu.append hs, by decide, ha, hf, hm.trans hh, by simpa only [hz, false_and, ite_false] using hv, hp,
      by simpa only [lastScanEvents, hz, ite_false, List.append_nil] using ho.append hos, hg.trans hgs⟩

open Classical in
theorem completeScans {base m a frame sm s} (he : Entry m a) (hf : ScanFrame base m a frame s)
    (h : Active base a.preset sm s) (hp : s.pc = base + addr (stageAt a.preset .packed)) :
    ∃ u f n, ExecutedPrefix base m a frame sm u n ∧ n ≤ 3262 ∧ Active base a.preset u f ∧
      ScanFrame base m a frame f ∧ OffScratch frame s f ∧
      f.reg 10#5 = addr (if headerZero m a then 1 else 0) ∧ f.pc = base+addr (finishAt a.preset) ∧ RunEvents base sm u (coreEvents base m a frame) ∧ StableRegs s f := by
  obtain ⟨u, s₁, h₁, ha₁, hf₁, hm₁, hv₁, hp₁, ho₁, hg₁⟩ := applyScan he hf h .packed hp
  have hp₁' : s₁.pc = base+addr (gateAt a.preset .packed) := by
    have hc : stageAt a.preset .packed+24 = gateAt a.preset .packed := by cases a.preset <;> decide
    rwa [hc] at hp₁
  have hd : headerZero m a ↔ Scan.packed.zero m a ∧ Scan.words.zero m a ∧ extraCount m a = 0 ∧
      Scan.feeAndHash.zero m a ∧ Scan.transactions.zero m a := Iff.rfl
  by_cases hz₁ : Scan.packed.zero m a
  · rw [ite_eq_left hz₁] at hv₁
    obtain ⟨v, t, r, ht, hf, hm, _, hc, hog, hgg⟩ := applyGate hf₁ ha₁ .packed hp₁' 1#64 hv₁
    have hnext : t.pc = base+addr (stageAt a.preset .words) := by
      have hh : gateAt a.preset .packed+2 = stageAt a.preset .words := by cases a.preset <;> decide
      simpa only [ite_eq_right (show (1#64 : Addr) ≠ 0#64 by decide), hh] using hc
    obtain ⟨z, s₂, h₂, ha₂, hf₂, hm₂, hv₂, hp₂, ho₂, hg₂⟩ := applyScan he hf ht .words hnext
    have hpre := (h₁.append r).append h₂
    have hmem := (hm₁.trans hm).trans hm₂
    have hp₂' : s₂.pc = base+addr (gateAt a.preset .words) := by
      have hh : stageAt a.preset .words+24 = gateAt a.preset .words := by cases a.preset <;> decide
      rwa [hh] at hp₂
    by_cases hz₂ : Scan.words.zero m a
    · rw [ite_eq_left hz₂] at hv₂
      obtain ⟨u, s₃, h₃, ha₃, hf₃, hm₃, _, hp₃, ho₃, hg₃⟩ := applyGate hf₂ ha₂ .words hp₂' 1#64 hv₂
      have hnext : s₃.pc = base+addr (atMain a.preset 0x60) := by
        have hh : gateAt a.preset .words+2 = atMain a.preset 0x60 := by cases a.preset <;> decide
        simpa only [ite_eq_right (show (1#64 : Addr) ≠ 0#64 by decide), hh] using hp₃
      obtain ⟨v, s₄, es, hr, hn, ha₄, hf₄, hm₄, hv₄, hp₄, ho₄, hg₄⟩ := extraRun he hf₃ ha₃ hnext
      have hpre := hpre.append h₃ |>.append (hn ▸ ExecutedPrefix.direct hr)
      have hmem := hmem.trans hm₃ |>.trans (OffScratch.ofMem hm₄)
      have hextra : RunEvents base u v (extraEvents base m a frame) := .direct ho₄ (by
        intro x hx
        simp only [extraEvents, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact wrapperRow h.window (by cases a.preset <;> decide) _ _ _)

      by_cases hz₃ : extraCount m a = 0
      · rw [ite_eq_left hz₃] at hp₄
        obtain ⟨w, f, n, hs, hn, ha, hf, hmf, hvf, hpf, hof, hgf⟩ := finishScans he hf₄ ha₄ hp₄
        refine ⟨w, f, _, hpre.append hs, ?_, ha, hf, hmem.trans hmf, ?_, hpf, ?_, ((((hg₁.trans hgg).trans hg₂).trans hg₃).trans hg₄).trans hgf⟩
        · simp only [Scan.length]
          omega
        · simpa only [hd, hz₁, hz₂, hz₃, true_and] using hvf
        · simpa only [coreEvents, hz₁, hz₂, hz₃, ite_true] using
            (ho₁.append hog).append ((ho₂.append ho₃).append (hextra.append hof))
      · rw [ite_eq_right hz₃] at hp₄
        obtain ⟨w, f, hs, ha, hf, hmf, hvf, hpf, hof, hgf⟩ := skipScans hf₄ ha₄ hp₄ hv₄
        exact ⟨w, f, _, hpre.append hs, by decide, ha, hf, hmem.trans hmf,
          by simpa only [hd, hz₁, hz₂, hz₃, true_and, false_and, ite_false] using hvf, hpf,
          by simpa only [coreEvents, hz₁, hz₂, hz₃, ite_true, ite_false] using
            (ho₁.append hog).append ((ho₂.append ho₃).append (hextra.append hof)),
          ((((hg₁.trans hgg).trans hg₂).trans hg₃).trans hg₄).trans hgf⟩
    · rw [ite_eq_right hz₂] at hv₂
      obtain ⟨u, s₃, h₃, ha₃, hf₃, hm₃, hv₃, hp₃, ho₃, hg₃⟩ := applyGate hf₂ ha₂ .words hp₂' 0#64 hv₂
      have hnext : s₃.pc = base+addr (gateAt a.preset .shared) := by
        simpa only [ite_true, gateTarget, gateAt] using hp₃
      obtain ⟨w, f, hs, ha, hf, hmf, hvf, hpf, hof, hgf⟩ := skipScans hf₃ ha₃ hnext hv₃
      exact ⟨w, f, _, (hpre.append h₃).append hs, by decide, ha, hf, (hmem.trans hm₃).trans hmf,
        by simpa only [hd, hz₁, hz₂, true_and, false_and, ite_false] using hvf, hpf,
        by simpa only [coreEvents, hz₁, hz₂, ite_true, ite_false] using
          (ho₁.append hog).append ((ho₂.append ho₃).append hof), (((hg₁.trans hgg).trans hg₂).trans hg₃).trans hgf⟩
  · rw [ite_eq_right hz₁] at hv₁
    obtain ⟨u, s₂, h₂, ha₂, hf₂, hm₂, hv₂, hp₂, ho₂, hg₂⟩ := applyGate hf₁ ha₁ .packed hp₁' 0#64 hv₁
    have hnext : s₂.pc = base+addr (gateAt a.preset .shared) := by
      simpa only [ite_true, gateAt, gateTarget] using hp₂
    obtain ⟨w, f, hs, ha, hf, hmf, hvf, hpf, hof, hgf⟩ := skipScans hf₂ ha₂ hnext hv₂
    exact ⟨w, f, _, (h₁.append h₂).append hs, by decide, ha, hf, (hm₁.trans hm₂).trans hmf,
      by simpa only [hd, hz₁, false_and, ite_false] using hvf, hpf,
      by simpa only [coreEvents, hz₁, ite_false] using (ho₁.append ho₂).append hof, (hg₁.trans hg₂).trans hgf⟩

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
