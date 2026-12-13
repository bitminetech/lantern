import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Core

/-! Run the linked frame setup and PartRef read before the first span test. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem scratchDisjointSave (j : Fin 12) :
    Apart (8*savedIndex j) 8 8 8 ∧ Apart (8*savedIndex j) 8 16 8 := by
  unfold Apart
  decide +revert

theorem savedOutsideScratch {orig s t : CPU} {frame : Nat} (hf : Fits frame 128)
    (h : SavedFrame orig frame 12 s) (hm : OffScratch frame s t) :
    SavedFrame orig frame 12 t := by
  intro j hj
  rw [← h j hj]
  have hslot : Fits (frame+8*savedIndex j) 8 :=
    stepSlotFits hf (saveWordAt .mainnet j).2.2.2.2.1
  rw [read64Mem_eq_ofNat_u64At _ _ hslot, read64Mem_eq_ofNat_u64At _ _ hslot]
  congr 1
  apply AllZero.readLE_agree
  intro k hk
  have hq := within_addr hslot hk
  have ⟨h₁,h₂⟩ := scratchDisjointSave j
  unfold Apart at h₁ h₂
  unfold Within at hq
  exact hm _ (fun t => by unfold Within at t; omega) (fun t => by unfold Within at t; omega)

theorem keepLeaf {base m a frame start} {t : CPU} (ha : FrameEntry base m a frame start)
    (h : ∀ q, ¬Within frame 128 q → t.mem q = m q) :
    lantern_all_zero.Placed ramWindowPred (leafBase base) t.mem := by
  obtain ⟨hw, h₁, h₂, h₃⟩ := ha.leafPlaced
  refine ⟨hw, h₁, ?_, h₃⟩
  intro i hi
  rw [h _ (fun hc => (ha.imageApart _ hc).1 (imageOffset hw hi)), ← ha.memory]
  exact h₂ i hi

def entryEvents (base : Addr) (a : Args) (frame : Nat) : List Event :=
  (([row base (addr (frame+128)) 0] ++ saveEvents base frame 12 (by decide)) ++
    [row base (addr frame) 0x1a]) ++ headerEvents base a frame

theorem savePC {base frame p} (win : RAMWindow base ((linkedBytes p).size+2))
    (n : Nat) (hn : n ≤ 12) : ∀ ev ∈ saveEvents base frame n hn, wrapperPC base ev := by
  induction n with
  | zero => intro ev h; cases h
  | succ n ih =>
    intro ev h
    rcases List.mem_append.mp h with h | h
    · exact ih (by omega) ev h
    · have hh := List.mem_singleton.mp h
      subst ev
      let j : Fin 12 := ⟨n, by omega⟩
      have hz := (saveWordAt p j).2.2.1
      exact wrapperRow win (by dsimp [j] at hz; omega) _ _ _

theorem entryPC {base a frame} (win : RAMWindow base ((linkedBytes a.preset).size+2)) :
    ∀ ev ∈ entryEvents base a frame, wrapperPC base ev := by
  intro ev h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · have hh := List.mem_singleton.mp h
        subst ev
        exact wrapperRow win (by omega) _ _ _
      · exact savePC win 12 (by decide) ev h
    · have hh := List.mem_singleton.mp h
      subst ev
      exact wrapperRow win (by cases a.preset <;> decide) _ _ _
  · simp only [headerEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact wrapperRow win (by cases a.preset <;> decide) _ _ _

theorem enter {base m a frame sm s} (he : Entry m a) (ha : FrameEntry base m a frame s)
    (h : Active base a.preset sm s) (hp : s.pc = base) :
    ∃ u f, ExecutedPrefix base m a frame sm u 19 ∧
      Active base a.preset u f ∧ ScanFrame base m a frame f ∧
      SavedFrame s frame 12 f ∧ f.pc = base+addr (stageAt a.preset .packed) ∧
      RunEvents base sm u (entryEvents base a frame) ∧ StableRegs s f := by
  obtain ⟨u, t, hr, ht, hp₁, hs₁, hm₁, hg₁, ho₁⟩ := openStack h ha hp
  obtain ⟨v, w, is, hw, hl, hv, hp₂, hg₂, hsave, hm₂, ho₂⟩ := saveFrame ha ht hs₁ 12 (by decide) hp₁
  obtain ⟨z, b, i, hb, hz, hp₃, hm₃, hg₃, ho, ho₃⟩ := offsetRun hv hp₂
  have hm₄ : ∀ q, ¬Within frame 128 q → b.mem q = m q := by
    intro q hq
    rw [hm₃, hm₂ _ hq, hm₁, ha.memory]
  have hstate : b.reg 10#5 = addr a.state :=
    (hg₃ _ (by decide)).trans ((hg₂ _).trans ((hg₁ _ (by decide)).trans ha.stateArg))
  have hbsp : b.reg 2#5 = addr frame :=
    (hg₃ _ (by decide)).trans ((hg₂ _).trans hs₁)
  obtain ⟨x, f, hs, hf, hlen, hx, hpc, hmem, hh, hkeep, ho₄⟩ := headerTail he ha hz hp₃ hstate hbsp ho hm₄
  rw [hg₂, hs₁] at ho₃
  have hframe : ∀ q, ¬Within frame 128 q → f.mem q = m q := by
    intro q hq
    rw [hmem, hm₄ _ hq]
  have hsp : f.reg 2#5 = addr frame :=
    (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans
      ((hg₃ _ (by decide)).trans ((hg₂ _).trans hs₁))
  have hsave' : SavedFrame s frame 12 f := by
    intro j hj
    rw [hmem, hm₃, hsave _ hj, hg₁]
    have h : ∀ j : Fin 12, savedRegister j ≠ 2#5 := by decide
    exact h j
  have r₁ : ExecutedPrefix base m a frame sm u 1 := .direct (.next hr (.done _))
  have r₂ : ExecutedPrefix base m a frame u v 12 := hl ▸ (ExecutedPrefix.direct hw)
  have r₃ : ExecutedPrefix base m a frame v z 1 := .direct (.next hb (.done _))
  have r₄ : ExecutedPrefix base m a frame z x 5 := hlen ▸ (ExecutedPrefix.direct hf)
  refine ⟨x, f, ((r₁.append r₂).append r₃).append r₄, hx,
    ⟨hh, hsp, ha.aligned, ha.room, ha.fits, ha.frameApart, ha.imageApart, ha.readPerm, keepLeaf ha hframe, hframe⟩,
    hsave', hpc, .direct (((ho₁.append ho₂).append ho₃).append ho₄) (entryPC h.window), ?_⟩
  intro r hr
  exact (hkeep r (stableNot hr (by decide)) (stableNot hr (by decide))
    (stableNot hr (by decide)) (stableNot hr (by decide))).trans
    ((hg₃ r (stableNot hr (by decide))).trans ((hg₂ r).trans (hg₁ r (stableNot hr (by decide)))))

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
