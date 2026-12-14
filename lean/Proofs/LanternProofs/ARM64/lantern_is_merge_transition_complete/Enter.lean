import LanternProofs.ARM64.lantern_is_merge_transition_complete.Header

/-! Join the independent state PartRef borrow and the complete caller frame. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

def entryTrace (e : Env) (a : Args) : List Event :=
  (spillTrace e ++ offsetTrace e a.preset) ++ headerTrace e a

theorem establishFrame {e m a} (he : Entry m a) (ha : Admit e m a) :
    ∃ f ev, Prefix e e.state f ev ∧ ev.length ≤ 13 ∧ InFrame e m a f ∧
      f.pc = wrapperPC e (scanOffset a.preset .packed) ∧ SavedWords e f 12 ∧
      f.mem.read64 (addr (outSlot e)) = addr a.out ∧ ev = entryTrace e a := by
  obtain ⟨s, es, hs, hlen, hp, hss, hse⟩ := spill ha
  cases h : a.preset with
  | mainnet =>
    obtain ⟨t, et, ht, hlt, hpt, hst, _, hreg, hte⟩ := mainOffset ha hss hp h
    have hp' : t.pc = wrapperPC e (atMain a.preset 0x28) := by rw [h]; exact hpt
    obtain ⟨f, ef, hf, hlf, hpf, hsf, hm, hfe⟩ := headerRun he ha hst hp' (fun _ => hreg)
    refine ⟨f, _, (hs.append ht).append hf, by simp [hlen, hlt, hlf], hsf, by simpa only [h] using hpf, ?_, ?_, ?_⟩
    · intro k hk
      rw [hm, hst.saved _ hk]
    · rw [hm, hst.out]
    · rw [hse, hte, hfe, entryTrace]
  | minimal =>
    have hp' : s.pc = wrapperPC e (atMain a.preset 0x28) := by rw [h]; exact hp
    obtain ⟨f, ef, hf, hlf, hpf, hsf, hm, hfe⟩ := headerRun he ha hss hp' (by rw [h]; intro h; cases h)
    refine ⟨f, _, hs.append hf, by simp [hlen, hlf], hsf, by simpa only [h] using hpf, ?_, ?_, ?_⟩
    · intro k hk
      rw [hm, hss.saved _ hk]
    · rw [hm, hss.out]
    · rw [hse, hfe, entryTrace, h]
      rfl

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
