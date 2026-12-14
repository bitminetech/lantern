import LanternProofs.X86_64.lantern_node_pending.Trace

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem observedAllowed {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (c : Complete e m a) (w : Bool) (x : Val)
    (hx : x ∈ dataBytes e w (observe e.cpu ((path e m a).map Prod.snd))) :
    if w then writable m a x else readable m a x := by
  unfold dataBytes at hx
  rw [c.walked.accesses] at hx
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, addressIn⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, sameWrite⟩ := List.mem_filter.mp hd
  simp only [accesses, List.mem_append, List.mem_singleton] at hd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp addressIn
  rcases hd with (h | h) | rfl
  · cases ha : active a.fork
    · simp [kindReads, ha] at h
    · simp only [kindReads, ha, ite_true, List.mem_singleton] at h
      subst d
      have reg := within_of_add he.kindFits (List.mem_range.mp hj)
      have hw : w = false := by simpa using sameWrite
      simp [hw, readable, reg]
  · cases hs : selected m a with
    | none => simp [hs] at h
    | some k =>
      rw [hs, List.mem_append] at h
      rcases h with hr | hw
      · by_cases hn : k = .builderPayments
        · simp [descriptorReads, hn] at hr
        · simp only [descriptorReads, hn, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
          have hf := descriptor_fits a.preset a.fork k (select_some hs).2 hn
          have hsize := he.sizeWithinExtent
          have hfixed := he.fixedFits
          have region (off : Nat) (ho : off ≤ 8) (hj : j < 8) :
              readable m a (addr (a.state + field a.preset a.fork k + off) + addr j) := by
            apply Or.inl
            have hb : field a.preset a.fork k + off + j < a.stateBytes := by omega
            simpa only [Nat.add_assoc, ← BitVec.ofNat_add] using within_of_add he.stateFits hb
          rcases hr with rfl | rfl
          · have hw : w = false := by simpa using sameWrite
            simpa only [hw, Bool.false_eq_true, ite_false, Nat.add_zero] using region 0 (by decide) (List.mem_range.mp hj)
          · have hw : w = false := by simpa using sameWrite
            simpa only [hw, Bool.false_eq_true, ite_false, Nat.add_zero] using region 8 (by decide) (List.mem_range.mp hj)
      · simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hw
        have region (off : Nat) (ho : off ≤ 16) (hj : j < 8) :
            writable m a (addr (a.out + off) + addr j) := by
          have hf : off + j < outBytes := by unfold outBytes; omega
          simpa only [writable, Nat.add_assoc, ← BitVec.ofNat_add] using within_of_add he.outFits hf
        rcases hw with rfl | rfl | rfl
        · have htrue : w = true := by simpa using sameWrite
          simpa only [htrue, ite_true, Nat.add_zero] using region 0 (by decide) (List.mem_range.mp hj)
        · have htrue : w = true := by simpa using sameWrite
          simpa only [htrue, ite_true, Nat.add_zero] using region 8 (by decide) (List.mem_range.mp hj)
        · have htrue : w = true := by simpa using sameWrite
          simpa only [htrue, ite_true, Nat.add_zero] using region 16 (by decide) (List.mem_range.mp hj)
  · have present : stack e ((returnRead e).address + addr j) :=
      returnSlotStack ha.1 (List.mem_range.mp hj)
    simp [present] at exposed

end Lantern.Proofs.X86_64.lantern_node_pending
