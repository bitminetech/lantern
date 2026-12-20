import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Copy

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 10000000

abbrev copyPC (e : Setup) := if e.pr = .mainnet then 48 else 46

def copyLog (e : Setup) :=
  [ev e (copyPC e+0) (rd (srcAt e 0) 8 ++ rd (srcAt e 0+8) 8),
    ev e (copyPC e+1) (wr (dstAt e 3) 8 ++ wr (dstAt e 3+8) 8),
    ev e (copyPC e+2) (rd (srcAt e 2) 8 ++ rd (srcAt e 2+8) 8),
    ev e (copyPC e+3) (wr (dstAt e 5) 8 ++ wr (dstAt e 5+8) 8),
    ev e (copyPC e+4) (rd (srcAt e 4) 8 ++ rd (srcAt e 4+8) 8),
    ev e (copyPC e+5) (wr (dstAt e 7) 8 ++ wr (dstAt e 7+8) 8),
    ev e (copyPC e+6) (rd (srcAt e 6) 8 ++ rd (srcAt e 6+8) 8),
    ev e (copyPC e+7) (wr (dstAt e 9) 8 ++ wr (dstAt e 9+8) 8),
    ev e (copyPC e+8) (rd (srcAt e 8) 8 ++ rd (srcAt e 8+8) 8),
    ev e (copyPC e+9) (wr (dstAt e 11) 8 ++ wr (dstAt e 11+8) 8),
    ev e (copyPC e+10) (rd (srcAt e 10) 8 ++ rd (srcAt e 10+8) 8),
    ev e (copyPC e+11) (wr (dstAt e 13) 8 ++ wr (dstAt e 13+8) 8)]

theorem copyKey (ha : Admitted e m a) (hc : Cache m a)
    {b₀ : Lantern.Reference.Memory} {s0 : State}
    (h0 : Ready e (copyPC e) s0) (d0 : Filling e m a b₀ s0.mem.read8 3)
    (sp0 : s0.sp = addr (frame e)) (src0 : get s0 2 = addr (area e))
    (dst0 : get s0 9 = addr (area e+96)) :
    ∃ t, Ready e (copyPC e+12) t ∧ Segment e s0 t (copyLog e) ∧
      Filling e m a b₀ t.mem.read8 15 ∧ t.sp = s0.sp ∧ ∀ k, k < 31 → k ≠ 10 → k ≠ 11 → get t k = get s0 k := by
  obtain ⟨s1,h1,l1,d1,q1,r1⟩ := copyStep (j := 0) ha hc h0 d0 (by decide)
    sp0 src0 dst0 (by unfold copyPC;cases e.pr <;> decide)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
  have sp1 := q1.trans sp0
  have src1 := (r1 2 (by decide) (by decide) (by decide)).trans src0
  have dst1 := (r1 9 (by decide) (by decide) (by decide)).trans dst0
  obtain ⟨s2,h2,l2,d2,q2,r2⟩ := copyStep (j := 2) ha hc h1 d1 (by decide)
    sp1 src1 dst1 (by unfold copyPC;cases e.pr <;> decide)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
  have sp2 := q2.trans sp1
  have src2 := (r2 2 (by decide) (by decide) (by decide)).trans src1
  have dst2 := (r2 9 (by decide) (by decide) (by decide)).trans dst1
  obtain ⟨s3,h3,l3,d3,q3,r3⟩ := copyStep (j := 4) ha hc h2 d2 (by decide)
    sp2 src2 dst2 (by unfold copyPC;cases e.pr <;> decide)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
  have sp3 := q3.trans sp2
  have src3 := (r3 2 (by decide) (by decide) (by decide)).trans src2
  have dst3 := (r3 9 (by decide) (by decide) (by decide)).trans dst2
  obtain ⟨s4,h4,l4,d4,q4,r4⟩ := copyStep (j := 6) ha hc h3 d3 (by decide)
    sp3 src3 dst3 (by unfold copyPC;cases e.pr <;> decide)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
  have sp4 := q4.trans sp3
  have src4 := (r4 2 (by decide) (by decide) (by decide)).trans src3
  have dst4 := (r4 9 (by decide) (by decide) (by decide)).trans dst3
  obtain ⟨s5,h5,l5,d5,q5,r5⟩ := copyStep (j := 8) ha hc h4 d4 (by decide)
    sp4 src4 dst4 (by unfold copyPC;cases e.pr <;> decide)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
  have sp5 := q5.trans sp4
  have src5 := (r5 2 (by decide) (by decide) (by decide)).trans src4
  have dst5 := (r5 9 (by decide) (by decide) (by decide)).trans dst4
  obtain ⟨s6,h6,l6,d6,q6,r6⟩ := copyStep (j := 10) ha hc h5 d5 (by decide)
    sp5 src5 dst5 (by unfold copyPC;cases e.pr <;> decide)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
    (by unfold inst opAt copyPC;cases e.pr <;> rfl)
  refine ⟨_,h6,(((((l1.join l2).join l3).join l4).join l5).join l6),d6,?_⟩
  refine ⟨q6.trans (q5.trans (q4.trans (q3.trans (q2.trans (q1))))),?_⟩
  intro k hk n₁ n₂
  exact (r6 k hk n₁ n₂).trans
    ((r5 k hk n₁ n₂).trans
    ((r4 k hk n₁ n₂).trans
    ((r3 k hk n₁ n₂).trans
    ((r2 k hk n₁ n₂).trans
    ((r1 k hk n₁ n₂))))))

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
