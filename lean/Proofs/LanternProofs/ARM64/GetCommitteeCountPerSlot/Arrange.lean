import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Anchor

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
set_option maxHeartbeats 8000000

def setupSeedLog (e : Setup) :=
  [ev e (beforeCopy e 11),
    ev e (beforeCopy e 12),
    ev e (beforeCopy e 13),
    ev e (beforeCopy e 14),
    ev e (beforeCopy e 15) (wr (area e+32) 4),
    ev e (beforeCopy e 16),
    ev e (beforeCopy e 17)]

theorem setupSeed (ha : Admitted e m a)
    {s0 : State} (h0 : Ready e (beforeCopy e 11) s0) (base : Anchor e a s0)
    (before : Before (stack e.env) m s0.mem.read8) :
    ∃ t, Ready e (seedPC e) t ∧ Segment e s0 t (setupSeedLog e) ∧
      Anchor e a t ∧ get t 0 = addr (a.state) ∧
      get t 1 = addr (a.epoch) ∧
      get t 2 = addr (area e+32) ∧
      get t 3 = addr (area e) ∧
      Before (stack e.env) m t.mem.read8 ∧ Saved e s0 t ∧ u32At t.mem.read8 (area e+32) = 1 := by
  obtain ⟨s1,h1,l1,v1,r1,m1,p1⟩ := exec26 ha h0 (base.sp)
  obtain ⟨s2,h2,l2,v2,r2,m2,p2⟩ := exec27 ha h1 (p1.trans (base.sp))
  have keep2_19 := (r2 19 (by decide) (by decide)).trans ((r1 19 (by decide) (by decide)).trans (base.state))
  have keep2_20 := (r2 20 (by decide) (by decide)).trans ((r1 20 (by decide) (by decide)).trans (base.ep))
  have keep2_24 := (r2 24 (by decide) (by decide)).trans ((r1 24 (by decide) (by decide)).trans (base.cache))
  have keep2_22 := (r2 22 (by decide) (by decide)).trans ((r1 22 (by decide) (by decide)).trans (base.out))
  have keep2_18 := (r2 18 (by decide) (by decide)).trans ((r1 18 (by decide) (by decide)).trans (base.k18))
  obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := exec28 ha h2 (p2.trans (p1.trans (base.sp)))
  have z3 : get s3 2 = addr (area e) := by
    rw [v3,p2.trans (p1.trans (base.sp))]
    exact (BitVec.ofNat_add ..).symm
  have keep3_0 := (r3 0 (by decide) (by decide)).trans ((r2 0 (by decide) (by decide)).trans (v1.trans (base.state)))
  have keep3_1 := (r3 1 (by decide) (by decide)).trans (v2.trans ((r1 20 (by decide) (by decide)).trans (base.ep)))
  obtain ⟨s4,h4,l4,v4,r4,m4,p4⟩ := exec29 ha h3 (p3.trans (p2.trans (p1.trans (base.sp))))
  have keep4_19 := (r4 19 (by decide) (by decide)).trans ((r3 19 (by decide) (by decide)).trans (keep2_19))
  have keep4_20 := (r4 20 (by decide) (by decide)).trans ((r3 20 (by decide) (by decide)).trans (keep2_20))
  have keep4_24 := (r4 24 (by decide) (by decide)).trans ((r3 24 (by decide) (by decide)).trans (keep2_24))
  have keep4_22 := (r4 22 (by decide) (by decide)).trans ((r3 22 (by decide) (by decide)).trans (keep2_22))
  have keep4_18 := (r4 18 (by decide) (by decide)).trans ((r3 18 (by decide) (by decide)).trans (keep2_18))
  have mem : s4.mem = s0.mem := by rw [m4,m3,m2,m1]
  obtain ⟨s5,h5,l5,w,r5,p5⟩ := domainWrite ha h4 (by unfold beforeCopy;cases e.pr <;> decide) (p4.trans (p3.trans (p2.trans (p1.trans (base.sp))))) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) ((r4 2 (by decide) (by decide)).trans (z3)) (v4)
  rw [mem] at w
  obtain ⟨kept,save⟩ := retain (s := s0) (t := s5) ha before (Saved.refl _ _) w (by omega) (by omega)
  obtain ⟨s6,h6,l6,v6,r6,m6,p6⟩ := exec31 ha h5 (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp))))))
  have keep6_0 := (r6 0 (by decide) (by decide)).trans ((r5 0).trans ((r4 0 (by decide) (by decide)).trans (keep3_0)))
  have keep6_1 := (r6 1 (by decide) (by decide)).trans ((r5 1).trans ((r4 1 (by decide) (by decide)).trans (keep3_1)))
  have keep6_2 := (r6 2 (by decide) (by decide)).trans ((r5 2).trans ((r4 2 (by decide) (by decide)).trans (z3)))
  obtain ⟨s7,h7,l7,v7,r7,m7,p7⟩ := exec32 ha h6 (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))))
  have z7 : get s7 2 = addr (area e+32) := by
    rw [v7,keep6_2]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s7 :=
    ⟨p7.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp))))))),
      (r7 19 (by decide) (by decide)).trans ((r6 19 (by decide) (by decide)).trans ((r5 19).trans (keep4_19))),
      (r7 20 (by decide) (by decide)).trans ((r6 20 (by decide) (by decide)).trans ((r5 20).trans (keep4_20))),
      (r7 24 (by decide) (by decide)).trans ((r6 24 (by decide) (by decide)).trans ((r5 24).trans (keep4_24))),
      (r7 22 (by decide) (by decide)).trans ((r6 22 (by decide) (by decide)).trans ((r5 22).trans (keep4_22))),
      (r7 18 (by decide) (by decide)).trans ((r6 18 (by decide) (by decide)).trans ((r5 18).trans (keep4_18)))⟩
  rw [show (seedPC e) = (beforeCopy e 17)+1 by
    unfold seedPC seedSite beforeCopy;cases e.pr <;> rfl]
  have rest : s7.mem = s5.mem := by rw [m7,m6]
  refine ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),next,
    ((r7 0 (by decide) (by decide)).trans (keep6_0)),
    ((r7 1 (by decide) (by decide)).trans (keep6_1)),
    (z7),
    ((r7 3 (by decide) (by decide)).trans (v6.trans ((r5 2).trans ((r4 2 (by decide) (by decide)).trans (z3))))),?_⟩
  unfold Saved;rw [rest];exact ⟨kept,save,w.value⟩

def setupKeyLog (e : Setup) :=
  [ev e (beforeCopy e 20),
    ev e (beforeCopy e 21),
    ev e (beforeCopy e 22)]

theorem setupKey (ha : Admitted e m a)
    {s0 : State} (h0 : Ready e (beforeCopy e 20) s0) (base : Anchor e a s0) :
    ∃ t, Ready e (keyPC e) t ∧ Segment e s0 t (setupKeyLog e) ∧
      Anchor e a t ∧ get t 0 = addr (a.state) ∧
      get t 1 = addr (a.epoch) ∧
      get t 2 = addr (area e) ∧
      t.mem = s0.mem := by
  obtain ⟨s1,h1,l1,v1,r1,m1,p1⟩ := exec35 ha h0 (base.sp)
  obtain ⟨s2,h2,l2,v2,r2,m2,p2⟩ := exec36 ha h1 (p1.trans (base.sp))
  have keep2_19 := (r2 19 (by decide) (by decide)).trans ((r1 19 (by decide) (by decide)).trans (base.state))
  have keep2_20 := (r2 20 (by decide) (by decide)).trans ((r1 20 (by decide) (by decide)).trans (base.ep))
  have keep2_24 := (r2 24 (by decide) (by decide)).trans ((r1 24 (by decide) (by decide)).trans (base.cache))
  have keep2_22 := (r2 22 (by decide) (by decide)).trans ((r1 22 (by decide) (by decide)).trans (base.out))
  have keep2_18 := (r2 18 (by decide) (by decide)).trans ((r1 18 (by decide) (by decide)).trans (base.k18))
  obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := exec37 ha h2 (p2.trans (p1.trans (base.sp)))
  have z3 : get s3 2 = addr (area e) := by
    rw [v3,p2.trans (p1.trans (base.sp))]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s3 :=
    ⟨p3.trans (p2.trans (p1.trans (base.sp))),
      (r3 19 (by decide) (by decide)).trans (keep2_19),
      (r3 20 (by decide) (by decide)).trans (keep2_20),
      (r3 24 (by decide) (by decide)).trans (keep2_24),
      (r3 22 (by decide) (by decide)).trans (keep2_22),
      (r3 18 (by decide) (by decide)).trans (keep2_18)⟩
  rw [show (keyPC e) = (beforeCopy e 22)+1 by
    unfold keyPC keySite beforeCopy;cases e.pr <;> rfl]
  have mem : s3.mem = s0.mem := by rw [m3,m2,m1]
  refine ⟨_,h3,((l1.join l2).join l3),next,
    ((r3 0 (by decide) (by decide)).trans ((r2 0 (by decide) (by decide)).trans (v1.trans (base.state)))),
    ((r3 1 (by decide) (by decide)).trans (v2.trans ((r1 20 (by decide) (by decide)).trans (base.ep)))),
    (z3),?_⟩
  exact mem

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
