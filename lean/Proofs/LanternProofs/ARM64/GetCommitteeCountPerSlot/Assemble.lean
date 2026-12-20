import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Arrange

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


attribute [local irreducible] count seed answer total stride
set_option maxHeartbeats 8000000

def startQueryLog (e : Setup) (a : Args) :=
  [ev e (beforeCopy e 25),
    ev e (beforeCopy e 26) (rd (a.epoch) 8),
    ev e (beforeCopy e 27),
    ev e (beforeCopy e 28),
    ev e (beforeCopy e 29),
    ev e (beforeCopy e 30) (wr (area e+96+8*0) 8 ++ wr (area e+96+8*0+8) 8),
    ev e (beforeCopy e 31),
    ev e (beforeCopy e 32) (wr (area e+96+8*2) 8)]

theorem startQuery (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    {s0 : State} (h0 : Ready e (beforeCopy e 25) s0) (base : Anchor e a s0)
    (before : Before (stack e.env) m s0.mem.read8) :
    ∃ t, Ready e (copyPC e) t ∧ Segment e s0 t (startQueryLog e a) ∧
      Anchor e a t ∧ get t 0 = addr (a.cache) ∧
      get t 2 = addr (area e) ∧
      get t 9 = addr (area e+96) ∧
      Filling e m a s0.mem.read8 t.mem.read8 3 := by
  obtain ⟨s1,h1,l1,v1,r1,m1,p1⟩ := exec40 ha h0 (base.sp)
  have input := (epochInput he)
  have val : u64At s1.mem.read8 (a.epoch) = u64At m a.epoch := by
    rw [m1]
    exact input.agree (space ha) before
  have loc : get s1 20 + addr 0 = addr (a.epoch) := by
    rw [(r1 20 (by decide) (by decide)).trans (base.ep),← BitVec.ofNat_add]
    rfl
  obtain ⟨s2,h2,l2,v2,r2,m2,p2⟩ := readAt ha h1 (by unfold beforeCopy;cases e.pr <;> decide)
    1 20 0 (by decide) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) (p1.trans (base.sp)) (inRead ha h1 input.fit input.readable) loc _ val
  have keep2_19 := (r2 19 (by decide) (by decide)).trans ((r1 19 (by decide) (by decide)).trans (base.state))
  have keep2_20 := (r2 20 (by decide) (by decide)).trans ((r1 20 (by decide) (by decide)).trans (base.ep))
  have keep2_24 := (r2 24 (by decide) (by decide)).trans ((r1 24 (by decide) (by decide)).trans (base.cache))
  have keep2_22 := (r2 22 (by decide) (by decide)).trans ((r1 22 (by decide) (by decide)).trans (base.out))
  have keep2_18 := (r2 18 (by decide) (by decide)).trans ((r1 18 (by decide) (by decide)).trans (base.k18))
  obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := exec42 ha h2 (p2.trans (p1.trans (base.sp)))
  have z3 : get s3 2 = addr (area e) := by
    rw [v3,p2.trans (p1.trans (base.sp))]
    exact (BitVec.ofNat_add ..).symm
  have keep3_0 := (r3 0 (by decide) (by decide)).trans ((r2 0 (by decide) (by decide)).trans (v1.trans (base.cache)))
  obtain ⟨s4,h4,l4,v4,r4,m4,p4⟩ := exec43 ha h3 (p3.trans (p2.trans (p1.trans (base.sp))))
  have z4 : get s4 9 = addr (area e+96) := by
    rw [v4,p3.trans (p2.trans (p1.trans (base.sp)))]
    exact (BitVec.ofNat_add ..).symm
  have keep4_19 := (r4 19 (by decide) (by decide)).trans ((r3 19 (by decide) (by decide)).trans (keep2_19))
  have keep4_20 := (r4 20 (by decide) (by decide)).trans ((r3 20 (by decide) (by decide)).trans (keep2_20))
  have keep4_24 := (r4 24 (by decide) (by decide)).trans ((r3 24 (by decide) (by decide)).trans (keep2_24))
  have keep4_22 := (r4 22 (by decide) (by decide)).trans ((r3 22 (by decide) (by decide)).trans (keep2_22))
  have keep4_18 := (r4 18 (by decide) (by decide)).trans ((r3 18 (by decide) (by decide)).trans (keep2_18))
  obtain ⟨s5,h5,l5,v5,r5,m5,p5⟩ := exec44 ha h4 (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))
  have keep5_0 := (r5 0 (by decide) (by decide)).trans ((r4 0 (by decide) (by decide)).trans (keep3_0))
  have keep5_1 := (r5 1 (by decide) (by decide)).trans ((r4 1 (by decide) (by decide)).trans ((r3 1 (by decide) (by decide)).trans (v2)))
  have mem : s5.mem = s0.mem := by rw [m5,m4,m3,m2,m1]
  have draft₀ : Filling e m a s0.mem.read8 s5.mem.read8 0 := by rw [mem];exact Filling.start ha before
  have loc6 : get s5 9 + addr 0 = addr (area e+96+8*0) := by
    rw [(r5 9 (by decide) (by decide)).trans (z4),← BitVec.ofNat_add]
  obtain ⟨s6,tmp,h6,l6,w6,second,r6,p6⟩ := storeBoth ha h5 (by unfold beforeCopy;cases e.pr <;> decide)
    (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))) 10 1 (r 9) 0 (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) rfl loc6
    (by unfold area;omega) (by unfold area;omega) (payloadLt (b := s0.mem.read8) (q := area e) (i := 0) hc)
    (payloadLt (b := s0.mem.read8) (q := area e) (i := 1) hc) (v5) (keep5_1)
  have part6 := (draft₀.push ha w6 (by decide)).push ha second (by decide)
  have keep6_2 := (r6 2).trans ((r5 2 (by decide) (by decide)).trans ((r4 2 (by decide) (by decide)).trans (z3)))
  obtain ⟨s7,h7,l7,v7,r7,m7,p7⟩ := exec46 ha h6 (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))))
  have keep7_19 := (r7 19 (by decide) (by decide)).trans ((r6 19).trans ((r5 19 (by decide) (by decide)).trans (keep4_19)))
  have keep7_20 := (r7 20 (by decide) (by decide)).trans ((r6 20).trans ((r5 20 (by decide) (by decide)).trans (keep4_20)))
  have keep7_24 := (r7 24 (by decide) (by decide)).trans ((r6 24).trans ((r5 24 (by decide) (by decide)).trans (keep4_24)))
  have keep7_22 := (r7 22 (by decide) (by decide)).trans ((r6 22).trans ((r5 22 (by decide) (by decide)).trans (keep4_22)))
  have keep7_18 := (r7 18 (by decide) (by decide)).trans ((r6 18).trans ((r5 18 (by decide) (by decide)).trans (keep4_18)))
  have keep7_9 := (r7 9 (by decide) (by decide)).trans ((r6 9).trans ((r5 9 (by decide) (by decide)).trans (z4)))
  have d8 : Filling e m a s0.mem.read8 s7.mem.read8 2 := by rw [m7];exact part6
  have loc8 : get s7 9 + addr 16 = addr (area e+96+8*2) := by
    rw [keep7_9,← BitVec.ofNat_add]
  obtain ⟨s8,h8,l8,w8,r8,p8⟩ := dataWrite ha h7 (by unfold beforeCopy;cases e.pr <;> decide) (p7.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp))))))))
    (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameWrite ha h7 (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega))
    10 9 16 (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) loc8 (payloadLt (b := s0.mem.read8) (q := area e) (i := 2) hc) (v7)
  have part8 := (d8.push ha w8 (by decide))
  have next : Anchor e a s8 :=
    ⟨p8.trans (p7.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))))),
      (r8 19).trans (keep7_19),
      (r8 20).trans (keep7_20),
      (r8 24).trans (keep7_24),
      (r8 22).trans (keep7_22),
      (r8 18).trans (keep7_18)⟩
  rw [show (copyPC e) = (beforeCopy e 32)+1 by
    unfold copyPC beforeCopy;cases e.pr <;> rfl]
  refine ⟨_,h8,(((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8),next,
    ((r8 0).trans ((r7 0 (by decide) (by decide)).trans ((r6 0).trans (keep5_0)))),
    ((r8 2).trans ((r7 2 (by decide) (by decide)).trans (keep6_2))),
    ((r8 9).trans (keep7_9)),?_⟩
  exact part8

def endQueryLog (e : Setup) (a : Args) :=
  [ev e (beforeCopy e 45) (rd (a.cache+8) 8),
    ev e (beforeCopy e 46),
    ev e (beforeCopy e 47),
    ev e (beforeCopy e 48) (wr (area e+96+8*15) 8),
    ev e (beforeCopy e 49),
    ev e (beforeCopy e 50) (wr (area e+232) 8),
    ev e (beforeCopy e 51),
    ev e (beforeCopy e 52)]

theorem endQuery (ha : Admitted e m a) (hc : Cache m a)
    {s0 : State} (h0 : Ready e (beforeCopy e 45) s0) (base : Anchor e a s0)
    {b₀ : Lantern.Reference.Memory} (draft : Filling e m a b₀ s0.mem.read8 15)
    (key : Key m b₀ a (area e)) (src : get s0 0 = addr a.cache)
    (dst : get s0 9 = addr (area e+96)) :
    ∃ t, Ready e (findPC e) t ∧ Segment e s0 t (endQueryLog e a) ∧
      Anchor e a t ∧ get t 0 = addr (a.cache+24) ∧
      get t 1 = addr (area e+96) ∧
      get t 2 = addr (area e+224) ∧
      Before (stack e.env) m t.mem.read8 ∧ SameBytes b₀ t.mem.read8 (frame e+0) 96 ∧
      Query m t.mem.read8 a (area e+96) ∧ u64At t.mem.read8 (area e+232) = a.cache+24 := by
  have input := (capacityInput hc)
  have val : u64At s0.mem.read8 (a.cache+8) = a.capacity := by
    exact input.agree (space ha) draft.before
  have loc : get s0 0 + addr 8 = addr (a.cache+8) := by
    rw [src,← BitVec.ofNat_add]
  obtain ⟨s1,h1,l1,v1,r1,m1,p1⟩ := readAt ha h0 (by unfold beforeCopy;cases e.pr <;> decide)
    10 0 8 (by decide) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) (base.sp) (inRead ha h0 input.fit input.readable) loc _ val
  obtain ⟨s2,h2,l2,v2,r2,m2,p2⟩ := exec61 ha h1 (p1.trans (base.sp))
  have z2 : get s2 10 = (addr a.capacity <<< (3 : Nat)) := by
    rw [v2,v1]
  have keep2_19 := (r2 19 (by decide) (by decide)).trans ((r1 19 (by decide) (by decide)).trans (base.state))
  have keep2_20 := (r2 20 (by decide) (by decide)).trans ((r1 20 (by decide) (by decide)).trans (base.ep))
  have keep2_24 := (r2 24 (by decide) (by decide)).trans ((r1 24 (by decide) (by decide)).trans (base.cache))
  have keep2_22 := (r2 22 (by decide) (by decide)).trans ((r1 22 (by decide) (by decide)).trans (base.out))
  have keep2_18 := (r2 18 (by decide) (by decide)).trans ((r1 18 (by decide) (by decide)).trans (base.k18))
  obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := exec62 ha h2 (p2.trans (p1.trans (base.sp)))
  have z3 : get s3 10 = addr (stride a) := by
    rw [v3,z2]
    exact strideShift a
  have keep3_0 := (r3 0 (by decide) (by decide)).trans ((r2 0 (by decide) (by decide)).trans ((r1 0 (by decide) (by decide)).trans (src)))
  have keep3_9 := (r3 9 (by decide) (by decide)).trans ((r2 9 (by decide) (by decide)).trans ((r1 9 (by decide) (by decide)).trans (dst)))
  have mem : s3.mem = s0.mem := by rw [m3,m2,m1]
  have draft₀ : Filling e m a b₀ s3.mem.read8 15 := by rw [mem];exact draft
  have loc4 : get s3 9 + addr 120 = addr (area e+96+8*15) := by
    rw [keep3_9,← BitVec.ofNat_add]
  obtain ⟨s4,h4,l4,w4,r4,p4⟩ := dataWrite ha h3 (by unfold beforeCopy;cases e.pr <;> decide) (p3.trans (p2.trans (p1.trans (base.sp))))
    (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameWrite ha h3 (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega))
    10 9 120 (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) loc4 (payloadLt (b := b₀) (q := area e) (i := 15) hc) (z3)
  have part4 := (draft₀.push ha w4 (by decide))
  obtain ⟨s5,h5,l5,v5,r5,m5,p5⟩ := exec64 ha h4 (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))
  have z5 : get s5 0 = addr (a.cache+24) := by
    rw [v5,(r4 0).trans (keep3_0)]
    exact (BitVec.ofNat_add ..).symm
  have keep5_19 := (r5 19 (by decide) (by decide)).trans ((r4 19).trans ((r3 19 (by decide) (by decide)).trans (keep2_19)))
  have keep5_20 := (r5 20 (by decide) (by decide)).trans ((r4 20).trans ((r3 20 (by decide) (by decide)).trans (keep2_20)))
  have keep5_24 := (r5 24 (by decide) (by decide)).trans ((r4 24).trans ((r3 24 (by decide) (by decide)).trans (keep2_24)))
  have keep5_22 := (r5 22 (by decide) (by decide)).trans ((r4 22).trans ((r3 22 (by decide) (by decide)).trans (keep2_22)))
  have keep5_18 := (r5 18 (by decide) (by decide)).trans ((r4 18).trans ((r3 18 (by decide) (by decide)).trans (keep2_18)))
  have d6 : Filling e m a b₀ s5.mem.read8 16 := by rw [m5];exact part4
  have loc6 : get s5 9 + addr 136 = addr (area e+232) := by
    rw [(r5 9 (by decide) (by decide)).trans ((r4 9).trans (keep3_9)),← BitVec.ofNat_add]
  obtain ⟨s6,h6,l6,w6,r6,p6⟩ := dataWrite ha h5 (by unfold beforeCopy;cases e.pr <;> decide) (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp))))))
    (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameWrite ha h5 (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega))
    0 9 136 (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) loc6 hc.strideBound.2 (z5)
  obtain ⟨orig,sv,query,pointer⟩ := d6.seal ha w6 key
  obtain ⟨s7,h7,l7,v7,r7,m7,p7⟩ := exec66 ha h6 (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))))
  have keep7_9 := (r7 9 (by decide) (by decide)).trans ((r6 9).trans ((r5 9 (by decide) (by decide)).trans ((r4 9).trans (keep3_9))))
  have keep7_10 := (r7 10 (by decide) (by decide)).trans ((r6 10).trans ((r5 10 (by decide) (by decide)).trans ((r4 10).trans (z3))))
  have keep7_1 := v7.trans ((r6 9).trans ((r5 9 (by decide) (by decide)).trans ((r4 9).trans (keep3_9))))
  obtain ⟨s8,h8,l8,v8,r8,m8,p8⟩ := exec67 ha h7 (p7.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp))))))))
  have z8 : get s8 2 = addr (area e+224) := by
    rw [v8,keep7_9]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s8 :=
    ⟨p8.trans (p7.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans (base.sp)))))))),
      (r8 19 (by decide) (by decide)).trans ((r7 19 (by decide) (by decide)).trans ((r6 19).trans (keep5_19))),
      (r8 20 (by decide) (by decide)).trans ((r7 20 (by decide) (by decide)).trans ((r6 20).trans (keep5_20))),
      (r8 24 (by decide) (by decide)).trans ((r7 24 (by decide) (by decide)).trans ((r6 24).trans (keep5_24))),
      (r8 22 (by decide) (by decide)).trans ((r7 22 (by decide) (by decide)).trans ((r6 22).trans (keep5_22))),
      (r8 18 (by decide) (by decide)).trans ((r7 18 (by decide) (by decide)).trans ((r6 18).trans (keep5_18)))⟩
  rw [show (findPC e) = (beforeCopy e 52)+1 by
    unfold findPC findSite beforeCopy;cases e.pr <;> rfl]
  have rest : s8.mem = s6.mem := by rw [m8,m7]
  refine ⟨_,h8,(((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8),next,
    ((r8 0 (by decide) (by decide)).trans ((r7 0 (by decide) (by decide)).trans ((r6 0).trans (z5)))),
    ((r8 1 (by decide) (by decide)).trans (keep7_1)),
    (z8),?_⟩
  rw [rest];exact ⟨orig,sv,query,pointer⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
