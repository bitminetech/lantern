import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Anchor


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def setupSeedLog (e : Setup) :=
  [quiet e (beforeCopy e 38),
    quiet e (beforeCopy e 40),
    quiet e (beforeCopy e 42),
    quiet e (beforeCopy e 44),
    rwEvent e (beforeCopy e 46) true (area e+32) 4,
    quiet e (beforeCopy e 50),
    quiet e (beforeCopy e 52)]

theorem setupSeed (ha : Admitted e m a)
    {u0 : SailMachine} {s0 : CPU} (h0 : Ready e (beforeCopy e 38) u0 s0) (base : Anchor e a s0)
    (before : Before (stack e.env) m s0.mem) :
    ∃ v t, Ready e (seedPC e) v t ∧ Segment e u0 s0 v t (setupSeedLog e) ∧
      Anchor e a t ∧ t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.epoch) ∧
      t.reg 12 = addr (area e+32) ∧
      t.reg 13 = addr (area e) ∧
      Before (stack e.env) m t.mem ∧ Saved e s0 t ∧ u32At t.mem (area e+32) = 1 := by
  obtain ⟨u1,s1,h1,l1,r1⟩ := exec76 ha h0 (base.sp)
  have v1 := r1.value
  have m1 := r1.mem
  obtain ⟨u2,s2,h2,l2,r2⟩ := exec78 ha h1 ((r1.other 2 (by decide)).trans (base.sp))
  have v2 := r2.value
  have m2 := r2.mem
  obtain ⟨u3,s3,h3,l3,r3⟩ := exec80 ha h2 ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have v3 := r3.value
  have m3 := r3.mem
  have keep3_2 := (r3.other 2 (by decide)).trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have keep3_9 := (r3.other 9 (by decide)).trans ((r2.other 9 (by decide)).trans ((r1.other 9 (by decide)).trans (base.state)))
  have keep3_18 := (r3.other 18 (by decide)).trans ((r2.other 18 (by decide)).trans ((r1.other 18 (by decide)).trans (base.ep)))
  have keep3_22 := (r3.other 22 (by decide)).trans ((r2.other 22 (by decide)).trans ((r1.other 22 (by decide)).trans (base.cache)))
  have keep3_20 := (r3.other 20 (by decide)).trans ((r2.other 20 (by decide)).trans ((r1.other 20 (by decide)).trans (base.out)))
  have keep3_3 := (r3.other 3 (by decide)).trans ((r2.other 3 (by decide)).trans ((r1.other 3 (by decide)).trans (base.k3)))
  have keep3_4 := (r3.other 4 (by decide)).trans ((r2.other 4 (by decide)).trans ((r1.other 4 (by decide)).trans (base.k4)))
  have keep3_8 := (r3.other 8 (by decide)).trans ((r2.other 8 (by decide)).trans ((r1.other 8 (by decide)).trans (base.k8)))
  have keep3_27 := (r3.other 27 (by decide)).trans ((r2.other 27 (by decide)).trans ((r1.other 27 (by decide)).trans (base.k27)))
  have keep3_10 := (r3.other 10 (by decide)).trans ((r2.other 10 (by decide)).trans (v1.trans (base.state)))
  have keep3_11 := (r3.other 11 (by decide)).trans (v2.trans ((r1.other 18 (by decide)).trans (base.ep)))
  obtain ⟨u4,s4,h4,l4,r4⟩ := exec82 ha h3 (keep3_2)
  have v4 := r4.value
  have m4 := r4.mem
  have keep4_12 := (r4.other 12 (by decide)).trans (v3.trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp))))
  have mem : s4.mem = s0.mem := by rw [m4,m3,m2,m1]
  have at84 : pc84 e = beforeCopy e 46 := by unfold pc84 beforeCopy;cases e.pr <;> rfl
  rw [← show beforeCopy e 46 = beforeCopy e 44 + 2 by rfl,← at84] at h4
  obtain ⟨u5,s5,h5,l5,w,r5⟩ := domainWrite ha h4 ((r4.other 2 (by decide)).trans (keep3_2)) (keep4_12) (v4)
  rw [at84] at h5 l5
  rw [mem] at w
  obtain ⟨kept,save⟩ := retain (s := s0) (t := s5) ha before (Saved.refl _ _) w (by omega) (by omega)
  obtain ⟨u6,s6,h6,l6,r6⟩ := exec88 ha h5 ((r5 2).trans ((r4.other 2 (by decide)).trans (keep3_2)))
  have v6 := r6.value
  have m6 := r6.mem
  have keep6_2 := (r6.other 2 (by decide)).trans ((r5 2).trans ((r4.other 2 (by decide)).trans (keep3_2)))
  have keep6_9 := (r6.other 9 (by decide)).trans ((r5 9).trans ((r4.other 9 (by decide)).trans (keep3_9)))
  have keep6_18 := (r6.other 18 (by decide)).trans ((r5 18).trans ((r4.other 18 (by decide)).trans (keep3_18)))
  have keep6_22 := (r6.other 22 (by decide)).trans ((r5 22).trans ((r4.other 22 (by decide)).trans (keep3_22)))
  have keep6_20 := (r6.other 20 (by decide)).trans ((r5 20).trans ((r4.other 20 (by decide)).trans (keep3_20)))
  have keep6_3 := (r6.other 3 (by decide)).trans ((r5 3).trans ((r4.other 3 (by decide)).trans (keep3_3)))
  have keep6_4 := (r6.other 4 (by decide)).trans ((r5 4).trans ((r4.other 4 (by decide)).trans (keep3_4)))
  have keep6_8 := (r6.other 8 (by decide)).trans ((r5 8).trans ((r4.other 8 (by decide)).trans (keep3_8)))
  have keep6_27 := (r6.other 27 (by decide)).trans ((r5 27).trans ((r4.other 27 (by decide)).trans (keep3_27)))
  have keep6_10 := (r6.other 10 (by decide)).trans ((r5 10).trans ((r4.other 10 (by decide)).trans (keep3_10)))
  have keep6_11 := (r6.other 11 (by decide)).trans ((r5 11).trans ((r4.other 11 (by decide)).trans (keep3_11)))
  obtain ⟨u7,s7,h7,l7,r7⟩ := exec90 ha h6 (keep6_2)
  have v7 := r7.value
  have m7 := r7.mem
  have z7 : s7.reg 12 = addr (area e+32) := by
    rw [v7,(r6.other 12 (by decide)).trans ((r5 12).trans (keep4_12))]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s7 :=
    ⟨(r7.other 2 (by decide)).trans (keep6_2),
      (r7.other 9 (by decide)).trans (keep6_9),
      (r7.other 18 (by decide)).trans (keep6_18),
      (r7.other 22 (by decide)).trans (keep6_22),
      (r7.other 20 (by decide)).trans (keep6_20),
      (r7.other 3 (by decide)).trans (keep6_3),
      (r7.other 4 (by decide)).trans (keep6_4),
      (r7.other 8 (by decide)).trans (keep6_8),
      (r7.other 27 (by decide)).trans (keep6_27)⟩
  rw [show (seedPC e) = (beforeCopy e 52)+4 by
    unfold seedPC seedSite beforeCopy;cases e.pr <;> rfl]
  have rest : s7.mem = s5.mem := by rw [m7,m6]
  refine ⟨_,_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),next,
    ((r7.other 10 (by decide)).trans (keep6_10)),
    ((r7.other 11 (by decide)).trans (keep6_11)),
    (z7),
    ((r7.other 13 (by decide)).trans (v6.trans ((r5 12).trans (keep4_12)))),?_⟩
  unfold Saved;rw [rest];exact ⟨kept,save,w.value⟩

def setupKeyLog (e : Setup) :=
  [quiet e (beforeCopy e 66),
    quiet e (beforeCopy e 68),
    quiet e (beforeCopy e 70)]

theorem setupKey (ha : Admitted e m a)
    {u0 : SailMachine} {s0 : CPU} (h0 : Ready e (beforeCopy e 66) u0 s0) (base : Anchor e a s0) :
    ∃ v t, Ready e (keyPC e) v t ∧ Segment e u0 s0 v t (setupKeyLog e) ∧
      Anchor e a t ∧ t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.epoch) ∧
      t.reg 12 = addr (area e) ∧
      t.mem = s0.mem := by
  obtain ⟨u1,s1,h1,l1,r1⟩ := exec104 ha h0 (base.sp)
  have v1 := r1.value
  have m1 := r1.mem
  obtain ⟨u2,s2,h2,l2,r2⟩ := exec106 ha h1 ((r1.other 2 (by decide)).trans (base.sp))
  have v2 := r2.value
  have m2 := r2.mem
  obtain ⟨u3,s3,h3,l3,r3⟩ := exec108 ha h2 ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have v3 := r3.value
  have m3 := r3.mem
  have next : Anchor e a s3 :=
    ⟨(r3.other 2 (by decide)).trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp))),
      (r3.other 9 (by decide)).trans ((r2.other 9 (by decide)).trans ((r1.other 9 (by decide)).trans (base.state))),
      (r3.other 18 (by decide)).trans ((r2.other 18 (by decide)).trans ((r1.other 18 (by decide)).trans (base.ep))),
      (r3.other 22 (by decide)).trans ((r2.other 22 (by decide)).trans ((r1.other 22 (by decide)).trans (base.cache))),
      (r3.other 20 (by decide)).trans ((r2.other 20 (by decide)).trans ((r1.other 20 (by decide)).trans (base.out))),
      (r3.other 3 (by decide)).trans ((r2.other 3 (by decide)).trans ((r1.other 3 (by decide)).trans (base.k3))),
      (r3.other 4 (by decide)).trans ((r2.other 4 (by decide)).trans ((r1.other 4 (by decide)).trans (base.k4))),
      (r3.other 8 (by decide)).trans ((r2.other 8 (by decide)).trans ((r1.other 8 (by decide)).trans (base.k8))),
      (r3.other 27 (by decide)).trans ((r2.other 27 (by decide)).trans ((r1.other 27 (by decide)).trans (base.k27)))⟩
  rw [show (keyPC e) = (beforeCopy e 70)+2 by
    unfold keyPC keySite beforeCopy;cases e.pr <;> rfl]
  have mem : s3.mem = s0.mem := by rw [m3,m2,m1]
  refine ⟨_,_,h3,((l1.join l2).join l3),next,
    ((r3.other 10 (by decide)).trans ((r2.other 10 (by decide)).trans (v1.trans (base.state)))),
    ((r3.other 11 (by decide)).trans (v2.trans ((r1.other 18 (by decide)).trans (base.ep)))),
    (v3.trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))),?_⟩
  exact mem

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
