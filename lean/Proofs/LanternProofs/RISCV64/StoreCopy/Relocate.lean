import LanternProofs.RISCV64.StoreCopy.Copy
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Clear

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem relocate (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (orig : s.mem = m)
    (h : Ready e a.preset 92 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset))
    (g30 : s.reg 30 = addr (32))
    (g17 : s.reg 17 = addr (a.out+8))
    (g11 : s.reg 11 = addr (a.store+8))
    (g13 : s.reg 13 = addr (2216)) :
    ∃ v t, Ready e a.preset 404 v t ∧
      Segment e u s v t (eventsLog e a (moved 32 a)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,r1,t1⟩ := runCopy ha he en .fixed h keep ⟨g11,g17,g13,g30⟩
  have v1_10 : s1.reg 10 = addr (a.store) := (r1.z10).trans g10
  have v1_12 : s1.reg 12 = addr (a.out) := (r1.z12).trans g12
  have v1_15 : s1.reg 15 = addr (a.validators) := (r1.z15).trans g15
  have v1_16 : s1.reg 16 = addr (offsetOf a) := (r1.z16).trans g16
  have v1_5 : s1.reg 5 = addr (nodeStride a.preset) := (r1.z5).trans g5
  have v1_30 : s1.reg 30 = addr (32) := (r1.z30).trans g30
  have v1_17 : s1.reg 17 = addr (a.out+2224) := t1.dst
  rw [orig] at b1
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_15,v2_16,v2_5,v2_30,v2_17⟩ := runFixFirst ha he en h1 k1 v1_10 v1_12 v1_15 v1_16 v1_5 v1_30 v1_17
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_15,v3_16,v3_5,v3_30,v3_17⟩ := runFixSecond ha he en h2 k2 v2_10 v2_12 v2_15 v2_16 v2_5 v2_30 v2_17
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_15,v4_16,v4_5,v4_30,v4_17⟩ := runFixThird ha he en h3 k3 v3_10 v3_12 v3_15 v3_16 v3_5 v3_30 v3_17
  obtain ⟨fr,hd⟩ := Lantern.Proofs.StoreCopy.fixed he en b1 b2 b3 b4
  obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_15,v5_16,v5_5,v5_30,v5_17,v5_11,v5_13⟩ := runNodeSetup ha he fr h4 k4 v4_10 v4_12 v4_15 v4_16 v4_5 v4_30 v4_17
  obtain ⟨u6,s6,h6,p6,b6,k6,r6,t6⟩ := runCopy ha he en .nodes h5 k5 ⟨v5_11,v5_17,v5_13,v5_30⟩
  have v6_10 : s6.reg 10 = addr (a.store) := (r6.z10).trans v5_10
  have v6_12 : s6.reg 12 = addr (a.out) := (r6.z12).trans v5_12
  have v6_15 : s6.reg 15 = addr (a.validators) := (r6.z15).trans v5_15
  have v6_16 : s6.reg 16 = addr (offsetOf a) := (r6.z16).trans v5_16
  have v6_5 : s6.reg 5 = addr (nodeStride a.preset) := (r6.z5).trans v5_5
  have v6_30 : s6.reg 30 = addr (32) := (r6.z30).trans v5_30
  rw [b5] at b6
  have read := ((regions he en).2.1.moved he fr b6).1
  obtain ⟨u7,s7,h7,p7,b7,k7,v7_11,v7_17,v7_13,v7_15,v7_30⟩ := runVoteSetup ha he read en h6 k6 v6_10 v6_12 v6_15 v6_16 v6_5 v6_30
  obtain ⟨u8,s8,h8,p8,b8,k8,r8,t8⟩ := runCopy ha he en .votes h7 k7 ⟨v7_11,v7_17,v7_13,v7_30⟩
  have v8_15 : s8.reg 15 = addr (a.validators-a.count) := (r8.z15).trans v7_15
  have v8_17 : s8.reg 17 = addr (cell a a.count) := t8.dst
  rw [b7] at b8
  have prg := relocated he en fr hd b6 b8
  obtain ⟨u9,s9,h9,p9,b9,k9⟩ := complete ha he en prg h8 k8 v8_15 v8_17
  obtain ⟨u10,s10,h10,p10,b10,k10,v10_10⟩ := runGood ha h9 k9
  obtain ⟨frame,ok⟩ := b9.done he en
  refine ⟨u10,s10,h10,?_,by rw [b10];exact frame,k10,by rw [b10,v10_10];exact ok⟩
  simp only [moved,appLog]
  exact p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10)))))))))

end Lantern.Proofs.RISCV64.StoreCopy
