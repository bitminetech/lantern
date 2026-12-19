import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

theorem copyAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (hpr : Progress m a s.mem idx) (hi : idx < slots a) (yes : accepted a idx = true)
    (h : Ready e a.preset 220 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+(indices a idx).length)))
    (g16 : s.reg 16 = addr (a.count+(indices a idx).length))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 268 v t ∧
      Segment e u s v t (eventsLog e a (copying idx (indices a idx).length)) ∧
      Progress m a t.mem (idx+1) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+(indices a (idx+1)).length)) ∧
      t.reg 16 = addr (a.count+(indices a (idx+1)).length) ∧
      t.reg 28 = addr (header a) := by
  have hk := Nat.lt_of_le_of_lt (lengthLe a idx) hi
  have cp0 := hpr.start
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_28,v1_5⟩ := runTake0 ha he (cp0.words _ (by omega)) hi h keep g10 g11 g12 g13 g14 g15 g16 g28
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_28⟩ := runPut0 ha he en hk h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_28 v1_5
  rw [b1] at b2
  have cp1 := cp0.push he en hi (by decide) b2
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_28,v3_5⟩ := runTake1 ha he (cp1.words _ (by omega)) hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_28
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_28⟩ := runPut1 ha he en hk h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_28 v3_5
  rw [b3] at b4
  have cp2 := cp1.push he en hi (by decide) b4
  obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_28,v5_5⟩ := runTake2 ha he (cp2.words _ (by omega)) hi h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_16 v4_28
  obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_11,v6_12,v6_13,v6_14,v6_15,v6_16,v6_28⟩ := runPut2 ha he en hk h5 k5 v5_10 v5_11 v5_12 v5_13 v5_14 v5_15 v5_16 v5_28 v5_5
  rw [b5] at b6
  have cp3 := cp2.push he en hi (by decide) b6
  obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_11,v7_12,v7_13,v7_14,v7_15,v7_16,v7_28,v7_5⟩ := runTake3 ha he (cp3.words _ (by omega)) hi h6 k6 v6_10 v6_11 v6_12 v6_13 v6_14 v6_15 v6_16 v6_28
  obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_11,v8_12,v8_13,v8_14,v8_15,v8_16,v8_28⟩ := runPut3 ha he en hk h7 k7 v7_10 v7_11 v7_12 v7_13 v7_14 v7_15 v7_16 v7_28 v7_5
  rw [b7] at b8
  have cp4 := cp3.push he en hi (by decide) b8
  obtain ⟨u9,s9,h9,p9,b9,k9,v9_10,v9_11,v9_12,v9_13,v9_14,v9_15,v9_16,v9_28,v9_5⟩ := runTake4 ha he (cp4.words _ (by omega)) hi h8 k8 v8_10 v8_11 v8_12 v8_13 v8_14 v8_15 v8_16 v8_28
  obtain ⟨u10,s10,h10,p10,b10,k10,v10_10,v10_11,v10_12,v10_13,v10_14,v10_15,v10_16,v10_28⟩ := runPut4 ha he en hk h9 k9 v9_10 v9_11 v9_12 v9_13 v9_14 v9_15 v9_16 v9_28 v9_5
  rw [b9] at b10
  have cp5 := cp4.push he en hi (by decide) b10
  obtain ⟨u11,s11,h11,p11,b11,k11,v11_10,v11_11,v11_12,v11_13,v11_14,v11_15,v11_16,v11_28⟩ := runAdvance ha he hi h10 k10 v10_10 v10_11 v10_12 v10_13 v10_14 v10_15 v10_16 v10_28
  have nx := cp5.finish yes
  rw [← b11] at nx
  rw [selected yes,List.length_append,List.length_singleton]
  exact ⟨u11,s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),nx,k11,v11_10,v11_11,v11_12,v11_13,v11_14,v11_15,v11_16,v11_28⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
