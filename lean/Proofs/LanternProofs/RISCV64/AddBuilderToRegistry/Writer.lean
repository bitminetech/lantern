import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

theorem writer (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 108 u s) (bank : Bank m a 0 s.mem)
    (keep : Held e s)
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 360 v t ∧
      Segment e u s v t (writeLog e m a) ∧
      Held e t ∧
      result m a (t.reg 10).toNat t.mem ∧
      (∀ q, ¬Writable a q → t.mem q = m q) := by
  obtain ⟨u0,s0,h0,p0,b0,k0,v0_11,v0_12,v0_13,v0_14,v0_15,v0_5⟩ := run0 ha he h bank keep g11 g12 g13 g14 g15 g5
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_12,v1_13,v1_14,v1_15,v1_5⟩ := run1 ha he h0 b0 k0 v0_11 v0_12 v0_13 v0_14 v0_15 v0_5
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_13,v2_14,v2_15,v2_5⟩ := run2 ha he h1 b1 k1 v1_12 v1_13 v1_14 v1_15 v1_5
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_13,v3_14,v3_15,v3_5⟩ := run3 ha he h2 b2 k2 v2_13 v2_14 v2_15 v2_5
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_13,v4_14,v4_15,v4_5⟩ := run4 ha he h3 b3 k3 v3_13 v3_14 v3_15 v3_5
  obtain ⟨u5,s5,h5,p5,b5,k5,v5_13,v5_14,v5_15,v5_5⟩ := run5 ha he h4 b4 k4 v4_13 v4_14 v4_15 v4_5
  obtain ⟨u6,s6,h6,p6,b6,k6,v6_13,v6_14,v6_15,v6_5⟩ := run6 ha he h5 b5 k5 v5_13 v5_14 v5_15 v5_5
  obtain ⟨u7,s7,h7,p7,b7,k7,v7_14,v7_15,v7_5⟩ := run7 ha he h6 b6 k6 v6_13 v6_14 v6_15 v6_5
  obtain ⟨u8,s8,h8,p8,b8,k8,v8_15,v8_5⟩ := run8 ha he h7 b7 k7 v7_14 v7_15 v7_5
  obtain ⟨u9,s9,h9,p9,b9,k9,zero⟩ := run9 ha he h8 b8 k8 v8_15 v8_5
  have path := (((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9)
  refine ⟨u9,s9,h9,path,k9,?_,b9.frame he⟩
  rw [zero]
  exact b9.finish he

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
