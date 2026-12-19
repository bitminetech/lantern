import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Logs

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}

theorem writer (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 28 s) (bank : Bank m a 0 s.mem.read8)
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 91 t ∧
      Segment e s t (writeLog e m a) ∧
      result m a (get t 0).toNat t.mem.read8 ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) := by
  obtain ⟨s0,h0,p0,b0,v0_1,v0_2,v0_3,v0_4,v0_5,v0_8⟩ := run0 ha he h bank g1 g2 g3 g4 g5 g8
  obtain ⟨s1,h1,p1,b1,v1_2,v1_3,v1_4,v1_5,v1_8⟩ := run1 ha he h0 b0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_8
  obtain ⟨s2,h2,p2,b2,v2_3,v2_4,v2_5,v2_8⟩ := run2 ha he h1 b1 v1_2 v1_3 v1_4 v1_5 v1_8
  obtain ⟨s3,h3,p3,b3,v3_3,v3_4,v3_5,v3_8⟩ := run3 ha he h2 b2 v2_3 v2_4 v2_5 v2_8
  obtain ⟨s4,h4,p4,b4,v4_3,v4_4,v4_5,v4_8⟩ := run4 ha he h3 b3 v3_3 v3_4 v3_5 v3_8
  obtain ⟨s5,h5,p5,b5,v5_3,v5_4,v5_5,v5_8⟩ := run5 ha he h4 b4 v4_3 v4_4 v4_5 v4_8
  obtain ⟨s6,h6,p6,b6,v6_3,v6_4,v6_5,v6_8⟩ := run6 ha he h5 b5 v5_3 v5_4 v5_5 v5_8
  obtain ⟨s7,h7,p7,b7,v7_4,v7_5,v7_8⟩ := run7 ha he h6 b6 v6_3 v6_4 v6_5 v6_8
  obtain ⟨s8,h8,p8,b8,v8_5,v8_8⟩ := run8 ha he h7 b7 v7_4 v7_5 v7_8
  obtain ⟨s9,h9,p9,b9,zero⟩ := run9 ha he h8 b8 v8_5 v8_8
  have path := (((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9)
  refine ⟨s9,h9,path,?_,b9.frame he⟩
  rw [zero]
  exact b9.finish he

end Lantern.Proofs.ARM64.AddBuilderToRegistry
