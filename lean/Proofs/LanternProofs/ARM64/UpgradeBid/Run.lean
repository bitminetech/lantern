import LanternProofs.UpgradeBid
import LanternProofs.ARM64.UpgradeBid.Return

namespace Lantern.Proofs.ARM64.UpgradeBid

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.UpgradeBid hiding field
open Lantern.Proofs.UpgradeBid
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f, Walk e e.state f (trace e m a) ∧
      Returned e f ∧ result m a (get f 0).toNat f.mem.read8 ∧
      (∀ q, ¬Writable a q → f.mem.read8 q = m q) := by
  obtain ⟨s0,h0,p0,b0,v00,v01,v02⟩ := run0 ha he (ready0 ha) (Lantern.Reference.UpgradeBid.initial a ha.2.memory)
    (ha.2.argRegs 0 (by change 0 < 3; decide))
    (ha.2.argRegs 2 (by change 2 < 3; decide))
  obtain ⟨s1,h1,p1,b1,v10,v11,v12⟩ := run1 ha he h0 b0 v00 v01 v02
  obtain ⟨s2,h2,p2,b2,v20,v21,v22⟩ := run2 ha he h1 b1 v10 v11 v12
  obtain ⟨s3,h3,p3,b3,v30,v31,v32⟩ := run3 ha he h2 b2 v20 v21 v22
  obtain ⟨s4,h4,p4,b4,v40,v41,v42⟩ := run4 ha he h3 b3 v30 v31 v32
  obtain ⟨s5,h5,p5,b5,v50,v51,v52⟩ := run5 ha he h4 b4 v40 v41 v42
  obtain ⟨s6,h6,p6,b6,v60,v61,v62⟩ := run6 ha he h5 b5 v50 v51 v52
  obtain ⟨s7,h7,p7,b7,v70,v71,v72⟩ := run7 ha he h6 b6 v60 v61 v62
  obtain ⟨s8,h8,p8,b8,v80,v81,v82⟩ := run8 ha he h7 b7 v70 v71 v72
  obtain ⟨s9,h9,p9,b9,_,v91,_⟩ := run9 ha he h8 b8 v80 v81 v82
  obtain ⟨t,h,p10,b10,zero⟩ := run10 ha he h9 b9 v91
  have path := ((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10)
  obtain ⟨res,frame⟩ := b10.finish
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h rfl
  exact ⟨f,path ret,hret,by rw [st,zero,same];exact res,by rw [same];exact frame⟩


end Lantern.Proofs.ARM64.UpgradeBid
