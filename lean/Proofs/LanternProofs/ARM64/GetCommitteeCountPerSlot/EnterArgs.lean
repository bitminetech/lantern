import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Enter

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

def beginLog (e : Setup) (a : Args) : List Event :=
  saveLog e ++ [ev e 7,
    ev e 8,
    ev e 9,
    ev e 10,
    ev e 11] ++ capacityLog e a

theorem beginCount (ha : Admitted e m a) (he : Entry m a) :
    ∃ t, Ready e (if a.room < required m a then shortPC e else (beforeCopy e 10)) t ∧
      Segment e e.state t (beginLog e a) ∧
      Before (stack e.env) m t.mem.read8 ∧ Secured e t ∧ Anchor e a t := by
  obtain ⟨s0,h0,l0,b0,sp0,keep⟩ := saveFrame ha
  obtain ⟨s1,h1,l1,v1,r1,m1,p1⟩ := exec7 ha h0 sp0
  have sp1 := p1.trans sp0
  obtain ⟨s2,h2,l2,v2,r2,m2,p2⟩ := exec8 ha h1 sp1
  have sp2 := p2.trans sp1
  obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := exec9 ha h2 sp2
  have sp3 := p3.trans sp2
  obtain ⟨s4,h4,l4,v4,r4,m4,p4⟩ := exec10 ha h3 sp3
  have sp4 := p4.trans sp3
  obtain ⟨s5,h5,l5,v5,r5,m5,p5⟩ := exec11 ha h4 sp4
  have sp5 := p5.trans sp4
  have arg0 : get e.state 0 = addr a.state :=
    ha.entry.argRegs 0 (by change 0 < 5;decide)
  have arg1 : get e.state 1 = addr a.epoch :=
    ha.entry.argRegs 1 (by change 1 < 5;decide)
  have arg2 : get e.state 2 = addr a.cache :=
    ha.entry.argRegs 2 (by change 2 < 5;decide)
  have arg3 : get e.state 3 = addr a.scratch :=
    ha.entry.argRegs 3 (by change 3 < 5;decide)
  have arg4 : get e.state 4 = addr a.out :=
    ha.entry.argRegs 4 (by change 4 < 5;decide)
  have anchor : Anchor e a s5 := by
    refine ⟨sp5,?_,?_,?_,?_,?_⟩
    · rw [r5 19 (by decide) (by decide),r4 19 (by decide) (by decide),r3 19 (by decide) (by decide),r2 19 (by decide) (by decide),v1,keep 0 (by decide) (by decide),arg0]
    · rw [r5 20 (by decide) (by decide),r4 20 (by decide) (by decide),r3 20 (by decide) (by decide),v2,r1 1 (by decide) (by decide),keep 1 (by decide) (by decide),arg1]
    · rw [r5 24 (by decide) (by decide),r4 24 (by decide) (by decide),v3,r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),keep 2 (by decide) (by decide),arg2]
    · rw [v5,r4 4 (by decide) (by decide),r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),keep 4 (by decide) (by decide),arg4]
    · rw [r5 18 (by decide) (by decide),r4 18 (by decide) (by decide),r3 18 (by decide) (by decide),r2 18 (by decide) (by decide),r1 18 (by decide) (by decide),keep 18 (by decide) (by decide)]
  have scratch : get s5 21 = addr a.scratch := by
    rw [r5 21 (by decide) (by decide),v4,r3 3 (by decide) (by decide),r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),keep 3 (by decide) (by decide),arg3]
  have mem : s5.mem = s0.mem := by rw [m5,m4,m3,m2,m1]
  have before : Before (stack e.env) m s5.mem.read8 := by rw [mem];exact b0.before
  obtain ⟨t,ht,l6,mt,at'⟩ := capacity ha he h5 anchor before scratch
  refine ⟨_,ht,(l0.join ((((l1.join l2).join l3).join l4).join l5)).join l6,?_,?_,at'⟩
  · rw [mt];exact before
  · unfold Secured;rw [mt,mem];exact fun j hj => b0.word j (Nat.zero_le _) hj

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
