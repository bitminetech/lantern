import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Gate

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

def failedSeed (m : Lantern.Reference.Memory) (a : Args) : Bool :=
  match seed m a with
  | .error _ => true
  | .ok _ => false

theorem isZero {x : BitVec 64} : x.toNat = 0 → x = 0 :=
  fun h => BitVec.eq_of_toNat_eq h

def seedStage (e : Setup) (tr : List Event) :=
  (setupSeedLog e ++ seedLog e tr) ++ testSeedLog e

def SeedEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (_s _t : State)
    (tr : List Event) :=
  ∃ d f, SeedVisit e m a d f tr

theorem seedPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 11) s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read8) :
    ∃ t tr, Ready e (if failedSeed m a then startCheck e else (beforeCopy e 20)) t ∧
      Segment e s t (seedStage e tr) ∧ SeedEvidence e m a s t tr ∧
      Before (stack e.env) m t.mem.read8 ∧ Saved e s t ∧ Anchor e a t ∧
      (failedSeed m a = false → Digest m t.mem.read8 a (area e)) := by
  obtain ⟨c,hc,l₁,an,x,y,z,dst,pre,keep,dom⟩ := setupSeed ha h base before
  obtain ⟨d,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runSeed ha he hc an.sp pre x y z
    dst dom
  have restored := an.next ret
  rw [show seedPC e+1 = (beforeCopy e 19) by
    unfold seedPC seedSite beforeCopy;cases e.pr <;> rfl] at hf
  have flags : (get f 0 ≠ 0 ↔ failedSeed m a = true) ∧
      (failedSeed m a = false → Digest m f.mem.read8 a (area e)) := by
    rcases res with ⟨ok,dig⟩|⟨overflow,bad⟩
    · obtain ⟨val,eq,bytes⟩ := dig
      have failed : failedSeed m a = false := by rw [failedSeed,eq]
      exact ⟨Iff.intro (fun h => (h (isZero ok)).elim)
        (fun h => by rw [failed] at h;contradiction),fun _ => ⟨val,eq,bytes⟩⟩
    · have nz : get f 0 ≠ 0 := by
        intro eq
        rw [eq] at overflow
        exact (by decide : (0#64).toNat ≠ Status.INVALID_OVERFLOW) overflow
      have failed : failedSeed m a = true := by rw [failedSeed,bad]
      exact ⟨Iff.intro (fun _ => failed) (fun _ => nz),fun eq => by rw [failed] at eq;contradiction⟩
  obtain ⟨t,ht,l₃,same,next⟩ := testSeed ha hf restored
    (failedSeed m a = true) flags.1
  refine ⟨t,tr,ht,(l₁.join l₂).join l₃,⟨d,f,vis⟩,?_,?_,next,?_⟩
  · rw [same];exact orig
  · unfold Saved;rw [same];exact keep.trans kept
  · rw [same];exact flags.2

def keyStage (e : Setup) (tr : List Event) :=
  (setupKeyLog e ++ keyLog e tr) ++ testKeyLog e

def KeyEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (_s _t : State)
    (tr : List Event) :=
  ∃ d f, KeyVisit e m a d f tr

theorem keyPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 20) s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read8)
    (dig : Digest m s.mem.read8 a (area e)) :
    ∃ t tr, Ready e (beforeCopy e 25) t ∧
      Segment e s t (keyStage e tr) ∧ KeyEvidence e m a s t tr ∧
      Before (stack e.env) m t.mem.read8 ∧ Saved e s t ∧ Anchor e a t ∧
      Key m t.mem.read8 a (area e) := by
  obtain ⟨c,hc,l₁,an,x,y,z,mem⟩ := setupKey ha h base
  have pre : Before (stack e.env) m c.mem.read8 := by rw [mem];exact before
  have keep : Saved e s c := by unfold Saved;rw [mem];exact Saved.refl _ _
  obtain ⟨d,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runKey ha he hc an.sp pre x y z
    (by rw [mem];exact dig)
  have restored := an.next ret
  rw [show keyPC e+1 = (beforeCopy e 24) by
    unfold keyPC keySite beforeCopy;cases e.pr <;> rfl] at hf
  obtain ⟨t,ht,l₃,same,next⟩ := testKey ha hf restored
    False (iff_false_intro (fun bad => bad (isZero res.1)))
  rw [ite_eq_right (by simp : ¬False)] at ht
  refine ⟨t,tr,ht,(l₁.join l₂).join l₃,⟨d,f,vis⟩,?_,?_,next,?_⟩
  · rw [same];exact orig
  · unfold Saved;rw [same];exact keep.trans kept
  · rw [same];exact res.2

def findStage (e : Setup) (a : Args) (tr : List Event) :=
  (probeLog e a ++ findLog e tr)

def FindEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (_s _t : State) (i : Nat)
    (tr : List Event) :=
  ∃ d f, FindVisit e m a d f tr ∧ i = CommitteeFind.ref d.mem.read8 (probe a (area e+96))

theorem findPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 25) s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read8)
    (present : a.cache ≠ 0) (key : Key m s.mem.read8 a (area e)) :
    ∃ t i tr, Ready e (pickPC e 0) t ∧
      Segment e s t (findStage e a tr) ∧ FindEvidence e m a s t i tr ∧
      Before (stack e.env) m t.mem.read8 ∧ Saved e s t ∧ Anchor e a t ∧
      Selection m t.mem.read8 a (area e) i := by
  obtain ⟨c,hc,l₁,an,x,y,z,pre,keep,query,ptr⟩ := setupFind ha he present h base before key
  obtain ⟨d,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runFind ha he hc an.sp pre x y z
    present query ptr
  have restored := an.next ret
  rw [show findPC e+1 = (pickPC e 0) by
    unfold findPC findSite pickPC;cases e.pr <;> rfl] at hf
  exact ⟨f,_,tr,hf,l₁.join l₂,⟨d,f,vis,rfl⟩,orig,keep.trans kept,restored,res.2⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
