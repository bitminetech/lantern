import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Gate

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def failedSeed (m : Lantern.Reference.Memory) (a : Args) : Bool :=
  match seed m a with
  | .error _ => true
  | .ok _ => false

theorem isZero {x : BitVec 64} : x.toNat = 0 → x = 0 :=
  fun h => BitVec.eq_of_toNat_eq h

def seedStage (e : Setup) (tr : Log) :=
  (setupSeedLog e ++ seedLog e tr) ++ testSeedLog e

def SeedEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : Cpu) (tr : Log) :=
  ∃ c d f, Segment e s c (setupSeedLog e) (setupSeedAccess e) ∧
    SeedVisit e m a c d f tr ∧ Segment e f t (testSeedLog e) []

theorem seedPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e 80 s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read) :
    ∃ t tr, Ready e (if failedSeed m a then 371 else 119) t ∧
      Path e s t (seedStage e tr) ∧ SeedEvidence e m a s t tr ∧
      Before (stack e.env) m t.mem.read ∧ Saved e s t ∧ Anchor e a t ∧
      (failedSeed m a = false → Digest m t.mem.read a (area e)) := by
  obtain ⟨c,hc,l₁,an,x,y,z,dst,pre,keep,dom⟩ := setupSeed ha h base before
  obtain ⟨d,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runSeed ha he hc an.sp pre x y z
    dst dom
  have restored := an.next ret
  have flags : (f.regs.get .rax ≠ 0 ↔ failedSeed m a = true) ∧
      (failedSeed m a = false → Digest m f.mem.read a (area e)) := by
    rcases res with ⟨ok,dig⟩|⟨overflow,bad⟩
    · obtain ⟨val,eq,bytes⟩ := dig
      have failed : failedSeed m a = false := by rw [failedSeed,eq]
      exact ⟨Iff.intro (fun h => (h (isZero ok)).elim)
        (fun h => by rw [failed] at h;contradiction),fun _ => ⟨val,eq,bytes⟩⟩
    · have nz : f.regs.get .rax ≠ 0 := by
        intro eq
        rw [eq] at overflow
        exact (by decide : (0#64).toNat ≠ Status.INVALID_OVERFLOW) overflow
      have failed : failedSeed m a = true := by rw [failedSeed,bad]
      exact ⟨Iff.intro (fun _ => failed) (fun _ => nz),fun eq => by rw [failed] at eq;contradiction⟩
  obtain ⟨t,ht,l₃,same,next⟩ := testSeed ha hf restored
    (failedSeed m a = true) flags.1
  refine ⟨t,tr,ht,(l₁.path.join l₂).join l₃.path,⟨c,d,f,l₁,vis,l₃⟩,?_,?_,next,?_⟩
  · rw [same];exact orig
  · unfold Saved;rw [same];exact keep.trans kept
  · rw [same];exact flags.2

def keyStage (e : Setup) (tr : Log) :=
  (setupKeyLog e ++ keyLog e tr) ++ testKeyLog e

def KeyEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : Cpu) (tr : Log) :=
  ∃ c d f, Segment e s c (setupKeyLog e) [] ∧
    KeyVisit e m a c d f tr ∧ Segment e f t (testKeyLog e) []

theorem keyPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e 119 s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read)
    (dig : Digest m s.mem.read a (area e)) :
    ∃ t tr, Ready e 144 t ∧
      Path e s t (keyStage e tr) ∧ KeyEvidence e m a s t tr ∧
      Before (stack e.env) m t.mem.read ∧ Saved e s t ∧ Anchor e a t ∧
      Key m t.mem.read a (area e) := by
  obtain ⟨c,hc,l₁,an,x,y,z,mem⟩ := setupKey ha h base
  have pre : Before (stack e.env) m c.mem.read := by rw [mem];exact before
  have keep : Saved e s c := by unfold Saved;rw [mem];exact Saved.refl _ _
  obtain ⟨d,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runKey ha he hc an.sp pre x y z
    (by rw [mem];exact dig)
  have restored := an.next ret
  obtain ⟨t,ht,l₃,same,next⟩ := testKey ha hf restored
    False (iff_false_intro (fun bad => bad (isZero res.1)))
  rw [ite_eq_right (by simp : ¬False)] at ht
  refine ⟨t,tr,ht,(l₁.path.join l₂).join l₃.path,⟨c,d,f,l₁,vis,l₃⟩,?_,?_,next,?_⟩
  · rw [same];exact orig
  · unfold Saved;rw [same];exact keep.trans kept
  · rw [same];exact res.2

def findStage (e : Setup) (tr : Log) :=
  (probeLog e ++ findLog e tr)

def FindEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : Cpu) (i : Nat) (tr : Log) :=
  ∃ c d f, Segment e s c (probeLog e) (probeAccess e a) ∧
    FindVisit e m a c d f tr ∧ f = t ∧ i = CommitteeFind.ref d.mem.read (probe a (area e+96))

theorem findPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e 144 s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read)
    (present : a.cache ≠ 0) (key : Key m s.mem.read a (area e)) :
    ∃ t i tr, Ready e 320 t ∧
      Path e s t (findStage e tr) ∧ FindEvidence e m a s t i tr ∧
      Before (stack e.env) m t.mem.read ∧ Saved e s t ∧ Anchor e a t ∧
      Selection m t.mem.read a (area e) i := by
  obtain ⟨c,hc,l₁,an,x,y,z,pre,keep,query,ptr⟩ := setupFind ha he present h base before key
  obtain ⟨d,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runFind ha he hc an.sp pre x y z
    present query ptr
  have restored := an.next ret
  exact ⟨f,_,tr,hf,l₁.path.join l₂,⟨c,d,f,l₁,vis,rfl,rfl⟩,orig,keep.trans kept,restored,res.2⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
