import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Gate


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

def failedSeed (m : Lantern.Reference.Memory) (a : Args) : Bool :=
  match seed m a with
  | .error _ => true
  | .ok _ => false

theorem isZero {x : BitVec 64} : x.toNat = 0 → x = 0 :=
  fun h => BitVec.eq_of_toNat_eq h

def seedStage (e : Setup) (tr : List Event) :=
  (setupSeedLog e ++ seedLog e tr) ++ testSeedLog e

def SeedEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (_s _t : CPU)
    (tr : List Event) :=
  ∃ u₀ d u₁ f, SeedVisit e m a u₀ d u₁ f tr

theorem seedPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 38) u s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem) :
    ∃ v t tr, Ready e (if failedSeed m a then pc324 e else (beforeCopy e 66)) v t ∧
      Continuation e u s v t (seedStage e tr) ∧ SeedEvidence e m a s t tr ∧
      Before (stack e.env) m t.mem ∧ Saved e s t ∧ Anchor e a t ∧
      (failedSeed m a = false → Digest m t.mem a (area e)) := by
  obtain ⟨uc,c,hc,l₁,an,x,y,z,dst,pre,keep,dom⟩ := setupSeed ha h base before
  obtain ⟨u₀,d,u₁,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runSeed ha he hc an.sp pre x y z
    dst dom
  have restored := an.next ret
  rw [show seedPC e+8 = (beforeCopy e 64) by
    unfold seedPC seedSite beforeCopy;cases e.pr <;> rfl] at hf
  have flags : (f.reg 10 ≠ 0 ↔ failedSeed m a = true) ∧
      (failedSeed m a = false → Digest m f.mem a (area e)) := by
    rcases res with ⟨ok,dig⟩|⟨overflow,bad⟩
    · obtain ⟨val,eq,bytes⟩ := dig
      have failed : failedSeed m a = false := by rw [failedSeed,eq]
      exact ⟨Iff.intro (fun h => (h (isZero ok)).elim)
        (fun h => by rw [failed] at h;contradiction),fun _ => ⟨val,eq,bytes⟩⟩
    · have nz : f.reg 10 ≠ 0 := by
        intro eq
        rw [eq] at overflow
        exact (by decide : (0#64).toNat ≠ Status.INVALID_OVERFLOW) overflow
      have failed : failedSeed m a = true := by rw [failedSeed,bad]
      exact ⟨Iff.intro (fun _ => failed) (fun _ => nz),fun eq => by rw [failed] at eq;contradiction⟩
  obtain ⟨v,t,ht,l₃,same,next⟩ := testSeed ha hf restored
    (failedSeed m a = true) flags.1
  refine ⟨v,t,tr,ht,Continuation.join (Continuation.join l₁.1 l₂) l₃.1,⟨u₀,d,u₁,f,vis⟩,?_,?_,next,?_⟩
  · rw [same];exact orig
  · unfold Saved;rw [same];exact keep.trans kept
  · rw [same];exact flags.2

def keyStage (e : Setup) (tr : List Event) :=
  (setupKeyLog e ++ keyLog e tr) ++ testKeyLog e

def KeyEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (_s _t : CPU)
    (tr : List Event) :=
  ∃ u₀ d u₁ f, KeyVisit e m a u₀ d u₁ f tr

theorem keyPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 66) u s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem)
    (dig : Digest m s.mem a (area e)) :
    ∃ v t tr, Ready e (beforeCopy e 82) v t ∧
      Continuation e u s v t (keyStage e tr) ∧ KeyEvidence e m a s t tr ∧
      Before (stack e.env) m t.mem ∧ Saved e s t ∧ Anchor e a t ∧
      Key m t.mem a (area e) := by
  obtain ⟨uc,c,hc,l₁,an,x,y,z,mem⟩ := setupKey ha h base
  have pre : Before (stack e.env) m c.mem := by rw [mem];exact before
  have keep : Saved e s c := by unfold Saved;rw [mem];exact Saved.refl _ _
  obtain ⟨u₀,d,u₁,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runKey ha he hc an.sp pre x y z
    (by rw [mem];exact dig)
  have restored := an.next ret
  rw [show keyPC e+8 = (beforeCopy e 80) by
    unfold keyPC keySite beforeCopy;cases e.pr <;> rfl] at hf
  obtain ⟨v,t,ht,l₃,same,next⟩ := testKey ha hf restored
    False (iff_false_intro (fun bad => bad (isZero res.1)))
  rw [ite_eq_right (by simp : ¬False)] at ht
  refine ⟨v,t,tr,ht,Continuation.join (Continuation.join l₁.1 l₂) l₃.1,⟨u₀,d,u₁,f,vis⟩,?_,?_,next,?_⟩
  · rw [same];exact orig
  · unfold Saved;rw [same];exact keep.trans kept
  · rw [same];exact res.2

def findStage (e : Setup) (a : Args) (tr : List Event) :=
  (probeLog e a ++ findLog e tr)

def FindEvidence (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (_s _t : CPU) (i : Nat)
    (tr : List Event) :=
  ∃ u₀ d u₁ f, FindVisit e m a u₀ d u₁ f tr ∧ i = CommitteeFind.ref d.mem (probe a (area e+96))

theorem findPhase (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 82) u s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem)
    (present : a.cache ≠ 0) (key : Key m s.mem a (area e)) :
    ∃ v t i tr, Ready e (pc278 e) v t ∧
      Continuation e u s v t (findStage e a tr) ∧ FindEvidence e m a s t i tr ∧
      Before (stack e.env) m t.mem ∧ Saved e s t ∧ Anchor e a t ∧
      Selection m t.mem a (area e) i := by
  obtain ⟨uc,c,hc,l₁,an,x,y,z,pre,keep,query,ptr⟩ := setupFind ha he present h base before key
  obtain ⟨u₀,d,u₁,f,tr,l₂,hf,orig,kept,ret,vis,res⟩ := runFind ha he hc an.sp pre x y z
    present query ptr
  have restored := an.next ret
  rw [show findPC e+8 = (pc278 e) by
    unfold findPC findSite pc278;cases e.pr <;> rfl] at hf
  exact ⟨u₁,f,_,tr,hf,Continuation.join l₁.1 l₂,⟨u₀,d,u₁,f,vis,rfl⟩,orig,keep.trans kept,restored,res.2⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
