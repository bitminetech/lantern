import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Phases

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

structure Calculated (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : Cpu) : Prop where
  before : Before (stack e.env) m t.mem.read
  saved : Saved e s t
  value : t.regs.get .rax = addr (answer m a)
  sp : t.regs.get .rsp = addr (frame e)
  out : t.regs.get .r13 = addr a.out

theorem calculated {b₀ : Cpu} (b : Anchor e a b₀) (prev : Before (stack e.env) m b₀.mem.read)
    (sv : Saved e s b₀) (fx : Fixed e b₀ t) (value : t.regs.get .rax = addr (answer m a)) :
    Calculated e m a s t :=
  ⟨by rw [fx.mem];exact prev,by unfold Saved;rw [fx.mem];exact sv,value,fx.sp,
    fx.kr13.trans b.out⟩

inductive Computation (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : Cpu) : Log → Prop where
  | direct (absent : a.cache = 0) {c : Cpu}
    (check : Segment e s c (testCacheLog e) [])
    (endRun : Segment e c t (fallbackLog e m a) (fallbackAccess m a))
    : Computation e m a s t (testCacheLog e ++ fallbackLog e m a)
  | overflow (present : a.cache ≠ 0) (failed : failedSeed m a = true)
    {c d : Cpu} {x : Log}
    (check : Segment e s c (testCacheLog e) [])
    (seeded : SeedEvidence e m a c d x)
    (endRun : Segment e d t (fallbackLog e m a) (fallbackAccess m a))
    : Computation e m a s t ((testCacheLog e ++ seedStage e x) ++ fallbackLog e m a)
  | checked (present : a.cache ≠ 0) (ok : failedSeed m a = false)
    {c d f g : Cpu} {i : Nat} {x y z : Log}
    (check : Segment e s c (testCacheLog e) [])
    (seeded : SeedEvidence e m a c d x) (keyed : KeyEvidence e m a d f y)
    (searched : FindEvidence e m a f g i z) (pick : Selection m g.mem.read a (area e) i)
    (endRun : Segment e g t (lookupLog e m a i) (lookupAccess e m a i))
    : Computation e m a s t
      ((((testCacheLog e ++ seedStage e x) ++ keyStage e y) ++ findStage e z) ++ lookupLog e m a i)

theorem cacheZero (he : Entry m a) : addr a.cache = 0 ↔ a.cache = 0 := by
  constructor
  · intro eq
    by_contra bad
    have c := he.cache
    rw [ite_eq_right bad] at c
    have bound := c.strideBound.2
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.cache < 2^64)] at zero
    exact bad zero
  · intro eq;rw [eq];rfl

theorem calculate (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e 71 s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read) :
    ∃ t l, Ready e (pos e 63) t ∧ Path e s t l ∧
      Computation e m a s t l ∧ Calculated e m a s t := by
  obtain ⟨c,hc,l₀,mem,ac⟩ := testCache ha h base (a.cache = 0)
    (by rw [base.cache];exact cacheZero he)
  have bc : Before (stack e.env) m c.mem.read := by rw [mem];exact before
  have sc : Saved e s c := by unfold Saved;rw [mem];exact Saved.refl _ _
  by_cases absent : a.cache = 0
  · rw [ite_eq_left absent] at hc
    obtain ⟨t,ht,w,fx,ans⟩ := fallback ha he hc bc ac.sp ac.state ac.ep
    exact ⟨t,_,ht,Path.join l₀.path w.path,
      .direct absent l₀ w,calculated ac bc sc fx ans⟩
  rw [ite_eq_right absent] at hc
  obtain ⟨d,x,hd,l₁,ex,bd,sd,ad,ok⟩ := seedPhase ha he hc ac bc
  have first := Path.join l₀.path l₁
  cases flag : failedSeed m a with
  | true =>
    rw [ite_eq_left flag] at hd
    obtain ⟨t,ht,w,fx,ans⟩ := fallback ha he hd bd ad.sp ad.state ad.ep
    exact ⟨t,_,ht,first.join w.path,
      .overflow absent flag l₀ ex w,calculated ad bd (sc.trans sd) fx ans⟩
  | false =>
    rw [ite_eq_right (by rw [flag];decide : ¬failedSeed m a = true)] at hd
    obtain ⟨f,y,hf,l₂,ey,bf,sf,af,key⟩ := keyPhase ha he hd ad bd (ok flag)
    obtain ⟨g,i,z,hg,l₃,ez,bg,sg,ag,pick⟩ := findPhase ha he hf af bf absent key
    obtain ⟨t,ht,w,fx,ans⟩ := lookupPath ha he hg bg ag.sp ag.state ag.ep pick
    exact ⟨t,_,ht,((first.join l₂).join l₃).join w.path,
      .checked absent flag l₀ ex ey ez pick w,calculated ag bg (((sc.trans sd).trans sf).trans sg) fx ans⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
