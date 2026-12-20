import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Phases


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

structure Calculated (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : CPU) : Prop where
  before : Before (stack e.env) m t.mem
  saved : Saved e s t
  value : t.reg 5 = addr (answer m a)
  sp : t.reg 2 = addr (frame e)
  out : t.reg 20 = addr a.out
  k3 : t.reg 3 = e.cpu.reg 3
  k4 : t.reg 4 = e.cpu.reg 4
  k8 : t.reg 8 = e.cpu.reg 8
  k27 : t.reg 27 = e.cpu.reg 27

theorem calculated {b₀ : CPU} (b : Anchor e a b₀) (prev : Before (stack e.env) m b₀.mem)
    (sv : Saved e s b₀) (fx : Fixed e b₀ t) (value : t.reg 5 = addr (answer m a)) :
    Calculated e m a s t :=
  ⟨by rw [fx.mem];exact prev,by unfold Saved;rw [fx.mem];exact sv,value,fx.sp,
    fx.k20.trans b.out,fx.k3.trans b.k3,fx.k4.trans b.k4,fx.k8.trans b.k8,fx.k27.trans b.k27⟩

inductive Computation (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : CPU) : List Event → Prop where
  | direct (absent : a.cache = 0)
    : Computation e m a s t (testCacheLog e ++ fallbackLog e m a)
  | overflow (present : a.cache ≠ 0) (failed : failedSeed m a = true)
    {c d : CPU} {x : List Event}
    (seeded : SeedEvidence e m a c d x)
    : Computation e m a s t ((testCacheLog e ++ seedStage e x) ++ fallbackLog e m a)
  | checked (present : a.cache ≠ 0) (ok : failedSeed m a = false)
    {c d f g : CPU} {i : Nat} {x y z : List Event}
    (seeded : SeedEvidence e m a c d x) (keyed : KeyEvidence e m a d f y)
    (searched : FindEvidence e m a f g i z) (pick : Selection m g.mem a (area e) i)
    : Computation e m a s t
      ((((testCacheLog e ++ seedStage e x) ++ keyStage e y) ++ findStage e a z) ++ lookupLog e m a i)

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
    (h : Ready e (beforeCopy e 34) u s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem) :
    ∃ v t l, Ready e (finalPos e 12) v t ∧ Continuation e u s v t l ∧
      Computation e m a s t l ∧ Calculated e m a s t := by
  obtain ⟨u₀,c,hc,l₀,mem,ac⟩ := testCache ha h base (a.cache = 0)
    (by rw [base.cache];exact cacheZero he)
  have bc : Before (stack e.env) m c.mem := by rw [mem];exact before
  have sc : Saved e s c := by unfold Saved;rw [mem];exact Saved.refl _ _
  by_cases absent : a.cache = 0
  · rw [ite_eq_left absent] at hc
    obtain ⟨v,t,ht,w,fx,ans⟩ := fallback ha he hc bc ac.sp ac.state ac.ep
    exact ⟨v,t,_,ht,Continuation.join l₀.1 w.1,
      .direct absent,calculated ac bc sc fx ans⟩
  rw [ite_eq_right absent] at hc
  obtain ⟨u₁,d,x,hd,l₁,ex,bd,sd,ad,ok⟩ := seedPhase ha he hc ac bc
  have first := Continuation.join l₀.1 l₁
  cases flag : failedSeed m a with
  | true =>
    rw [ite_eq_left flag] at hd
    obtain ⟨v,t,ht,w,fx,ans⟩ := fallback ha he hd bd ad.sp ad.state ad.ep
    exact ⟨v,t,_,ht,first.join w.1,
      .overflow absent flag ex,calculated ad bd (sc.trans sd) fx ans⟩
  | false =>
    rw [ite_eq_right (by rw [flag];decide : ¬failedSeed m a = true)] at hd
    obtain ⟨u₂,f,y,hf,l₂,ey,bf,sf,af,key⟩ := keyPhase ha he hd ad bd (ok flag)
    obtain ⟨u₃,g,i,z,hg,l₃,ez,bg,sg,ag,pick⟩ := findPhase ha he hf af bf absent key
    obtain ⟨v,t,ht,w,fx,ans⟩ := lookupPath ha he hg bg ag.sp ag.state ag.ep pick
    exact ⟨v,t,_,ht,((first.join l₂).join l₃).join w.1,
      .checked absent flag ex ey ez pick,calculated ag bg (((sc.trans sd).trans sf).trans sg) fx ans⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
