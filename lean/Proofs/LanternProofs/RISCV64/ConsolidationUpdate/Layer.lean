import LanternProofs.RISCV64.ConsolidationUpdate.Layout

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

variable {l : Site}

theorem below (ha : admitted e m a) (h : Call e m a u s)
    {p : Addr} (sc : (s.reg 2).toNat - 224 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat) :
    stack e p ∧ ¬Within (low e) 64 p := by
  have hl := lowFit ha
  unfold Fits at hl
  rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at sc
  rw [stack,ha.2.stackBound]
  unfold Within low at *
  omega

theorem separation (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a u s)
    (p : Addr) (arg : Lantern.Reference.BalanceChurn.argumentByte (childArgs a (tmp e)) p)
    (sc : (s.reg 2).toNat - 224 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat) : False := by
  have inc := below ha h sc
  rcases arg with (state|scratch|out)|cfg
  · exact hl.separate p (.inl (.inl (.inl state))) inc.1
  · exact hl.separate p (.inl (.inl (.inr (.inl scratch)))) inc.1
  · change Within (low e+32) 8 p at out
    exact inc.2 (by unfold Within at *;omega)
  · exact hl.separate p (.inl (.inr cfg)) inc.1

theorem shiftLayer (ha : admitted e m a) (hl : Layout e a l)
    (h : Call e m a u s) (site : Lantern.Proofs.RISCV64.EarlierConsolidation.Site)
    (g : Lantern.Proofs.RISCV64.BalanceChurn.Layout .balance (Lantern.Proofs.RISCV64.EarlierConsolidation.child e site e.sail e.cpu) a.toLimit site.chain) :
    Lantern.Proofs.RISCV64.BalanceChurn.Layout .balance (Lantern.Proofs.RISCV64.EarlierConsolidation.child e site u s) (childArgs a (tmp e)) site.chain := by
  have inc (p : Addr) (sc : stack (Lantern.Proofs.RISCV64.EarlierConsolidation.child e site u s) p) :
      (s.reg 2).toNat - 224 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat := by
    change (s.reg 2).toNat - 176 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at sc
    omega
  refine ⟨g.preset,rfl,rfl,rfl,rfl,rfl,rfl,g.ram,rfl,g.reachable,g.name,g.win,g.aligned,?_,?_,
    g.epoch,g.slot,g.name1,g.name3,g.win1,g.al1,?_,?_,g.win3,g.al3,?_,?_,?_,g.state,g.scratch,g.sr,g.sw⟩
  · intro i hi
    have lt : i < site.chain.size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)
    exact (h.copy ha (g.perm _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win lt)).2.2.2).trans (g.active i hi)
  · intro p hp
    obtain ⟨rd,_,im,wr⟩ := g.perm p hp
    exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h (inc p x)).1).2,im,wr⟩
  · intro p hp
    obtain ⟨rd,_,im,wr,other⟩ := g.perm1 p hp
    exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h (inc p x)).1).2,im,wr,other⟩
  · intro i hi
    have lt : i < 24 := Nat.lt_of_lt_of_le hi (by decide)
    exact (h.copy ha (g.perm1 _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win1 lt)).2.2.2.1).trans (g.code1 i hi)
  · intro p hp
    obtain ⟨rd,_,im,sep,wr,other⟩ := g.perm3 p hp
    exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h (inc p x)).1).2,im,sep,wr,other⟩
  · intro i hi
    have lt : i < 12 := Nat.lt_of_lt_of_le hi (by unfold Lantern.Proofs.RISCV64.BalanceChurn.slotCode;cases site.chain.preset <;> decide)
    exact (h.copy ha (g.perm3 _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win3 lt)).2.2.2.2.1).trans (g.code3 i hi)
  · exact fun p arg st => separation ha hl h p arg (inc p st)

theorem shiftLate (ha : admitted e m a) (hl : Layout e a l)
    (h : Call e m a u s)
    (g : Lantern.Proofs.RISCV64.GloasConsolidation.Layout a.preset (lateEnv e a l e.sail e.cpu) a.toLimit (lateSite l)) :
    Lantern.Proofs.RISCV64.GloasConsolidation.Layout a.preset (lateEnv e a l u s) (childArgs a (tmp e)) (lateSite l) := by
  have inc (p : Addr) (sc : stack (lateEnv e a l u s) p) :
      (s.reg 2).toNat - 224 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat := by
    change (s.reg 2).toNat - 176 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at sc
    omega
  refine ⟨g.preset,rfl,rfl,rfl,rfl,rfl,rfl,g.ram,rfl,g.reachable,g.name,g.win,g.aligned,?_,?_,
    g.epoch,g.slot,g.name1,g.name3,g.win1,g.al1,?_,?_,g.win3,g.al3,?_,?_,?_,g.state,g.scratch,g.sr,g.sw⟩
  · intro i hi
    have lt : i < (lateSite l).size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)
    exact (h.copy ha (g.perm _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win lt)).2.2.2).trans (g.active i hi)
  · intro p hp
    obtain ⟨rd,_,im,wr⟩ := g.perm p hp
    exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h (inc p x)).1).2,im,wr⟩
  · intro p hp
    obtain ⟨rd,_,im,wr,other⟩ := g.perm1 p hp
    exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h (inc p x)).1).2,im,wr,other⟩
  · intro i hi
    have lt : i < 24 := Nat.lt_of_lt_of_le hi (by decide)
    exact (h.copy ha (g.perm1 _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win1 lt)).2.2.2.1).trans (g.code1 i hi)
  · intro p hp
    obtain ⟨rd,_,im,sep,wr,other⟩ := g.perm3 p hp
    exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h (inc p x)).1).2,im,sep,wr,other⟩
  · intro i hi
    have lt : i < 12 := Nat.lt_of_lt_of_le hi (by unfold Lantern.Proofs.RISCV64.GloasConsolidation.slotCode;cases (lateSite l).preset <;> decide)
    exact (h.copy ha (g.perm3 _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win3 lt)).2.2.2.2.1).trans (g.code3 i hi)
  · exact fun p arg st => separation ha hl h p arg (inc p st)

theorem nestedLayout (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a u s) :
    layers e a l u s (childArgs a (tmp e)) := by
  have g := hl.inner
  unfold layers at g ⊢
  split at g
  next z =>
    rw [ite_eq_left z]
    exact shiftLate ha hl h g
  next z =>
    rw [ite_eq_right z]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,g.ram,rfl,g.reachable,g.name,g.win,g.aligned,?_,?_,
      shiftLayer ha hl h l g.inner,?_,?_,g.state,g.scratch,g.sr,g.sw⟩
    · intro i hi
      have lt : i < 76 := Nat.lt_of_lt_of_le hi (by decide)
      exact (h.copy ha (g.perm _ (Lantern.Proofs.RISCV64.ActivationChurn.byteIn g.win lt)).2.2.2).trans (g.target i hi)
    · intro p hp
      obtain ⟨rd,_,im,wr⟩ := g.perm p hp
      exact ⟨rd,fun x => wr (ha.2.stackPerm p (below ha h x).1).2,im,wr⟩
    · intro p hp
      have nw : ¬e.canWrite p 1 = true := by
        rcases hp with active|epoch|slot
        · exact (g.inner.perm p active).2.2.2
        · exact (g.inner.perm1 p epoch).2.2.2.1
        · exact (g.inner.perm3 p slot).2.2.2.2.1
      exact ⟨fun x => nw (ha.2.stackPerm p (below ha h x).1).2,(g.separated p hp).2⟩
    · exact separation ha hl h

end Lantern.Proofs.RISCV64.ConsolidationUpdate
