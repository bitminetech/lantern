import LanternProofs.X86_64.ConsolidationUpdate.Call

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {l : Site}

theorem stackSub (ha : admitted e m a) (h : Call e m a s) {w : Env}
    (cpu : w.cpu = s) (bound : w.bound = 168 ∨ w.bound = 216)
    (q : Val) (hs : stack w q) : localArea e q ∧ q.toNat < low e + 8 := by
  have z := room ha
  have eq : stackLow w = addr (low e + 8 - w.bound) := by
    rw [stackLow,cpu,h.sp]
    change addr (low e) + addr 8 - addr w.bound = _
    have top : w.bound ≤ low e + 8 := by unfold low;omega
    have val : addr (low e+8-w.bound) + addr w.bound = addr (low e+8) := by
      rw [addr,addr,← BitVec.ofNat_add,Nat.sub_add_cancel top]
    rw [← BitVec.ofNat_add]
    change addr (low e+8) - _ = _
    rw [← val,BitVec.add_sub_cancel]
  rw [stack,eq,BitVec.toNat_sub,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold low;omega : low e+8-w.bound < 2^64)] at hs
  have := q.isLt
  unfold localArea Within low at *
  omega

theorem innerSep (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a s) {w : Env}
    (cpu : w.cpu = s) (bound : w.bound = 168 ∨ w.bound = 216)
    (p : Val) (hp : Lantern.Reference.BalanceChurn.argumentByte (childArgs a (tmp e)) p) (hs : stack w p) : False := by
  have sub := stackSub ha h cpu bound p hs
  have u := inStack ha sub.1
  rcases hp with (b|b|b)|b
  · exact hl.separate p (.inl (.inl (.inl b))) u
  · exact hl.separate p (.inl (.inl (.inr (.inl b)))) u
  · have : Within (tmp e) 8 p := b
    unfold Within tmp at this;omega
  · exact hl.separate p (.inl (.inr b)) u

theorem nestedLayout (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a s) :
    layers e a l s (childArgs a (tmp e)) := by
  have inner := hl.inner
  unfold layers at inner ⊢
  have state := fun p hp => ha.2.1.readPerm p (.inl hp)
  split
  next late =>
    rw [ite_eq_left late] at inner
    exact ⟨inner.preset,rfl,rfl,rfl,rfl,inner.link,inner.reach,inner.name,inner.canon,inner.perm,
      inner.disjoint,inner.code,inner.loaded,innerSep (w:=lateEnv e a l s) ha hl h rfl (.inl rfl),state,hl.scratch⟩
  next early =>
    rw [ite_eq_right early] at inner
    have d := inner.nested
    exact ⟨rfl,rfl,rfl,rfl,
      ⟨d.preset,rfl,rfl,rfl,rfl,d.link,d.reach,d.name,d.canon,d.perm,d.disjoint,d.code,d.loaded,
        innerSep (w:=Lantern.Proofs.X86_64.EarlierConsolidation.child (earlyEnv e a l s) l s) ha hl h rfl (.inl rfl),state,hl.scratch⟩,
      inner.reach,inner.name,inner.canon,inner.perm,inner.disjoint,inner.code,inner.loaded,
      innerSep (w:=earlyEnv e a l s) ha hl h rfl (.inr rfl),state,hl.scratch⟩

theorem transport (ha : admitted e m a) (hl : Layout e a l) (pre : Call e m a s) :
    (sub e a l s).loaded s.mem := by
  have v := ha.2.1
  have ld := v.loaded
  rw [hl.loaded] at ld
  have outside (p : Val) (ns : ¬stack e p) : s.mem.read p = e.cpu.mem.read p :=
    (pre.original p (fun t => ns (inStack ha t))).trans (v.memory p).symm
  have inner := hl.inner
  have perm := hl.perm
  unfold layers at inner
  unfold sub at ld ⊢
  split
  next late =>
    rw [ite_eq_left late] at inner ld
    simp only [late,ite_true] at perm
    obtain ⟨body,hc,h1,h3⟩ := ld.2
    obtain ⟨_,_,_,_,_,_,_,p1,p3,_⟩ := inner.link
    refine ⟨Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree body ?_,Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree hc ?_,Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree h1 ?_,?_⟩
    · intro i
      apply outside
      intro st
      apply (perm _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (Lantern.Proofs.X86_64.GloasConsolidation.linkedBytes_size _ _))
    · intro i
      apply outside
      intro st
      apply (inner.perm _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (lantern_get_total_active_balance.linkedBytes_size _ _))
    · intro i
      apply outside
      intro st
      apply (p1 _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) i.isLt
    · intro i hi
      apply Eq.trans _ (h3 i hi)
      apply outside
      intro st
      apply (p3 _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by rw [lantern_get_total_active_balance.c3Bytes_size]; decide) hi
  next early =>
    rw [ite_eq_right early] at inner ld
    simp only [ite_eq_right early] at perm
    refine ⟨Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree ld.2.1 ?_,?_⟩
    · intro i
      apply outside
      intro st
      apply (perm _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (Lantern.Proofs.X86_64.EarlierConsolidation.linkedBytes_size _))
    obtain ⟨body,hc,h1,h3⟩ := ld.2.2
    obtain ⟨_,_,_,_,_,_,_,p1,p3,_⟩ := inner.nested.link
    refine ⟨Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree body ?_,Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree hc ?_,Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree h1 ?_,?_⟩
    · intro i
      apply outside
      intro st
      apply (inner.perm _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (Lantern.Proofs.X86_64.BalanceChurn.linkedBytes_size _ _))
    · intro i
      apply outside
      intro st
      apply (inner.nested.perm _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq i.isLt (lantern_get_total_active_balance.linkedBytes_size _ _))
    · intro i
      apply outside
      intro st
      apply (p1 _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) i.isLt
    · intro i hi
      apply Eq.trans _ (h3 i hi)
      apply outside
      intro st
      apply (p3 _ ?_).2.2 (v.stackPerm _ st).2
      exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by rw [lantern_get_total_active_balance.c3Bytes_size]; decide) hi

end Lantern.Proofs.X86_64.ConsolidationUpdate
