import LanternProofs.X86_64.ConsolidationUpdate.Viewed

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


variable {l : Site} {tr : Log}

structure Resume (e : Env) (m : Memory) (a : Args) (t : Cpu) : Prop where
  ready : Ready e a t 39
  saved : Saved e t.mem.read
  original : Original e m t.mem.read
  status : (t.regs.get .rax).toNat = BalanceCall.status m a.toBalance
  rateAt : (t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e) (rate .consolidation m a)

theorem resume (ha : admitted e m a) (h : Call e m a s)
    {w : Env} (cpu : w.cpu = s) (bound : w.bound = 168 ∨ w.bound = 216)
    (live : t.ms = none) (ret : Returned w t)
    (same : ∀ q, ¬Within (tmp e) 8 q → ¬stack w q → t.mem.read q = s.mem.read q)
    (res : (t.regs.get .rax).toNat = BalanceCall.status m a.toBalance ∧
      ((t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e) (rate .consolidation m a))) :
    Resume e m a t := by
  have sub := stackSub ha h cpu bound
  have outside : Original e m t.mem.read :=
    fun q ns => (same q (fun ht => ns (localByte ha (i:=40) (by decide) ht))
      (fun hs => ns (sub _ hs).1)).trans (h.original q ns)
  unfold Returned at ret
  rw [cpu] at ret
  refine ⟨⟨?_,live,?_,h.kept.trans ret.2.2.1,ret.2.2.2,
    fun q _ ns => (outside q ns).trans (ha.2.1.memory q).symm⟩,
    h.saved.keep ha ?_,outside,res.1,res.2⟩
  · rw [ret.1,h.sp,h.ret]
  · rw [ret.2.1,h.sp];exact (BitVec.ofNat_add _ 8).symm
  · intro q hq
    exact same _ (by unfold Within tmp at *;omega) (fun hs => Nat.not_lt.mpr hq.1 (sub _ hs).2)

def childView (e : Env) (a : Args) (l : Site) (s t : Cpu) (tr : Log) :=
  if later a then Lantern.Proofs.X86_64.GloasConsolidation.Observed (lateEnv e a l s) e a.preset s.mem.read (childArgs a (tmp e)) (lateSite l) t tr
  else Lantern.Proofs.X86_64.EarlierConsolidation.Viewed (earlyEnv e a l s) e s.mem.read (childArgs a (tmp e)) l t tr

set_option linter.constructorNameAsVariable false in
theorem runLimit (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Call e m a s) :
    ∃ t tr, childView e a l s t tr ∧ Resume e m a t := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  have adm := enter ha he hl h
  have layer := nestedLayout ha hl h
  have ee := ent
  unfold Lantern.Reference.GetConsolidationChurnLimit.Entry at ent
  rw [show (childArgs a (tmp e)).fork = a.fork from rfl] at ent
  unfold layers at layer
  by_cases g : a.fork = .gloas
  · have late : later a = true := decide_eq_true g
    rw [ite_eq_left g] at ent
    rw [ite_eq_left late] at adm layer
    have inc := stackSub (w:=lateEnv e a l s) ha h rfl (.inl rfl)
    obtain ⟨t,tr,o,r,live,st,res⟩ := Lantern.Proofs.X86_64.GloasConsolidation.evalIn layer adm ent e (fun p hp => inStack ha (inc p hp).1)
    refine ⟨t,tr,by rw [childView,ite_eq_left late];exact o,
      resume (w:=lateEnv e a l s) ha h rfl (.inl rfl) live r st ?_⟩
    unfold Lantern.Reference.GloasConsolidation.result at res
    with_reducible exact inp.returned (code:=(t.regs.get .rax).toNat) (b:=t.mem.read) (tmp:=tmp e) ee res
  · have early : ¬later a = true := by simp [later,g]
    rw [ite_eq_right g] at ent
    rw [ite_eq_right early] at adm layer
    have inc := stackSub (w:=earlyEnv e a l s) ha h rfl (.inr rfl)
    obtain ⟨t,tr,o,r,live,st,res⟩ := Lantern.Proofs.X86_64.EarlierConsolidation.evalIn layer adm ⟨ent,g⟩ (viewer:=e) (fun p hp => inStack ha (inc p hp).1)
    refine ⟨t,tr,by rw [childView,ite_eq_right early];exact o,
      resume (w:=earlyEnv e a l s) ha h rfl (.inr rfl) live r st ?_⟩
    unfold Lantern.Reference.EarlierConsolidation.result at res
    with_reducible exact inp.returned (code:=(t.regs.get .rax).toNat) (b:=t.mem.read) (tmp:=tmp e) ee res

end Lantern.Proofs.X86_64.ConsolidationUpdate
