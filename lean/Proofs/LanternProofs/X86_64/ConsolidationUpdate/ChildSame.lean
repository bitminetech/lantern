import LanternProofs.X86_64.ConsolidationUpdate.Agreement
import LanternProofs.X86_64.ConsolidationUpdate.Equal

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


variable {d : Env} {n : Memory} {l : Site} {xs ys : Log} {u v : Cpu}

theorem childSame (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (hl' : Layout d a l) (pub : SamePublic e d) (agree : ∀ p, readable a p → m p = n p)
    (h : Call e m a s) (h' : Call d n a u) (w : childView e a l s t xs) (w' : childView d a l u v ys) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs s xs) = dataBytes d false (obs u ys) ∧
    dataBytes e true (obs s xs) = dataBytes d true (obs u ys) ∧
    calls e (obs s xs) = calls d (obs u ys) := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  have adm := enter ha he hl h
  have layer := nestedLayout ha hl h
  have base : target e a = target d a := by rw [target,target,pub.1]
  have lo : low e = low d := by rw [low,low,pub.2.2.2.2.2.1]
  have sp : s.regs.get .rsp = u.regs.get .rsp := by rw [h.sp,h'.sp,lo]
  have eq : tmp e = tmp d := by rw [tmp,tmp,lo]
  have same : ∀ p, reads a s.mem.read (tmp e) p → s.mem.read p = u.mem.read p := by
    intro p hp
    have hr := childRead he inp hp
    have arg := argument he hr
    rw [h.original p (fun sk => hl.separate p arg (inStack ha sk)),agree p hr]
    exact (h'.original p (fun sk => hl'.separate p arg (by
      rw [stack,stackLow,← pub.2.2.2.1,← pub.2.2.2.2.2.1]
      exact inStack ha (by unfold localArea at *;rw [pub.2.2.2.2.2.1];exact sk)))).symm
  unfold Lantern.Reference.GetConsolidationChurnLimit.Entry at ent
  rw [show (childArgs a (tmp e)).fork = a.fork from rfl] at ent
  unfold layers at layer
  unfold childView at w w'
  unfold reads Lantern.Reference.GetConsolidationChurnLimit.readable at same
  rw [show (childArgs a (tmp e)).fork = a.fork from rfl] at same
  rw [← eq] at w'
  by_cases g : a.fork = .gloas
  · have gl : later a = true := decide_eq_true g
    rw [ite_eq_left g] at ent
    rw [ite_eq_left gl] at adm layer w w'
    simp only [ite_eq_left g] at same
    exact Lantern.Proofs.X86_64.GloasConsolidation.agreementIn (d:=lateEnv d a l u) (n:=u.mem.read) layer adm ent base sp pub same w w'
  · have gl : ¬later a = true := by simp [later,g]
    rw [ite_eq_right g] at ent
    have ent : Lantern.Reference.EarlierConsolidation.Entry s.mem.read (childArgs a (tmp e)) := ⟨ent,g⟩
    rw [ite_eq_right gl] at adm layer w w'
    simp only [ite_eq_right g] at same
    exact Lantern.Proofs.X86_64.EarlierConsolidation.agreementIn (d:=earlyEnv d a l u) (n:=u.mem.read) layer adm ent base sp pub same w w'

end Lantern.Proofs.X86_64.ConsolidationUpdate
