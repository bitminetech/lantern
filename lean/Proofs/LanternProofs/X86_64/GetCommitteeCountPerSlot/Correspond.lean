import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Equal
import LanternProofs.GetCommitteeCountPerSlot.Shared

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

structure Related (e d : Setup) : Prop where
  base : e.layout = d.layout
  preset : e.pr = d.pr
  sp : e.cpu.regs.get .rsp = d.cpu.regs.get .rsp

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : Log}

theorem Related.topEq (h : Related e d) : top e = top d := by unfold top;rw [h.sp]
theorem Related.frameEq (h : Related e d) : frame e = frame d := by unfold frame;rw [h.topEq]
theorem Related.areaEq (h : Related e d) : area e = area d := by unfold area;rw [h.frameEq]

open lantern_get_seed (fnDataBytes)

structure Paired (e d : Setup) (s t : Cpu) (l k : Log) : Prop where
  pc : l.map Prod.fst = k.map Prod.fst
  data : ∀ w, fnDataBytes e.env w (obs s l) = fnDataBytes d.env w (obs t k)
  names : calls e.env (obs s l) = calls d.env (obs t k)

theorem Related.filter (h : Related e d) (p : Val) :
    (!decide (stack e.env p) && !decide (code e.env p)) =
      (!decide (stack d.env p) && !decide (code d.env p)) := by
  have ss : stack e.env p ↔ stack d.env p := by
    unfold stack stackLow;dsimp only [Setup.env];rw [h.sp]
  have cs : code e.env p ↔ code d.env p := by
    unfold Contract.code;dsimp only [Setup.env];rw [h.base]
  rw [decide_eq_decide.mpr ss,decide_eq_decide.mpr cs]

theorem Related.data (h : Related e d) (s t : Cpu) (l k : Log)
    (eq : fnAccessList (obs s l) = fnAccessList (obs t k)) (w : Bool) :
    fnDataBytes e.env w (obs s l) = fnDataBytes d.env w (obs t k) := by
  unfold fnDataBytes
  rw [eq]
  exact congrArg (fun u => List.filter u _) (funext h.filter)

theorem relatedKey (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    {c1 c2 s1 s2 f1 f2 : Cpu}
    (x : KeyVisit e m a c1 s1 f1 l) (y : KeyVisit d b a c2 s2 f2 k) :
    Paired e d s1 s2 l k := by

  have in1 := keyEntry he (room ha he) (x.before.state (space ha) he) (x.before.epoch (space ha) he)
  have in2 := keyEntry hf (room hb hf) (y.before.state (space hb) hf) (y.before.epoch (space hb) hf)
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq,data.argsEq he] at in2 ad2
  have same := Lantern.Proofs.X86_64.lantern_committee_key.sameFootprintAt
    (e₁ := (keyEnv e.layout e.pr s1 e.authority)) (e₂ := (keyEnv d.layout d.pr s2 d.authority))
    (a := keyArgs m a (area e)) (m₁ := s1.mem.read) (m₂ := s2.mem.read)
    (by change e.layout.key = d.layout.key;rw [eq.base])
    (x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm))
  obtain ⟨_,h1,cl1,_,_,acc1,cs1,_⟩ := Lantern.Proofs.X86_64.lantern_committee_key.execution (keyEnv e.layout e.pr s1 e.authority) _ _ in1 x.receipt.admitted
  obtain ⟨_,h2,cl2,_,_,acc2,cs2,_⟩ := Lantern.Proofs.X86_64.lantern_committee_key.execution (keyEnv d.layout d.pr s2 d.authority) _ _ in2 ad2
  have one := closes_unique x.receipt.execution x.receipt.closed h1 cl1
  have two := closes_unique y.receipt.execution y.receipt.closed h2 cl2
  refine ⟨?_,?_,?_⟩
  · exact congrArg (List.map Prod.fst) (one.1.trans (same.1.trans two.1.symm))
  · intro w
    rw [keyData (e := e) x.receipt.execution,keyData (e := d) y.receipt.execution,one.1,two.1]
    unfold dataBytes
    unfold obs
    change accessList (observe s1 _) = _ at acc1
    change accessList (observe s2 _) = _ at acc2
    rw [acc1,acc2,same.2]
    exact congrArg (fun u => List.filter u _) (funext eq.filter)
  · rw [one.1,two.1]
    exact cs1.trans cs2.symm

theorem relatedFind (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a) (present : a.cache ≠ 0)
    {c1 c2 s1 s2 f1 f2 : Cpu}
    (x : FindVisit e m a c1 s1 f1 l) (y : FindVisit d b a c2 s2 f2 k) :
    Paired e d s1 s2 l k ∧ CommitteeFind.ref s1.mem.read (probe a (area e+96)) =
      CommitteeFind.ref s2.mem.read (probe a (area d+96)) := by

  have c := he.cache
  have c' := hf.cache
  rw [ite_eq_right present] at c c'
  have in1 := probeEntry c (room ha he) x.input
  have in2 := probeEntry c' (room hb hf) y.input
  have input := y.input
  rw [← eq.areaEq] at input
  have agree := fun (j : Nat) (lt : j < (probe a (area e+96)).count) =>
    data.hit he c (x.before.cache (space ha) c) (y.before.cache (space hb) c') x.input input (i := j) lt
  refine ⟨?_,by rw [← eq.areaEq];exact resultOfHits agree⟩
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq] at in2 ad2
  have same := Lantern.X86_64.CommitteeFind.sameFootprintAt
    (e₁ := (findEnv e.layout s1 e.authority)) (e₂ := (findEnv d.layout s2 d.authority))
    (a := probe a (area e+96)) (m₁ := s1.mem.read) (m₂ := s2.mem.read)
    (by change e.layout.find = d.layout.find;rw [eq.base])
    (x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm)) agree
  obtain ⟨_,h1,cl1,_,_,_,acc1,cs1,_⟩ := Lantern.X86_64.CommitteeFind.execution (findEnv e.layout s1 e.authority) _ _ in1 x.receipt.admitted
  obtain ⟨_,h2,cl2,_,_,_,acc2,cs2,_⟩ := Lantern.X86_64.CommitteeFind.execution (findEnv d.layout s2 d.authority) _ _ in2 ad2
  have one := closes_unique x.receipt.execution x.receipt.closed h1 cl1
  have two := closes_unique y.receipt.execution y.receipt.closed h2 cl2
  refine ⟨?_,?_,?_⟩
  · exact congrArg (List.map Prod.fst) (one.1.trans (same.1.trans two.1.symm))
  · intro w
    rw [findData (e := e) x.receipt.execution,findData (e := d) y.receipt.execution,one.1,two.1]
    unfold dataBytes
    unfold obs
    change accessList (observe s1 _) = _ at acc1
    change accessList (observe s2 _) = _ at acc2
    rw [acc1,acc2,same.2]
    exact congrArg (fun u => List.filter u _) (funext eq.filter)
  · rw [one.1,two.1]
    exact cs1.trans cs2.symm

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
