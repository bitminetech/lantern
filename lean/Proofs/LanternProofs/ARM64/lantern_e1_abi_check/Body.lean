import LanternProofs.E1AbiCheckStores
import LanternProofs.ARM64.lantern_e1_abi_check.Setup

namespace Lantern.Proofs.ARM64.lantern_e1_abi_check

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def tailEvents (e : Env) (v : Word) :=
  [quietEvent e 117,quietEvent e 118] ++ (if v = 0 then [quietEvent e 119] else [])

theorem branchStep (p : Program) (s : State) :
    p.evalInst (.cbz .W64 true (r 11) 8) s =
      (if get s 11 = 0 then s.advancePC else s.setPC (s.pc + 8)) := by
  by_cases h : get s 11 = 0 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,h,show s.readReg64 (r 11) = get s 11 from rfl]

theorem finish (ha : admitted e m a) {v : Word} (p : At e s 117) (val : get s 11 = v) :
    ∃ t, At e t 120 ∧ t.mem = s.mem ∧ get t 10 = addr (if v = 0 then 1 else 0) ∧
      Fragment e s t (tailEvents e v) := by
  let u := (put s 10 0).advancePC
  have pu : At e u 118 := (p.write (d := 10) (by decide) _).next
  have w := quietStep (i := ⟨117,by decide⟩) ha p.frame p.pc rfl rfl
    (show eval e.prog 117 s = u from movZStep _ _ 10 0) ⟨rfl,rfl⟩
  have sem : eval e.prog 118 u = (if v = 0 then u.advancePC else u.setPC (u.pc + 8)) := by
    change e.prog.evalInst (.cbz .W64 true (r 11) 8) u = _
    rw [branchStep,show get u 11 = v from val]
  have wb := quietStep (i := ⟨118,by decide⟩) ha pu.frame pu.pc rfl rfl sem ⟨rfl,rfl⟩
  by_cases h : v = 0
  · simp only [h,ite_true,tailEvents] at wb ⊢
    let t := (put u.advancePC 10 1).advancePC
    have pt : At e t 120 := (pu.next.write (d := 10) (by decide) _).next
    have wt := quietStep (i := ⟨119,by decide⟩) ha pu.next.frame pu.next.pc rfl rfl
      (show eval e.prog 119 u.advancePC = t from movZStep _ _ 10 1) ⟨rfl,rfl⟩
    exact ⟨t,pt,rfl,rfl,fragmentAppend (fragmentAppend w wb) wt⟩
  · simp only [h,ite_false,tailEvents] at wb ⊢
    have all := fragmentAppend w wb
    exact ⟨_,pu.movePc 8 (by decide),rfl,rfl,all⟩

def prefixTrace (e : Env) (a : Args) (v : Lantern.Reference.Address) := scanEvents e a ++ tailEvents e v

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 120 ∧ get t 10 = addr (ref m a) ∧ Framed m a t.mem.read8 ∧
      Fragment e e.state t (prefixTrace e a (total m a)) := by
  obtain ⟨s,p,mem,val,w⟩ := scan he ha
  obtain ⟨t,pt,mt,vt,wt⟩ := finish ha p val
  refine ⟨t,pt,by rw [ref_eq];exact vt,?_,fragmentAppend w wt⟩
  rw [mt,mem];exact fun q _ => ha.2.memory q

end Lantern.Proofs.ARM64.lantern_e1_abi_check
