import LanternProofs.E1QtyStores
import LanternProofs.ARM64.lantern_e1_qty.Body

namespace Lantern.Proofs.ARM64.lantern_e1_qty

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (value m a) ++ [written e 18 a.out,quietEvent e 19,quietEvent e 20]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  outcome : result m a (get final 0).toNat final.mem.read8
  frame : Framed m a final.mem.read8
  abi : (machine).returned e final

theorem execute (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s,p18,hc,bytes,fr,pre⟩ := prepare he ha
  obtain ⟨s19,p19,_,st,w18⟩ := saveWord (i := ⟨18,by decide⟩) he ha p18 11 0 rfl
    (by decide) _ (cursorLt (i := digits (value m a)) (by have := digitsLe m a;omega)) hc
  have ok := publish he bytes fr st
  let before := (put s19 0 0).advancePC
  have p20 : At e before 20 := (p19.write (d := 0) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval e.prog 19 s19 = before from movZStep _ _ 0 0) ⟨rfl,rfl⟩
  have link : get before 30 = ret e := p20.frame.regs _ (by decide)
  let final := before.setPC (ret e)
  have move : eval e.prog 20 before = final := by
    change e.prog.evalInst retInst before = _
    rw [retStep,link]
  have finalEvent : e.mkEvent (instrs)[20]! before = quietEvent e 20 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨p20.pc, p20.frame.stack, rfl, rfl⟩
  have running := p20.frame.running.trans ha.2.running
  have endWalk := DWalk.last (mkEv := e.mkEvent) running
    (fetch ha.1 p20.frame.code (i := ⟨20,by decide⟩) p20.pc)
    (show isReturn (instrs)[20]! = true from rfl)
    (show (eval e.prog 20 before).status = .Running from move.symm ▸ running)
  change DWalk e.prog e.mkEvent 0 before (eval e.prog 20 before) [e.mkEvent (instrs)[20]! before] at endWalk
  rw [move,finalEvent] at endWalk
  have hpath := pre _ _ (w18 _ _ (w19 _ _ endWalk))
  exact ⟨⟨before,final,hpath,p20.frame.stack,link,ok.1,ok.2,
    ⟨⟨rfl,p20.frame.stack,fun k lo hi => p20.frame.regs k (Or.inr ⟨by omega,by omega⟩),
      p20.frame.regs 18 (by decide)⟩,p20.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.lantern_e1_qty
