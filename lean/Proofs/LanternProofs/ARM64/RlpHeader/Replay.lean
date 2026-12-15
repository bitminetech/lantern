import LanternProofs.RlpHeaderStores
import LanternProofs.ARM64.RlpHeader.Body

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (len m a) ++ [written e 16 a.out,quietEvent e 17,quietEvent e 18]

structure Completed (forward : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  outcome : result forward m a (get final 0).toNat final.mem.read8
  frame : Framed m a final.mem.read8
  abi : (machine forward).returned e final

theorem execute (he : Entry m a) (ha : admitted forward e m a) : Nonempty (Completed forward e m a) := by
  obtain ⟨s,p16,hc,bytes,fr,pre⟩ := prepare he ha
  obtain ⟨s17,p17,_,st,w16⟩ := saveWord (i := ⟨16,by decide⟩) he ha p16 11 0 rfl
    (by decide) _ (cursorLt forward (digitsLe m a)) hc
  have ok := publish he bytes fr st
  let before := (put s17 0 0).advancePC
  have p18 : At e before 18 := (p17.write (d := 0) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval forward e.prog 17 s17 = before from movZStep _ _ 0 0) ⟨rfl,rfl⟩
  have link : get before 30 = ret e := p18.frame.regs _ (by decide)
  let final := before.setPC (ret e)
  have move : eval forward e.prog 18 before = final := by
    change e.prog.evalInst retInst before = _
    rw [retStep,link]
  have finalEvent : e.mkEvent (instrs forward)[18]! before = quietEvent e 18 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨p18.pc, p18.frame.stack, rfl, rfl⟩
  have running := p18.frame.running.trans ha.2.running
  have endWalk := DWalk.last (mkEv := e.mkEvent) running
    (fetch ha.1 p18.frame.code (i := ⟨18,by decide⟩) p18.pc)
    (show isReturn (instrs forward)[18]! = true from rfl)
    (show (eval forward e.prog 18 before).status = .Running from move.symm ▸ running)
  change DWalk e.prog e.mkEvent 0 before (eval forward e.prog 18 before) [e.mkEvent (instrs forward)[18]! before] at endWalk
  rw [move,finalEvent] at endWalk
  have hpath := pre _ _ (w16 _ _ (w17 _ _ endWalk))
  exact ⟨⟨before,final,hpath,p18.frame.stack,link,ok.1,ok.2,
    ⟨⟨rfl,p18.frame.stack,fun k lo hi => p18.frame.regs k (Or.inr ⟨by omega,by omega⟩),
      p18.frame.regs 18 (by decide)⟩,p18.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.RlpHeader
