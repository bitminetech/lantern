import LanternProofs.AppDbRecordStores
import LanternProofs.ARM64.lantern_app_db_record.Body

namespace Lantern.Proofs.ARM64.lantern_app_db_record

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a m ++ [written e 19 a.out,quietEvent e 20,quietEvent e 21]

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
  obtain ⟨s,p19,hc,fr,pre⟩ := prepare he ha
  obtain ⟨s20,p20,_,st,w19⟩ := saveWord (i := ⟨19,by decide⟩) he ha p19 14 0 rfl
    (by decide) _ (bitFits he) hc
  have frame := st.frame (d := 0) (by decide) fr
  let before := (put s20 0 0).advancePC
  have p21 : At e before 21 := (p20.write (d := 0) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval e.prog 20 s20 = before from movZStep _ _ 0 0) ⟨rfl,rfl⟩
  have link : get before 30 = ret e := p21.frame.regs _ (by decide)
  let final := before.setPC (ret e)
  have move : eval e.prog 21 before = final := by
    change e.prog.evalInst retInst before = _
    rw [retStep,link]
  have finalEvent : e.mkEvent (instrs)[21]! before = quietEvent e 21 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨p21.pc, p21.frame.stack, rfl, rfl⟩
  have running := p21.frame.running.trans ha.2.running
  have endWalk := DWalk.last (mkEv := e.mkEvent) running
    (fetch ha.1 p21.frame.code (i := ⟨21,by decide⟩) p21.pc)
    (show isReturn (instrs)[21]! = true from rfl)
    (show (eval e.prog 21 before).status = .Running from move.symm ▸ running)
  change DWalk e.prog e.mkEvent 0 before (eval e.prog 21 before) [e.mkEvent (instrs)[21]! before] at endWalk
  rw [move,finalEvent] at endWalk
  have hpath := pre _ _ (w19 _ _ (w20 _ _ endWalk))
  exact ⟨⟨before,final,hpath,p21.frame.stack,link,⟨rfl,st.value⟩,frame,
    ⟨⟨rfl,p21.frame.stack,fun k lo hi => p21.frame.regs k (Or.inr ⟨by omega,by omega⟩),
      p21.frame.regs 18 (by decide)⟩,p21.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.lantern_app_db_record
