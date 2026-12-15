import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Body

namespace Lantern.Proofs.ARM64.lantern_rlp_uint256

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (value m a) ++ [written e 27 a.out,quietEvent e 28,quietEvent e 29]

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
  obtain ⟨s,p27,hc,bytes,fr,pre⟩ := prepare he ha
  obtain ⟨s28,p28,_,st,w27⟩ := saveWord (i := ⟨27,by decide⟩) he ha p27 11 0 rfl
    (by decide) _ (cursorLt (digitsLe m a)) hc
  have ok := publish he bytes fr st
  let before := (put s28 0 0).advancePC
  have p29 : At e before 29 := (p28.write (d := 0) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval e.prog 28 s28 = before from movZStep _ _ 0 0) ⟨rfl,rfl⟩
  have link : get before 30 = ret e := p29.frame.regs _ (by decide)
  let final := before.setPC (ret e)
  have move : eval e.prog 29 before = final := by
    change e.prog.evalInst retInst before = _
    rw [retStep,link]
  have finalEvent : e.mkEvent (instrs)[29]! before = quietEvent e 29 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨p29.pc, p29.frame.stack, rfl, rfl⟩
  have running := p29.frame.running.trans ha.2.running
  have endWalk := DWalk.last (mkEv := e.mkEvent) running
    (fetch ha.1 p29.frame.code (i := ⟨29,by decide⟩) p29.pc)
    (show isReturn (instrs)[29]! = true from rfl)
    (show (eval e.prog 29 before).status = .Running from move.symm ▸ running)
  change DWalk e.prog e.mkEvent 0 before (eval e.prog 29 before) [e.mkEvent (instrs)[29]! before] at endWalk
  rw [move,finalEvent] at endWalk
  have hpath := pre _ _ (w27 _ _ (w28 _ _ endWalk))
  exact ⟨⟨before,final,hpath,p29.frame.stack,link,ok.1,ok.2,
    ⟨⟨rfl,p29.frame.stack,fun k lo hi => p29.frame.regs k (Or.inr ⟨by omega,by omega⟩),
      p29.frame.regs 18 (by decide)⟩,p29.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint256
