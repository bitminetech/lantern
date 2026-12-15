import LanternProofs.E1HexStores
import LanternProofs.ARM64.lantern_e1_hex.Body

namespace Lantern.Proofs.ARM64.lantern_e1_hex

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e m a ++ [quietEvent e 22,quietEvent e 23]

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
  obtain ⟨s22,p22,bytes,fr,pre⟩ := prepare he ha
  let before := (put s22 0 0).advancePC
  have p23 : At e before 23 := (p22.write (d := 0) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval e.prog 22 s22 = before from movZStep _ _ 0 0) ⟨rfl,rfl⟩
  have link : get before 30 = ret e := p23.frame.regs _ (by decide)
  let final := before.setPC (ret e)
  have move : eval e.prog 23 before = final := by
    change e.prog.evalInst retInst before = _
    rw [retStep,link]
  have finalEvent : e.mkEvent (instrs)[23]! before = quietEvent e 23 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨p23.pc, p23.frame.stack, rfl, rfl⟩
  have running := p23.frame.running.trans ha.2.running
  have endWalk := DWalk.last (mkEv := e.mkEvent) running
    (fetch ha.1 p23.frame.code (i := ⟨23,by decide⟩) p23.pc)
    (show isReturn (instrs)[23]! = true from rfl)
    (show (eval e.prog 23 before).status = .Running from move.symm ▸ running)
  change DWalk e.prog e.mkEvent 0 before (eval e.prog 23 before) [e.mkEvent (instrs)[23]! before] at endWalk
  rw [move,finalEvent] at endWalk
  have hpath := pre _ _ (w22 _ _ endWalk)
  exact ⟨⟨before,final,hpath,p23.frame.stack,link,⟨rfl,bytes⟩,fr,
    ⟨⟨rfl,p23.frame.stack,fun k lo hi => p23.frame.regs k (Or.inr ⟨by omega,by omega⟩),
      p23.frame.regs 18 (by decide)⟩,p23.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.lantern_e1_hex
