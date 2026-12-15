import LanternProofs.E1AbiCheckStores
import LanternProofs.ARM64.lantern_e1_abi_check.Body

namespace Lantern.Proofs.ARM64.lantern_e1_abi_check

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (total m a) ++ [written e 120 a.out,quietEvent e 121,quietEvent e 122]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  outcome : result m a (get final 0).toNat final.mem.read8
  frame : Framed m a final.mem.read8
  abi : (machine).returned e final

private theorem bitFits (m : Lantern.Reference.Memory) (a : Args) :
    Lantern.Reference.E1AbiCheck.ref m a < 2^64 := by
  rw [ref_eq];split <;> decide

theorem execute (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s,p120,hc,fr,pre⟩ := prepare he ha
  obtain ⟨s121,p121,_,st,w120⟩ := saveWord (i := ⟨120,by decide⟩) he ha p120 10 0 rfl
    (by decide) _ (bitFits m a) hc
  have frame := st.frame (d := 0) (by decide) fr
  let before := (put s121 0 0).advancePC
  have p122 : At e before 122 := (p121.write (d := 0) (by decide) _).next
  have w121 := quietStep (i := ⟨121,by decide⟩) ha p121.frame p121.pc rfl rfl
    (show eval e.prog 121 s121 = before from movZStep _ _ 0 0) ⟨rfl,rfl⟩
  have link : get before 30 = ret e := p122.frame.regs _ (by decide)
  let final := before.setPC (ret e)
  have move : eval e.prog 122 before = final := by
    change e.prog.evalInst retInst before = _
    rw [retStep,link]
  have finalEvent : e.mkEvent (instrs)[122]! before = quietEvent e 122 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨p122.pc, p122.frame.stack, rfl, rfl⟩
  have running := p122.frame.running.trans ha.2.running
  have endWalk := DWalk.last (mkEv := e.mkEvent) running
    (fetch ha.1 p122.frame.code (i := ⟨122,by decide⟩) p122.pc)
    (show isReturn (instrs)[122]! = true from rfl)
    (show (eval e.prog 122 before).status = .Running from move.symm ▸ running)
  change DWalk e.prog e.mkEvent 0 before (eval e.prog 122 before) [e.mkEvent (instrs)[122]! before] at endWalk
  rw [move,finalEvent] at endWalk
  have hpath := pre _ _ (w120 _ _ (w121 _ _ endWalk))
  exact ⟨⟨before,final,hpath,p122.frame.stack,link,⟨rfl,st.value⟩,frame,
    ⟨⟨rfl,p122.frame.stack,fun k lo hi => p122.frame.regs k (Or.inr ⟨by omega,by omega⟩),
      p122.frame.regs 18 (by decide)⟩,p122.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.lantern_e1_abi_check
