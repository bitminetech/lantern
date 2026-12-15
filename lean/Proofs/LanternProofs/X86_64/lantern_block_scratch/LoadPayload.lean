import LanternProofs.X86_64.lantern_block_scratch.Withdrawals

namespace Lantern.Proofs.X86_64.lantern_block_scratch

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def loadpayloadTrace : List Nat := [134]

def loadpayloadAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+32),8⟩]

theorem doLoadPayload {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s134 : Cpu}
    (p134 : At e s134 134)
    (hi : get s134 .rax = test2 m a) :
    ∃ t, At e t 138 ∧
      get t .rax = test2 m a ∧
      get t .rdx = addr (field m a 32) ∧
      Fragment a.preset e s134 t loadpayloadTrace (loadpayloadAccess a) := by
  let s138 := next (put s134 .rdx (addr (u64At m (a.view+32)))) 4
  have p138 : At e s138 138 := (p134.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr134 : get s134 .rdi = addr a.view :=
    (p134.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w134 := single (i := load .rdx (addr 32) 4) ha p134 rfl (by decide)
    (show step (load .rdx (addr 32) 4) s134 = s138 from by
      rw [loadStep _ _ _ _ p134.frame.live, viewWord ha p134.frame ptr134 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 32) 4) s134 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr134,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  have all := w134
  refine ⟨s138,p138,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s138,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s138,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
