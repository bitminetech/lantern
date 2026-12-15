import LanternProofs.X86_64.lantern_block_scratch.Attest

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

def loadwithdrawalsTrace : List Nat := [82]

def loadwithdrawalsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+24),8⟩]

theorem doLoadWithdrawals {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s82 : Cpu}
    (p82 : At e s82 82)
    (hi : get s82 .rax = test1 m a) :
    ∃ t, At e t 86 ∧
      get t .rax = test1 m a ∧
      get t .rdx = addr (field m a 24) ∧
      Fragment a.preset e s82 t loadwithdrawalsTrace (loadwithdrawalsAccess a) := by
  let s86 := next (put s82 .rdx (addr (u64At m (a.view+24)))) 4
  have p86 : At e s86 86 := (p82.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr82 : get s82 .rdi = addr a.view :=
    (p82.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w82 := single (i := load .rdx (addr 24) 4) ha p82 rfl (by decide)
    (show step (load .rdx (addr 24) 4) s82 = s86 from by
      rw [loadStep _ _ _ _ p82.frame.live, viewWord ha p82.frame ptr82 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 24) 4) s82 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr82,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  have all := w82
  refine ⟨s86,p86,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s86,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s86,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
