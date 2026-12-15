import LanternProofs.X86_64.lantern_block_scratch.Payload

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

def loadtransactionsTrace : List Nat := [186, 190, 194]

def loadtransactionsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+40),8⟩, ⟨false,addr (a.view+48),8⟩]

theorem doLoadTransactions {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s186 : Cpu}
    (p186 : At e s186 186)
    (hi : get s186 .rax = test3 m a) :
    ∃ t, At e t 197 ∧
      get t .rax = test3 m a ∧
      get t .rdx = addr (field m a 40) + addr (field m a 48) ∧
      Fragment a.preset e s186 t loadtransactionsTrace (loadtransactionsAccess a) := by
  let s190 := next (put s186 .rdx (addr (u64At m (a.view+40)))) 4
  have p190 : At e s190 190 := (p186.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr186 : get s186 .rdi = addr a.view :=
    (p186.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w186 := single (i := load .rdx (addr 40) 4) ha p186 rfl (by decide)
    (show step (load .rdx (addr 40) 4) s186 = s190 from by
      rw [loadStep _ _ _ _ p186.frame.live, viewWord ha p186.frame ptr186 40 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 40) 4) s186 = [⟨false,addr (a.view+40),8⟩] from by
      rw [viewRead,ptr186,← show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s194 := next (put s190 .rcx (addr (u64At m (a.view+48)))) 4
  have p194 : At e s194 194 := (p190.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr190 : get s190 .rdi = addr a.view :=
    (p190.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w190 := single (i := load .rcx (addr 48) 4) ha p190 rfl (by decide)
    (show step (load .rcx (addr 48) 4) s190 = s194 from by
      rw [loadStep _ _ _ _ p190.frame.live, viewWord ha p190.frame ptr190 48 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 48) 4) s190 = [⟨false,addr (a.view+48),8⟩] from by
      rw [viewRead,ptr190,← show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s197 := addResult s194 .rdx (get s194 .rcx) 3
  have p197 : At e s197 197 := p194.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w194 := single (acs := []) (i := binReg .add .rdx .rcx) ha p194 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s194 = s197 from addStep _ _ _ p194.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((w186.append w190).append w194)
  refine ⟨s197,p197,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s190,s194,s197,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s190,s194,s197,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
