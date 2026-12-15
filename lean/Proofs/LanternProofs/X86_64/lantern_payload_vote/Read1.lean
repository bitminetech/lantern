import LanternProofs.X86_64.lantern_payload_vote.Count0

namespace Lantern.Proofs.X86_64.lantern_payload_vote

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def read1Trace : List Nat := [99, 103, 107, 110, 114]

def read1Access (a : Args) : List DataAccess := [⟨false,addr (a.view+80),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+72),8⟩]

theorem doRead1 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s99 : Cpu}
    (p99 : At e s99 99)
    (hi : get s99 .rax = accumulate m a 1) :
    ∃ t, At e t 117 ∧
      get t .rdx = matching m a 1 ∧
      get t .rax = accumulate m a 1 ∧
      Fragment a.preset e s99 t read1Trace (read1Access a) := by
  let s103 := next (put s99 .rdx (addr (u64At m (a.view+80)))) 4
  have p103 : At e s103 103 := (p99.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr99 : get s99 .rdi = addr a.view :=
    (p99.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w99 := single (i := load .rdx (addr 80) 4) ha p99 rfl (by decide)
    (show step (load .rdx (addr 80) 4) s99 = s103 from by
      rw [loadStep _ _ _ _ p99.frame.live, viewWord ha p99.frame ptr99 80 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 80) 4) s99 = [⟨false,addr (a.view+80),8⟩] from by
      rw [viewRead,ptr99,← show addr (a.view+80) = addr a.view + addr 80 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s107 := next (put s103 .rcx (addr (u64At m (a.view+32)))) 4
  have p107 : At e s107 107 := (p103.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr103 : get s103 .rdi = addr a.view :=
    (p103.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w103 := single (i := load .rcx (addr 32) 4) ha p103 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s103 = s107 from by
      rw [loadStep _ _ _ _ p103.frame.live, viewWord ha p103.frame ptr103 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s103 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr103,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s110 := flipResult s107
  have p110 : At e s110 110 := p107.flip
  have w107 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p107 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s107 = s110 from flipStep _ p107.frame.live) rfl ⟨rfl,rfl⟩
  let s114 := next (put s110 .rcx (addr (u64At m (a.view+72)))) 4
  have p114 : At e s114 114 := (p110.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr110 : get s110 .rdi = addr a.view :=
    (p110.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w110 := single (i := load .rcx (addr 72) 4) ha p110 rfl (by decide)
    (show step (load .rcx (addr 72) 4) s110 = s114 from by
      rw [loadStep _ _ _ _ p110.frame.live, viewWord ha p110.frame ptr110 72 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 72) 4) s110 = [⟨false,addr (a.view+72),8⟩] from by
      rw [viewRead,ptr110,← show addr (a.view+72) = addr a.view + addr 72 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s117 := meetResult s114
  have p117 : At e s117 117 := p114.meet
  have w114 := single (acs := []) (i := binReg .and .rdx .rcx) ha p114 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s114 = s117 from meetStep _ p114.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w99.append w103).append w107).append w110).append w114)
  refine ⟨s117,p117,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s103,s107,s110,s114,s117,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s103,s107,s110,s114,s117,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
