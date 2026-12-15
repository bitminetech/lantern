import LanternProofs.X86_64.lantern_payload_vote.Count6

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

def read7Trace : List Nat := [708, 715, 719, 722, 729]

def read7Access (a : Args) : List DataAccess := [⟨false,addr (a.view+176),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+168),8⟩]

theorem doRead7 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s708 : Cpu}
    (p708 : At e s708 708)
    (hi : get s708 .rax = accumulate m a 7) :
    ∃ t, At e t 732 ∧
      get t .rdx = matching m a 7 ∧
      get t .rax = accumulate m a 7 ∧
      Fragment a.preset e s708 t read7Trace (read7Access a) := by
  let s715 := next (put s708 .rdx (addr (u64At m (a.view+176)))) 7
  have p715 : At e s715 715 := (p708.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr708 : get s708 .rdi = addr a.view :=
    (p708.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w708 := single (i := load .rdx (addr 176) 7) ha p708 rfl (by decide)
    (show step (load .rdx (addr 176) 7) s708 = s715 from by
      rw [loadStep _ _ _ _ p708.frame.live, viewWord ha p708.frame ptr708 176 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 176) 7) s708 = [⟨false,addr (a.view+176),8⟩] from by
      rw [viewRead,ptr708,← show addr (a.view+176) = addr a.view + addr 176 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s719 := next (put s715 .rcx (addr (u64At m (a.view+32)))) 4
  have p719 : At e s719 719 := (p715.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr715 : get s715 .rdi = addr a.view :=
    (p715.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w715 := single (i := load .rcx (addr 32) 4) ha p715 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s715 = s719 from by
      rw [loadStep _ _ _ _ p715.frame.live, viewWord ha p715.frame ptr715 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s715 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr715,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s722 := flipResult s719
  have p722 : At e s722 722 := p719.flip
  have w719 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p719 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s719 = s722 from flipStep _ p719.frame.live) rfl ⟨rfl,rfl⟩
  let s729 := next (put s722 .rcx (addr (u64At m (a.view+168)))) 7
  have p729 : At e s729 729 := (p722.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr722 : get s722 .rdi = addr a.view :=
    (p722.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w722 := single (i := load .rcx (addr 168) 7) ha p722 rfl (by decide)
    (show step (load .rcx (addr 168) 7) s722 = s729 from by
      rw [loadStep _ _ _ _ p722.frame.live, viewWord ha p722.frame ptr722 168 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 168) 7) s722 = [⟨false,addr (a.view+168),8⟩] from by
      rw [viewRead,ptr722,← show addr (a.view+168) = addr a.view + addr 168 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s732 := meetResult s729
  have p732 : At e s732 732 := p729.meet
  have w729 := single (acs := []) (i := binReg .and .rdx .rcx) ha p729 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s729 = s732 from meetStep _ p729.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w708.append w715).append w719).append w722).append w729)
  refine ⟨s732,p732,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s715,s719,s722,s729,s732,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s715,s719,s722,s729,s732,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
