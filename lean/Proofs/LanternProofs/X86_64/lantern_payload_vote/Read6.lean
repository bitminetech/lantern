import LanternProofs.X86_64.lantern_payload_vote.Count5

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

def read6Trace : List Nat := [603, 610, 614, 617, 624]

def read6Access (a : Args) : List DataAccess := [⟨false,addr (a.view+160),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+152),8⟩]

theorem doRead6 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s603 : Cpu}
    (p603 : At e s603 603)
    (hi : get s603 .rax = accumulate m a 6) :
    ∃ t, At e t 627 ∧
      get t .rdx = matching m a 6 ∧
      get t .rax = accumulate m a 6 ∧
      Fragment a.preset e s603 t read6Trace (read6Access a) := by
  let s610 := next (put s603 .rdx (addr (u64At m (a.view+160)))) 7
  have p610 : At e s610 610 := (p603.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr603 : get s603 .rdi = addr a.view :=
    (p603.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w603 := single (i := load .rdx (addr 160) 7) ha p603 rfl (by decide)
    (show step (load .rdx (addr 160) 7) s603 = s610 from by
      rw [loadStep _ _ _ _ p603.frame.live, viewWord ha p603.frame ptr603 160 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 160) 7) s603 = [⟨false,addr (a.view+160),8⟩] from by
      rw [viewRead,ptr603,← show addr (a.view+160) = addr a.view + addr 160 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s614 := next (put s610 .rcx (addr (u64At m (a.view+32)))) 4
  have p614 : At e s614 614 := (p610.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr610 : get s610 .rdi = addr a.view :=
    (p610.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w610 := single (i := load .rcx (addr 32) 4) ha p610 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s610 = s614 from by
      rw [loadStep _ _ _ _ p610.frame.live, viewWord ha p610.frame ptr610 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s610 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr610,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s617 := flipResult s614
  have p617 : At e s617 617 := p614.flip
  have w614 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p614 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s614 = s617 from flipStep _ p614.frame.live) rfl ⟨rfl,rfl⟩
  let s624 := next (put s617 .rcx (addr (u64At m (a.view+152)))) 7
  have p624 : At e s624 624 := (p617.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr617 : get s617 .rdi = addr a.view :=
    (p617.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w617 := single (i := load .rcx (addr 152) 7) ha p617 rfl (by decide)
    (show step (load .rcx (addr 152) 7) s617 = s624 from by
      rw [loadStep _ _ _ _ p617.frame.live, viewWord ha p617.frame ptr617 152 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 152) 7) s617 = [⟨false,addr (a.view+152),8⟩] from by
      rw [viewRead,ptr617,← show addr (a.view+152) = addr a.view + addr 152 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s627 := meetResult s624
  have p627 : At e s627 627 := p624.meet
  have w624 := single (acs := []) (i := binReg .and .rdx .rcx) ha p624 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s624 = s627 from meetStep _ p624.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w603.append w610).append w614).append w617).append w624)
  refine ⟨s627,p627,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s610,s614,s617,s624,s627,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s610,s614,s617,s624,s627,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
