import LanternProofs.X86_64.lantern_payload_vote.Count3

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

def read4Trace : List Nat := [396, 403, 407, 410, 414]

def read4Access (a : Args) : List DataAccess := [⟨false,addr (a.view+128),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+120),8⟩]

theorem doRead4 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s396 : Cpu}
    (p396 : At e s396 396)
    (hi : get s396 .rax = accumulate m a 4) :
    ∃ t, At e t 417 ∧
      get t .rdx = matching m a 4 ∧
      get t .rax = accumulate m a 4 ∧
      Fragment a.preset e s396 t read4Trace (read4Access a) := by
  let s403 := next (put s396 .rdx (addr (u64At m (a.view+128)))) 7
  have p403 : At e s403 403 := (p396.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr396 : get s396 .rdi = addr a.view :=
    (p396.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w396 := single (i := load .rdx (addr 128) 7) ha p396 rfl (by decide)
    (show step (load .rdx (addr 128) 7) s396 = s403 from by
      rw [loadStep _ _ _ _ p396.frame.live, viewWord ha p396.frame ptr396 128 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 128) 7) s396 = [⟨false,addr (a.view+128),8⟩] from by
      rw [viewRead,ptr396,← show addr (a.view+128) = addr a.view + addr 128 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s407 := next (put s403 .rcx (addr (u64At m (a.view+32)))) 4
  have p407 : At e s407 407 := (p403.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr403 : get s403 .rdi = addr a.view :=
    (p403.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w403 := single (i := load .rcx (addr 32) 4) ha p403 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s403 = s407 from by
      rw [loadStep _ _ _ _ p403.frame.live, viewWord ha p403.frame ptr403 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s403 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr403,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s410 := flipResult s407
  have p410 : At e s410 410 := p407.flip
  have w407 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p407 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s407 = s410 from flipStep _ p407.frame.live) rfl ⟨rfl,rfl⟩
  let s414 := next (put s410 .rcx (addr (u64At m (a.view+120)))) 4
  have p414 : At e s414 414 := (p410.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr410 : get s410 .rdi = addr a.view :=
    (p410.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w410 := single (i := load .rcx (addr 120) 4) ha p410 rfl (by decide)
    (show step (load .rcx (addr 120) 4) s410 = s414 from by
      rw [loadStep _ _ _ _ p410.frame.live, viewWord ha p410.frame ptr410 120 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 120) 4) s410 = [⟨false,addr (a.view+120),8⟩] from by
      rw [viewRead,ptr410,← show addr (a.view+120) = addr a.view + addr 120 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s417 := meetResult s414
  have p417 : At e s417 417 := p414.meet
  have w414 := single (acs := []) (i := binReg .and .rdx .rcx) ha p414 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s414 = s417 from meetStep _ p414.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w396.append w403).append w407).append w410).append w414)
  refine ⟨s417,p417,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s403,s407,s410,s414,s417,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s403,s407,s410,s414,s417,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
