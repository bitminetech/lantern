import LanternProofs.X86_64.lantern_payload_vote.Count2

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

def read3Trace : List Nat := [297, 301, 305, 308, 312]

def read3Access (a : Args) : List DataAccess := [⟨false,addr (a.view+112),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+104),8⟩]

theorem doRead3 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s297 : Cpu}
    (p297 : At e s297 297)
    (hi : get s297 .rax = accumulate m a 3) :
    ∃ t, At e t 315 ∧
      get t .rdx = matching m a 3 ∧
      get t .rax = accumulate m a 3 ∧
      Fragment a.preset e s297 t read3Trace (read3Access a) := by
  let s301 := next (put s297 .rdx (addr (u64At m (a.view+112)))) 4
  have p301 : At e s301 301 := (p297.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr297 : get s297 .rdi = addr a.view :=
    (p297.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w297 := single (i := load .rdx (addr 112) 4) ha p297 rfl (by decide)
    (show step (load .rdx (addr 112) 4) s297 = s301 from by
      rw [loadStep _ _ _ _ p297.frame.live, viewWord ha p297.frame ptr297 112 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 112) 4) s297 = [⟨false,addr (a.view+112),8⟩] from by
      rw [viewRead,ptr297,← show addr (a.view+112) = addr a.view + addr 112 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s305 := next (put s301 .rcx (addr (u64At m (a.view+32)))) 4
  have p305 : At e s305 305 := (p301.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr301 : get s301 .rdi = addr a.view :=
    (p301.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w301 := single (i := load .rcx (addr 32) 4) ha p301 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s301 = s305 from by
      rw [loadStep _ _ _ _ p301.frame.live, viewWord ha p301.frame ptr301 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s301 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr301,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s308 := flipResult s305
  have p308 : At e s308 308 := p305.flip
  have w305 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p305 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s305 = s308 from flipStep _ p305.frame.live) rfl ⟨rfl,rfl⟩
  let s312 := next (put s308 .rcx (addr (u64At m (a.view+104)))) 4
  have p312 : At e s312 312 := (p308.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr308 : get s308 .rdi = addr a.view :=
    (p308.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w308 := single (i := load .rcx (addr 104) 4) ha p308 rfl (by decide)
    (show step (load .rcx (addr 104) 4) s308 = s312 from by
      rw [loadStep _ _ _ _ p308.frame.live, viewWord ha p308.frame ptr308 104 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 104) 4) s308 = [⟨false,addr (a.view+104),8⟩] from by
      rw [viewRead,ptr308,← show addr (a.view+104) = addr a.view + addr 104 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s315 := meetResult s312
  have p315 : At e s315 315 := p312.meet
  have w312 := single (acs := []) (i := binReg .and .rdx .rcx) ha p312 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s312 = s315 from meetStep _ p312.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w297.append w301).append w305).append w308).append w312)
  refine ⟨s315,p315,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s301,s305,s308,s312,s315,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s301,s305,s308,s312,s315,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
