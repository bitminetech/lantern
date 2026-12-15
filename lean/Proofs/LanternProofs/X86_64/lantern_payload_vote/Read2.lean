import LanternProofs.X86_64.lantern_payload_vote.Count1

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

def read2Trace : List Nat := [198, 202, 206, 209, 213]

def read2Access (a : Args) : List DataAccess := [⟨false,addr (a.view+96),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+88),8⟩]

theorem doRead2 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s198 : Cpu}
    (p198 : At e s198 198)
    (hi : get s198 .rax = accumulate m a 2) :
    ∃ t, At e t 216 ∧
      get t .rdx = matching m a 2 ∧
      get t .rax = accumulate m a 2 ∧
      Fragment a.preset e s198 t read2Trace (read2Access a) := by
  let s202 := next (put s198 .rdx (addr (u64At m (a.view+96)))) 4
  have p202 : At e s202 202 := (p198.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr198 : get s198 .rdi = addr a.view :=
    (p198.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w198 := single (i := load .rdx (addr 96) 4) ha p198 rfl (by decide)
    (show step (load .rdx (addr 96) 4) s198 = s202 from by
      rw [loadStep _ _ _ _ p198.frame.live, viewWord ha p198.frame ptr198 96 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 96) 4) s198 = [⟨false,addr (a.view+96),8⟩] from by
      rw [viewRead,ptr198,← show addr (a.view+96) = addr a.view + addr 96 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s206 := next (put s202 .rcx (addr (u64At m (a.view+32)))) 4
  have p206 : At e s206 206 := (p202.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr202 : get s202 .rdi = addr a.view :=
    (p202.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w202 := single (i := load .rcx (addr 32) 4) ha p202 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s202 = s206 from by
      rw [loadStep _ _ _ _ p202.frame.live, viewWord ha p202.frame ptr202 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s202 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr202,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s209 := flipResult s206
  have p209 : At e s209 209 := p206.flip
  have w206 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p206 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s206 = s209 from flipStep _ p206.frame.live) rfl ⟨rfl,rfl⟩
  let s213 := next (put s209 .rcx (addr (u64At m (a.view+88)))) 4
  have p213 : At e s213 213 := (p209.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr209 : get s209 .rdi = addr a.view :=
    (p209.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w209 := single (i := load .rcx (addr 88) 4) ha p209 rfl (by decide)
    (show step (load .rcx (addr 88) 4) s209 = s213 from by
      rw [loadStep _ _ _ _ p209.frame.live, viewWord ha p209.frame ptr209 88 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 88) 4) s209 = [⟨false,addr (a.view+88),8⟩] from by
      rw [viewRead,ptr209,← show addr (a.view+88) = addr a.view + addr 88 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s216 := meetResult s213
  have p216 : At e s216 216 := p213.meet
  have w213 := single (acs := []) (i := binReg .and .rdx .rcx) ha p213 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s213 = s216 from meetStep _ p213.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w198.append w202).append w206).append w209).append w213)
  refine ⟨s216,p216,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s202,s206,s209,s213,s216,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s202,s206,s209,s213,s216,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
