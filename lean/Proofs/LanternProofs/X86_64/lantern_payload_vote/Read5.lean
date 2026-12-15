import LanternProofs.X86_64.lantern_payload_vote.Count4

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

def read5Trace : List Nat := [498, 505, 509, 512, 519]

def read5Access (a : Args) : List DataAccess := [⟨false,addr (a.view+144),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+136),8⟩]

theorem doRead5 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s498 : Cpu}
    (p498 : At e s498 498)
    (hi : get s498 .rax = accumulate m a 5) :
    ∃ t, At e t 522 ∧
      get t .rdx = matching m a 5 ∧
      get t .rax = accumulate m a 5 ∧
      Fragment a.preset e s498 t read5Trace (read5Access a) := by
  let s505 := next (put s498 .rdx (addr (u64At m (a.view+144)))) 7
  have p505 : At e s505 505 := (p498.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr498 : get s498 .rdi = addr a.view :=
    (p498.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w498 := single (i := load .rdx (addr 144) 7) ha p498 rfl (by decide)
    (show step (load .rdx (addr 144) 7) s498 = s505 from by
      rw [loadStep _ _ _ _ p498.frame.live, viewWord ha p498.frame ptr498 144 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 144) 7) s498 = [⟨false,addr (a.view+144),8⟩] from by
      rw [viewRead,ptr498,← show addr (a.view+144) = addr a.view + addr 144 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s509 := next (put s505 .rcx (addr (u64At m (a.view+32)))) 4
  have p509 : At e s509 509 := (p505.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr505 : get s505 .rdi = addr a.view :=
    (p505.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w505 := single (i := load .rcx (addr 32) 4) ha p505 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s505 = s509 from by
      rw [loadStep _ _ _ _ p505.frame.live, viewWord ha p505.frame ptr505 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s505 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr505,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s512 := flipResult s509
  have p512 : At e s512 512 := p509.flip
  have w509 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p509 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s509 = s512 from flipStep _ p509.frame.live) rfl ⟨rfl,rfl⟩
  let s519 := next (put s512 .rcx (addr (u64At m (a.view+136)))) 7
  have p519 : At e s519 519 := (p512.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 7
  have ptr512 : get s512 .rdi = addr a.view :=
    (p512.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w512 := single (i := load .rcx (addr 136) 7) ha p512 rfl (by decide)
    (show step (load .rcx (addr 136) 7) s512 = s519 from by
      rw [loadStep _ _ _ _ p512.frame.live, viewWord ha p512.frame ptr512 136 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 136) 7) s512 = [⟨false,addr (a.view+136),8⟩] from by
      rw [viewRead,ptr512,← show addr (a.view+136) = addr a.view + addr 136 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s522 := meetResult s519
  have p522 : At e s522 522 := p519.meet
  have w519 := single (acs := []) (i := binReg .and .rdx .rcx) ha p519 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s519 = s522 from meetStep _ p519.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w498.append w505).append w509).append w512).append w519)
  refine ⟨s522,p522,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s505,s509,s512,s519,s522,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s505,s509,s512,s519,s522,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
