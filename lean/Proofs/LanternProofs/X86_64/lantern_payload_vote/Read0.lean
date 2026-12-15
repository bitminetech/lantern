import LanternProofs.X86_64.lantern_payload_vote.Steps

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

def read0Trace : List Nat := [0, 4, 8, 11, 15]

def read0Access (a : Args) : List DataAccess := [⟨false,addr (a.view+64),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+56),8⟩]

theorem doRead0 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 18 ∧
      get t .rdx = matching m a 0 ∧
      Fragment a.preset e e.cpu t read0Trace (read0Access a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s4 := next (put s0 .rdx (addr (u64At m (a.view+64)))) 4
  have p4 : At e s4 4 := (p0.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr0 : get s0 .rdi = addr a.view :=
    (p0.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w0 := single (i := load .rdx (addr 64) 4) ha p0 rfl (by decide)
    (show step (load .rdx (addr 64) 4) s0 = s4 from by
      rw [loadStep _ _ _ _ p0.frame.live, viewWord ha p0.frame ptr0 64 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 64) 4) s0 = [⟨false,addr (a.view+64),8⟩] from by
      rw [viewRead,ptr0,← show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s8 := next (put s4 .rcx (addr (u64At m (a.view+32)))) 4
  have p8 : At e s8 8 := (p4.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr4 : get s4 .rdi = addr a.view :=
    (p4.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w4 := single (i := load .rcx (addr 32) 4) ha p4 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s4 = s8 from by
      rw [loadStep _ _ _ _ p4.frame.live, viewWord ha p4.frame ptr4 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s4 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr4,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s11 := flipResult s8
  have p11 : At e s11 11 := p8.flip
  have w8 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p8 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s8 = s11 from flipStep _ p8.frame.live) rfl ⟨rfl,rfl⟩
  let s15 := next (put s11 .rcx (addr (u64At m (a.view+56)))) 4
  have p15 : At e s15 15 := (p11.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr11 : get s11 .rdi = addr a.view :=
    (p11.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w11 := single (i := load .rcx (addr 56) 4) ha p11 rfl (by decide)
    (show step (load .rcx (addr 56) 4) s11 = s15 from by
      rw [loadStep _ _ _ _ p11.frame.live, viewWord ha p11.frame ptr11 56 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 56) 4) s11 = [⟨false,addr (a.view+56),8⟩] from by
      rw [viewRead,ptr11,← show addr (a.view+56) = addr a.view + addr 56 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s18 := meetResult s15
  have p18 : At e s18 18 := p15.meet
  have w15 := single (acs := []) (i := binReg .and .rdx .rcx) ha p15 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s15 = s18 from meetStep _ p15.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((w0.append w4).append w8).append w11).append w15)
  refine ⟨s18,p18,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s4,s8,s11,s15,s18,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
