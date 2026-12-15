import LanternProofs.X86_64.lantern_payload_vote.Read3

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

def group3Trace : List Nat := [315, 318, 321, 324, 327, 330, 333, 336, 340, 344, 347, 350]

def group3Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup3 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s315 : Cpu}
    (p315 : At e s315 315)
    (hb : get s315 .rdx = matching m a 3)
    (hi : get s315 .rax = accumulate m a 3) :
    ∃ t, At e t 353 ∧
      get t .rdx = nibbles (matching m a 3) ∧
      get t .rax = accumulate m a 3 ∧
      Fragment a.preset e s315 t group3Trace (group3Access a) := by
  let s318 := next (put s315 .rcx (get s315 .rdx)) 3
  have p318 : At e s318 318 := (p315.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w315 := single (acs := []) (i := copyReg .rcx .rdx) ha p315 rfl (by decide)
    (show step (copyReg .rcx .rdx) s315 = s318 from movStep _ _ _ p315.frame.live) rfl ⟨rfl,rfl⟩
  let s321 := shifted s318 .shr .rcx 1 (get s318 .rcx >>> 1) 3
  have p321 : At e s321 321 := p318.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w318 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p318 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s318 = s321 from shrStep _ .rcx 1 1 3 p318.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s324 := next (put s321 .r10 (addr (u64At m (a.view+0)))) 3
  have p324 : At e s324 324 := (p321.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr321 : get s321 .rdi = addr a.view :=
    (p321.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w321 := single (i := load .r10 (addr 0) 3) ha p321 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s321 = s324 from by
      rw [loadStep _ _ _ _ p321.frame.live, viewWord ha p321.frame ptr321 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s321 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr321,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s327 := maskResult s324
  have p327 : At e s327 327 := p324.mask
  have w324 := single (acs := []) (i := binReg .and .rcx .r10) ha p324 rfl (by decide)
    (show step (binReg .and .rcx .r10) s324 = s327 from maskStep _ p324.frame.live) rfl ⟨rfl,rfl⟩
  let s330 := retainResult s327
  have p330 : At e s330 330 := p327.retain
  have w327 := single (acs := []) (i := binReg .and .rdx .r10) ha p327 rfl (by decide)
    (show step (binReg .and .rdx .r10) s327 = s330 from retainStep _ p327.frame.live) rfl ⟨rfl,rfl⟩
  let s333 := addResult s330 .rdx (get s330 .rcx) 3
  have p333 : At e s333 333 := p330.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w330 := single (acs := []) (i := binReg .add .rdx .rcx) ha p330 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s330 = s333 from addStep _ _ _ p330.frame.live) rfl ⟨rfl,rfl⟩
  let s336 := next (put s333 .rcx (get s333 .rdx)) 3
  have p336 : At e s336 336 := (p333.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w333 := single (acs := []) (i := copyReg .rcx .rdx) ha p333 rfl (by decide)
    (show step (copyReg .rcx .rdx) s333 = s336 from movStep _ _ _ p333.frame.live) rfl ⟨rfl,rfl⟩
  let s340 := shifted s336 .shr .rcx 2 (get s336 .rcx >>> 2) 4
  have p340 : At e s340 340 := p336.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w336 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p336 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s336 = s340 from shrStep _ .rcx 2 2 4 p336.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s344 := next (put s340 .r10 (addr (u64At m (a.view+8)))) 4
  have p344 : At e s344 344 := (p340.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr340 : get s340 .rdi = addr a.view :=
    (p340.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w340 := single (i := load .r10 (addr 8) 4) ha p340 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s340 = s344 from by
      rw [loadStep _ _ _ _ p340.frame.live, viewWord ha p340.frame ptr340 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s340 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr340,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s347 := maskResult s344
  have p347 : At e s347 347 := p344.mask
  have w344 := single (acs := []) (i := binReg .and .rcx .r10) ha p344 rfl (by decide)
    (show step (binReg .and .rcx .r10) s344 = s347 from maskStep _ p344.frame.live) rfl ⟨rfl,rfl⟩
  let s350 := retainResult s347
  have p350 : At e s350 350 := p347.retain
  have w347 := single (acs := []) (i := binReg .and .rdx .r10) ha p347 rfl (by decide)
    (show step (binReg .and .rdx .r10) s347 = s350 from retainStep _ p347.frame.live) rfl ⟨rfl,rfl⟩
  let s353 := addResult s350 .rdx (get s350 .rcx) 3
  have p353 : At e s353 353 := p350.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w350 := single (acs := []) (i := binReg .add .rdx .rcx) ha p350 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s350 = s353 from addStep _ _ _ p350.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w315.append w318).append w321).append w324).append w327).append w330).append w333).append w336).append w340).append w344).append w347).append w350)
  refine ⟨s353,p353,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s318,s321,s324,s327,s330,s333,s336,s340,s344,s347,s350,s353,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s318,s321,s324,s327,s330,s333,s336,s340,s344,s347,s350,s353,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
