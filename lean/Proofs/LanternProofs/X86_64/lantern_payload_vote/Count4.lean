import LanternProofs.X86_64.lantern_payload_vote.Group4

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

def count4Trace : List Nat := [455, 458, 462, 466, 469, 472, 475, 478, 482, 486, 489, 492, 495]

def count4Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount4 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s455 : Cpu}
    (p455 : At e s455 455)
    (hb : get s455 .rdx = nibbles (matching m a 4))
    (hi : get s455 .rax = accumulate m a 4) :
    ∃ t, At e t 498 ∧
      get t .rax = accumulate m a 5 ∧
      Fragment a.preset e s455 t count4Trace (count4Access a) := by
  let s458 := next (put s455 .rcx (get s455 .rdx)) 3
  have p458 : At e s458 458 := (p455.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w455 := single (acs := []) (i := copyReg .rcx .rdx) ha p455 rfl (by decide)
    (show step (copyReg .rcx .rdx) s455 = s458 from movStep _ _ _ p455.frame.live) rfl ⟨rfl,rfl⟩
  let s462 := shifted s458 .shr .rcx 4 (get s458 .rcx >>> 4) 4
  have p462 : At e s462 462 := p458.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w458 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p458 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s458 = s462 from shrStep _ .rcx 4 4 4 p458.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s466 := next (put s462 .r10 (addr (u64At m (a.view+16)))) 4
  have p466 : At e s466 466 := (p462.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr462 : get s462 .rdi = addr a.view :=
    (p462.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w462 := single (i := load .r10 (addr 16) 4) ha p462 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s462 = s466 from by
      rw [loadStep _ _ _ _ p462.frame.live, viewWord ha p462.frame ptr462 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s462 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr462,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s469 := maskResult s466
  have p469 : At e s469 469 := p466.mask
  have w466 := single (acs := []) (i := binReg .and .rcx .r10) ha p466 rfl (by decide)
    (show step (binReg .and .rcx .r10) s466 = s469 from maskStep _ p466.frame.live) rfl ⟨rfl,rfl⟩
  let s472 := retainResult s469
  have p472 : At e s472 472 := p469.retain
  have w469 := single (acs := []) (i := binReg .and .rdx .r10) ha p469 rfl (by decide)
    (show step (binReg .and .rdx .r10) s469 = s472 from retainStep _ p469.frame.live) rfl ⟨rfl,rfl⟩
  let s475 := addResult s472 .rdx (get s472 .rcx) 3
  have p475 : At e s475 475 := p472.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w472 := single (acs := []) (i := binReg .add .rdx .rcx) ha p472 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s472 = s475 from addStep _ _ _ p472.frame.live) rfl ⟨rfl,rfl⟩
  let s478 := next (put s475 .rcx (get s475 .rdx)) 3
  have p478 : At e s478 478 := (p475.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w475 := single (acs := []) (i := copyReg .rcx .rdx) ha p475 rfl (by decide)
    (show step (copyReg .rcx .rdx) s475 = s478 from movStep _ _ _ p475.frame.live) rfl ⟨rfl,rfl⟩
  let s482 := shifted s478 .shr .rcx 8 (get s478 .rcx >>> 8) 4
  have p482 : At e s482 482 := p478.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w478 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p478 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s478 = s482 from shrStep _ .rcx 8 8 4 p478.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s486 := next (put s482 .r10 (addr (u64At m (a.view+24)))) 4
  have p486 : At e s486 486 := (p482.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr482 : get s482 .rdi = addr a.view :=
    (p482.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w482 := single (i := load .r10 (addr 24) 4) ha p482 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s482 = s486 from by
      rw [loadStep _ _ _ _ p482.frame.live, viewWord ha p482.frame ptr482 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s482 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr482,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s489 := maskResult s486
  have p489 : At e s489 489 := p486.mask
  have w486 := single (acs := []) (i := binReg .and .rcx .r10) ha p486 rfl (by decide)
    (show step (binReg .and .rcx .r10) s486 = s489 from maskStep _ p486.frame.live) rfl ⟨rfl,rfl⟩
  let s492 := retainResult s489
  have p492 : At e s492 492 := p489.retain
  have w489 := single (acs := []) (i := binReg .and .rdx .r10) ha p489 rfl (by decide)
    (show step (binReg .and .rdx .r10) s489 = s492 from retainStep _ p489.frame.live) rfl ⟨rfl,rfl⟩
  let s495 := addResult s492 .rdx (get s492 .rcx) 3
  have p495 : At e s495 495 := p492.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w492 := single (acs := []) (i := binReg .add .rdx .rcx) ha p492 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s492 = s495 from addStep _ _ _ p492.frame.live) rfl ⟨rfl,rfl⟩
  let s498 := addResult s495 .rax (get s495 .rdx) 3
  have p498 : At e s498 498 := p495.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w495 := single (acs := []) (i := binReg .add .rax .rdx) ha p495 rfl (by decide)
    (show step (binReg .add .rax .rdx) s495 = s498 from addStep _ _ _ p495.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w455.append w458).append w462).append w466).append w469).append w472).append w475).append w478).append w482).append w486).append w489).append w492).append w495)
  refine ⟨s498,p498,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s458,s462,s466,s469,s472,s475,s478,s482,s486,s489,s492,s495,s498,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
