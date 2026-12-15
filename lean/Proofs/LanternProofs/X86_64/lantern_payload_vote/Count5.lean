import LanternProofs.X86_64.lantern_payload_vote.Group5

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

def count5Trace : List Nat := [560, 563, 567, 571, 574, 577, 580, 583, 587, 591, 594, 597, 600]

def count5Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount5 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s560 : Cpu}
    (p560 : At e s560 560)
    (hb : get s560 .rdx = nibbles (matching m a 5))
    (hi : get s560 .rax = accumulate m a 5) :
    ∃ t, At e t 603 ∧
      get t .rax = accumulate m a 6 ∧
      Fragment a.preset e s560 t count5Trace (count5Access a) := by
  let s563 := next (put s560 .rcx (get s560 .rdx)) 3
  have p563 : At e s563 563 := (p560.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w560 := single (acs := []) (i := copyReg .rcx .rdx) ha p560 rfl (by decide)
    (show step (copyReg .rcx .rdx) s560 = s563 from movStep _ _ _ p560.frame.live) rfl ⟨rfl,rfl⟩
  let s567 := shifted s563 .shr .rcx 4 (get s563 .rcx >>> 4) 4
  have p567 : At e s567 567 := p563.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w563 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p563 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s563 = s567 from shrStep _ .rcx 4 4 4 p563.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s571 := next (put s567 .r10 (addr (u64At m (a.view+16)))) 4
  have p571 : At e s571 571 := (p567.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr567 : get s567 .rdi = addr a.view :=
    (p567.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w567 := single (i := load .r10 (addr 16) 4) ha p567 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s567 = s571 from by
      rw [loadStep _ _ _ _ p567.frame.live, viewWord ha p567.frame ptr567 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s567 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr567,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s574 := maskResult s571
  have p574 : At e s574 574 := p571.mask
  have w571 := single (acs := []) (i := binReg .and .rcx .r10) ha p571 rfl (by decide)
    (show step (binReg .and .rcx .r10) s571 = s574 from maskStep _ p571.frame.live) rfl ⟨rfl,rfl⟩
  let s577 := retainResult s574
  have p577 : At e s577 577 := p574.retain
  have w574 := single (acs := []) (i := binReg .and .rdx .r10) ha p574 rfl (by decide)
    (show step (binReg .and .rdx .r10) s574 = s577 from retainStep _ p574.frame.live) rfl ⟨rfl,rfl⟩
  let s580 := addResult s577 .rdx (get s577 .rcx) 3
  have p580 : At e s580 580 := p577.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w577 := single (acs := []) (i := binReg .add .rdx .rcx) ha p577 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s577 = s580 from addStep _ _ _ p577.frame.live) rfl ⟨rfl,rfl⟩
  let s583 := next (put s580 .rcx (get s580 .rdx)) 3
  have p583 : At e s583 583 := (p580.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w580 := single (acs := []) (i := copyReg .rcx .rdx) ha p580 rfl (by decide)
    (show step (copyReg .rcx .rdx) s580 = s583 from movStep _ _ _ p580.frame.live) rfl ⟨rfl,rfl⟩
  let s587 := shifted s583 .shr .rcx 8 (get s583 .rcx >>> 8) 4
  have p587 : At e s587 587 := p583.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w583 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p583 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s583 = s587 from shrStep _ .rcx 8 8 4 p583.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s591 := next (put s587 .r10 (addr (u64At m (a.view+24)))) 4
  have p591 : At e s591 591 := (p587.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr587 : get s587 .rdi = addr a.view :=
    (p587.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w587 := single (i := load .r10 (addr 24) 4) ha p587 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s587 = s591 from by
      rw [loadStep _ _ _ _ p587.frame.live, viewWord ha p587.frame ptr587 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s587 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr587,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s594 := maskResult s591
  have p594 : At e s594 594 := p591.mask
  have w591 := single (acs := []) (i := binReg .and .rcx .r10) ha p591 rfl (by decide)
    (show step (binReg .and .rcx .r10) s591 = s594 from maskStep _ p591.frame.live) rfl ⟨rfl,rfl⟩
  let s597 := retainResult s594
  have p597 : At e s597 597 := p594.retain
  have w594 := single (acs := []) (i := binReg .and .rdx .r10) ha p594 rfl (by decide)
    (show step (binReg .and .rdx .r10) s594 = s597 from retainStep _ p594.frame.live) rfl ⟨rfl,rfl⟩
  let s600 := addResult s597 .rdx (get s597 .rcx) 3
  have p600 : At e s600 600 := p597.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w597 := single (acs := []) (i := binReg .add .rdx .rcx) ha p597 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s597 = s600 from addStep _ _ _ p597.frame.live) rfl ⟨rfl,rfl⟩
  let s603 := addResult s600 .rax (get s600 .rdx) 3
  have p603 : At e s603 603 := p600.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w600 := single (acs := []) (i := binReg .add .rax .rdx) ha p600 rfl (by decide)
    (show step (binReg .add .rax .rdx) s600 = s603 from addStep _ _ _ p600.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w560.append w563).append w567).append w571).append w574).append w577).append w580).append w583).append w587).append w591).append w594).append w597).append w600)
  refine ⟨s603,p603,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s563,s567,s571,s574,s577,s580,s583,s587,s591,s594,s597,s600,s603,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
