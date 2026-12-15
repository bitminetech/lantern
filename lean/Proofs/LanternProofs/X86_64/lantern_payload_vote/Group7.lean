import LanternProofs.X86_64.lantern_payload_vote.Read7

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

def group7Trace : List Nat := [732, 735, 738, 741, 744, 747, 750, 753, 757, 761, 764, 767]

def group7Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup7 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s732 : Cpu}
    (p732 : At e s732 732)
    (hb : get s732 .rdx = matching m a 7)
    (hi : get s732 .rax = accumulate m a 7) :
    ∃ t, At e t 770 ∧
      get t .rdx = nibbles (matching m a 7) ∧
      get t .rax = accumulate m a 7 ∧
      Fragment a.preset e s732 t group7Trace (group7Access a) := by
  let s735 := next (put s732 .rcx (get s732 .rdx)) 3
  have p735 : At e s735 735 := (p732.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w732 := single (acs := []) (i := copyReg .rcx .rdx) ha p732 rfl (by decide)
    (show step (copyReg .rcx .rdx) s732 = s735 from movStep _ _ _ p732.frame.live) rfl ⟨rfl,rfl⟩
  let s738 := shifted s735 .shr .rcx 1 (get s735 .rcx >>> 1) 3
  have p738 : At e s738 738 := p735.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w735 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p735 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s735 = s738 from shrStep _ .rcx 1 1 3 p735.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s741 := next (put s738 .r10 (addr (u64At m (a.view+0)))) 3
  have p741 : At e s741 741 := (p738.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr738 : get s738 .rdi = addr a.view :=
    (p738.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w738 := single (i := load .r10 (addr 0) 3) ha p738 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s738 = s741 from by
      rw [loadStep _ _ _ _ p738.frame.live, viewWord ha p738.frame ptr738 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s738 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr738,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s744 := maskResult s741
  have p744 : At e s744 744 := p741.mask
  have w741 := single (acs := []) (i := binReg .and .rcx .r10) ha p741 rfl (by decide)
    (show step (binReg .and .rcx .r10) s741 = s744 from maskStep _ p741.frame.live) rfl ⟨rfl,rfl⟩
  let s747 := retainResult s744
  have p747 : At e s747 747 := p744.retain
  have w744 := single (acs := []) (i := binReg .and .rdx .r10) ha p744 rfl (by decide)
    (show step (binReg .and .rdx .r10) s744 = s747 from retainStep _ p744.frame.live) rfl ⟨rfl,rfl⟩
  let s750 := addResult s747 .rdx (get s747 .rcx) 3
  have p750 : At e s750 750 := p747.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w747 := single (acs := []) (i := binReg .add .rdx .rcx) ha p747 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s747 = s750 from addStep _ _ _ p747.frame.live) rfl ⟨rfl,rfl⟩
  let s753 := next (put s750 .rcx (get s750 .rdx)) 3
  have p753 : At e s753 753 := (p750.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w750 := single (acs := []) (i := copyReg .rcx .rdx) ha p750 rfl (by decide)
    (show step (copyReg .rcx .rdx) s750 = s753 from movStep _ _ _ p750.frame.live) rfl ⟨rfl,rfl⟩
  let s757 := shifted s753 .shr .rcx 2 (get s753 .rcx >>> 2) 4
  have p757 : At e s757 757 := p753.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w753 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p753 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s753 = s757 from shrStep _ .rcx 2 2 4 p753.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s761 := next (put s757 .r10 (addr (u64At m (a.view+8)))) 4
  have p761 : At e s761 761 := (p757.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr757 : get s757 .rdi = addr a.view :=
    (p757.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w757 := single (i := load .r10 (addr 8) 4) ha p757 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s757 = s761 from by
      rw [loadStep _ _ _ _ p757.frame.live, viewWord ha p757.frame ptr757 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s757 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr757,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s764 := maskResult s761
  have p764 : At e s764 764 := p761.mask
  have w761 := single (acs := []) (i := binReg .and .rcx .r10) ha p761 rfl (by decide)
    (show step (binReg .and .rcx .r10) s761 = s764 from maskStep _ p761.frame.live) rfl ⟨rfl,rfl⟩
  let s767 := retainResult s764
  have p767 : At e s767 767 := p764.retain
  have w764 := single (acs := []) (i := binReg .and .rdx .r10) ha p764 rfl (by decide)
    (show step (binReg .and .rdx .r10) s764 = s767 from retainStep _ p764.frame.live) rfl ⟨rfl,rfl⟩
  let s770 := addResult s767 .rdx (get s767 .rcx) 3
  have p770 : At e s770 770 := p767.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w767 := single (acs := []) (i := binReg .add .rdx .rcx) ha p767 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s767 = s770 from addStep _ _ _ p767.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w732.append w735).append w738).append w741).append w744).append w747).append w750).append w753).append w757).append w761).append w764).append w767)
  refine ⟨s770,p770,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s735,s738,s741,s744,s747,s750,s753,s757,s761,s764,s767,s770,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s735,s738,s741,s744,s747,s750,s753,s757,s761,s764,s767,s770,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
