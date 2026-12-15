import LanternProofs.X86_64.lantern_payload_vote.Group6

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

def count6Trace : List Nat := [665, 668, 672, 676, 679, 682, 685, 688, 692, 696, 699, 702, 705]

def count6Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount6 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s665 : Cpu}
    (p665 : At e s665 665)
    (hb : get s665 .rdx = nibbles (matching m a 6))
    (hi : get s665 .rax = accumulate m a 6) :
    ∃ t, At e t 708 ∧
      get t .rax = accumulate m a 7 ∧
      Fragment a.preset e s665 t count6Trace (count6Access a) := by
  let s668 := next (put s665 .rcx (get s665 .rdx)) 3
  have p668 : At e s668 668 := (p665.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w665 := single (acs := []) (i := copyReg .rcx .rdx) ha p665 rfl (by decide)
    (show step (copyReg .rcx .rdx) s665 = s668 from movStep _ _ _ p665.frame.live) rfl ⟨rfl,rfl⟩
  let s672 := shifted s668 .shr .rcx 4 (get s668 .rcx >>> 4) 4
  have p672 : At e s672 672 := p668.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w668 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p668 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s668 = s672 from shrStep _ .rcx 4 4 4 p668.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s676 := next (put s672 .r10 (addr (u64At m (a.view+16)))) 4
  have p676 : At e s676 676 := (p672.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr672 : get s672 .rdi = addr a.view :=
    (p672.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w672 := single (i := load .r10 (addr 16) 4) ha p672 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s672 = s676 from by
      rw [loadStep _ _ _ _ p672.frame.live, viewWord ha p672.frame ptr672 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s672 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr672,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s679 := maskResult s676
  have p679 : At e s679 679 := p676.mask
  have w676 := single (acs := []) (i := binReg .and .rcx .r10) ha p676 rfl (by decide)
    (show step (binReg .and .rcx .r10) s676 = s679 from maskStep _ p676.frame.live) rfl ⟨rfl,rfl⟩
  let s682 := retainResult s679
  have p682 : At e s682 682 := p679.retain
  have w679 := single (acs := []) (i := binReg .and .rdx .r10) ha p679 rfl (by decide)
    (show step (binReg .and .rdx .r10) s679 = s682 from retainStep _ p679.frame.live) rfl ⟨rfl,rfl⟩
  let s685 := addResult s682 .rdx (get s682 .rcx) 3
  have p685 : At e s685 685 := p682.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w682 := single (acs := []) (i := binReg .add .rdx .rcx) ha p682 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s682 = s685 from addStep _ _ _ p682.frame.live) rfl ⟨rfl,rfl⟩
  let s688 := next (put s685 .rcx (get s685 .rdx)) 3
  have p688 : At e s688 688 := (p685.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w685 := single (acs := []) (i := copyReg .rcx .rdx) ha p685 rfl (by decide)
    (show step (copyReg .rcx .rdx) s685 = s688 from movStep _ _ _ p685.frame.live) rfl ⟨rfl,rfl⟩
  let s692 := shifted s688 .shr .rcx 8 (get s688 .rcx >>> 8) 4
  have p692 : At e s692 692 := p688.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w688 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p688 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s688 = s692 from shrStep _ .rcx 8 8 4 p688.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s696 := next (put s692 .r10 (addr (u64At m (a.view+24)))) 4
  have p696 : At e s696 696 := (p692.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr692 : get s692 .rdi = addr a.view :=
    (p692.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w692 := single (i := load .r10 (addr 24) 4) ha p692 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s692 = s696 from by
      rw [loadStep _ _ _ _ p692.frame.live, viewWord ha p692.frame ptr692 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s692 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr692,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s699 := maskResult s696
  have p699 : At e s699 699 := p696.mask
  have w696 := single (acs := []) (i := binReg .and .rcx .r10) ha p696 rfl (by decide)
    (show step (binReg .and .rcx .r10) s696 = s699 from maskStep _ p696.frame.live) rfl ⟨rfl,rfl⟩
  let s702 := retainResult s699
  have p702 : At e s702 702 := p699.retain
  have w699 := single (acs := []) (i := binReg .and .rdx .r10) ha p699 rfl (by decide)
    (show step (binReg .and .rdx .r10) s699 = s702 from retainStep _ p699.frame.live) rfl ⟨rfl,rfl⟩
  let s705 := addResult s702 .rdx (get s702 .rcx) 3
  have p705 : At e s705 705 := p702.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w702 := single (acs := []) (i := binReg .add .rdx .rcx) ha p702 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s702 = s705 from addStep _ _ _ p702.frame.live) rfl ⟨rfl,rfl⟩
  let s708 := addResult s705 .rax (get s705 .rdx) 3
  have p708 : At e s708 708 := p705.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w705 := single (acs := []) (i := binReg .add .rax .rdx) ha p705 rfl (by decide)
    (show step (binReg .add .rax .rdx) s705 = s708 from addStep _ _ _ p705.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w665.append w668).append w672).append w676).append w679).append w682).append w685).append w688).append w692).append w696).append w699).append w702).append w705)
  refine ⟨s708,p708,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s668,s672,s676,s679,s682,s685,s688,s692,s696,s699,s702,s705,s708,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
