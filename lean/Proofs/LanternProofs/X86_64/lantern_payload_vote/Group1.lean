import LanternProofs.X86_64.lantern_payload_vote.Read1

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

def group1Trace : List Nat := [117, 120, 123, 126, 129, 132, 135, 138, 142, 146, 149, 152]

def group1Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup1 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s117 : Cpu}
    (p117 : At e s117 117)
    (hb : get s117 .rdx = matching m a 1)
    (hi : get s117 .rax = accumulate m a 1) :
    ∃ t, At e t 155 ∧
      get t .rdx = nibbles (matching m a 1) ∧
      get t .rax = accumulate m a 1 ∧
      Fragment a.preset e s117 t group1Trace (group1Access a) := by
  let s120 := next (put s117 .rcx (get s117 .rdx)) 3
  have p120 : At e s120 120 := (p117.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w117 := single (acs := []) (i := copyReg .rcx .rdx) ha p117 rfl (by decide)
    (show step (copyReg .rcx .rdx) s117 = s120 from movStep _ _ _ p117.frame.live) rfl ⟨rfl,rfl⟩
  let s123 := shifted s120 .shr .rcx 1 (get s120 .rcx >>> 1) 3
  have p123 : At e s123 123 := p120.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w120 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p120 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s120 = s123 from shrStep _ .rcx 1 1 3 p120.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s126 := next (put s123 .r10 (addr (u64At m (a.view+0)))) 3
  have p126 : At e s126 126 := (p123.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr123 : get s123 .rdi = addr a.view :=
    (p123.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w123 := single (i := load .r10 (addr 0) 3) ha p123 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s123 = s126 from by
      rw [loadStep _ _ _ _ p123.frame.live, viewWord ha p123.frame ptr123 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s123 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr123,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s129 := maskResult s126
  have p129 : At e s129 129 := p126.mask
  have w126 := single (acs := []) (i := binReg .and .rcx .r10) ha p126 rfl (by decide)
    (show step (binReg .and .rcx .r10) s126 = s129 from maskStep _ p126.frame.live) rfl ⟨rfl,rfl⟩
  let s132 := retainResult s129
  have p132 : At e s132 132 := p129.retain
  have w129 := single (acs := []) (i := binReg .and .rdx .r10) ha p129 rfl (by decide)
    (show step (binReg .and .rdx .r10) s129 = s132 from retainStep _ p129.frame.live) rfl ⟨rfl,rfl⟩
  let s135 := addResult s132 .rdx (get s132 .rcx) 3
  have p135 : At e s135 135 := p132.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w132 := single (acs := []) (i := binReg .add .rdx .rcx) ha p132 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s132 = s135 from addStep _ _ _ p132.frame.live) rfl ⟨rfl,rfl⟩
  let s138 := next (put s135 .rcx (get s135 .rdx)) 3
  have p138 : At e s138 138 := (p135.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w135 := single (acs := []) (i := copyReg .rcx .rdx) ha p135 rfl (by decide)
    (show step (copyReg .rcx .rdx) s135 = s138 from movStep _ _ _ p135.frame.live) rfl ⟨rfl,rfl⟩
  let s142 := shifted s138 .shr .rcx 2 (get s138 .rcx >>> 2) 4
  have p142 : At e s142 142 := p138.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w138 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p138 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s138 = s142 from shrStep _ .rcx 2 2 4 p138.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s146 := next (put s142 .r10 (addr (u64At m (a.view+8)))) 4
  have p146 : At e s146 146 := (p142.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr142 : get s142 .rdi = addr a.view :=
    (p142.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w142 := single (i := load .r10 (addr 8) 4) ha p142 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s142 = s146 from by
      rw [loadStep _ _ _ _ p142.frame.live, viewWord ha p142.frame ptr142 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s142 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr142,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s149 := maskResult s146
  have p149 : At e s149 149 := p146.mask
  have w146 := single (acs := []) (i := binReg .and .rcx .r10) ha p146 rfl (by decide)
    (show step (binReg .and .rcx .r10) s146 = s149 from maskStep _ p146.frame.live) rfl ⟨rfl,rfl⟩
  let s152 := retainResult s149
  have p152 : At e s152 152 := p149.retain
  have w149 := single (acs := []) (i := binReg .and .rdx .r10) ha p149 rfl (by decide)
    (show step (binReg .and .rdx .r10) s149 = s152 from retainStep _ p149.frame.live) rfl ⟨rfl,rfl⟩
  let s155 := addResult s152 .rdx (get s152 .rcx) 3
  have p155 : At e s155 155 := p152.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w152 := single (acs := []) (i := binReg .add .rdx .rcx) ha p152 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s152 = s155 from addStep _ _ _ p152.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w117.append w120).append w123).append w126).append w129).append w132).append w135).append w138).append w142).append w146).append w149).append w152)
  refine ⟨s155,p155,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s120,s123,s126,s129,s132,s135,s138,s142,s146,s149,s152,s155,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s120,s123,s126,s129,s132,s135,s138,s142,s146,s149,s152,s155,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
