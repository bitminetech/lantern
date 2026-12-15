import LanternProofs.X86_64.lantern_payload_vote.Group3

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

def count3Trace : List Nat := [353, 356, 360, 364, 367, 370, 373, 376, 380, 384, 387, 390, 393]

def count3Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount3 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s353 : Cpu}
    (p353 : At e s353 353)
    (hb : get s353 .rdx = nibbles (matching m a 3))
    (hi : get s353 .rax = accumulate m a 3) :
    ∃ t, At e t 396 ∧
      get t .rax = accumulate m a 4 ∧
      Fragment a.preset e s353 t count3Trace (count3Access a) := by
  let s356 := next (put s353 .rcx (get s353 .rdx)) 3
  have p356 : At e s356 356 := (p353.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w353 := single (acs := []) (i := copyReg .rcx .rdx) ha p353 rfl (by decide)
    (show step (copyReg .rcx .rdx) s353 = s356 from movStep _ _ _ p353.frame.live) rfl ⟨rfl,rfl⟩
  let s360 := shifted s356 .shr .rcx 4 (get s356 .rcx >>> 4) 4
  have p360 : At e s360 360 := p356.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w356 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p356 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s356 = s360 from shrStep _ .rcx 4 4 4 p356.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s364 := next (put s360 .r10 (addr (u64At m (a.view+16)))) 4
  have p364 : At e s364 364 := (p360.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr360 : get s360 .rdi = addr a.view :=
    (p360.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w360 := single (i := load .r10 (addr 16) 4) ha p360 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s360 = s364 from by
      rw [loadStep _ _ _ _ p360.frame.live, viewWord ha p360.frame ptr360 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s360 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr360,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s367 := maskResult s364
  have p367 : At e s367 367 := p364.mask
  have w364 := single (acs := []) (i := binReg .and .rcx .r10) ha p364 rfl (by decide)
    (show step (binReg .and .rcx .r10) s364 = s367 from maskStep _ p364.frame.live) rfl ⟨rfl,rfl⟩
  let s370 := retainResult s367
  have p370 : At e s370 370 := p367.retain
  have w367 := single (acs := []) (i := binReg .and .rdx .r10) ha p367 rfl (by decide)
    (show step (binReg .and .rdx .r10) s367 = s370 from retainStep _ p367.frame.live) rfl ⟨rfl,rfl⟩
  let s373 := addResult s370 .rdx (get s370 .rcx) 3
  have p373 : At e s373 373 := p370.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w370 := single (acs := []) (i := binReg .add .rdx .rcx) ha p370 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s370 = s373 from addStep _ _ _ p370.frame.live) rfl ⟨rfl,rfl⟩
  let s376 := next (put s373 .rcx (get s373 .rdx)) 3
  have p376 : At e s376 376 := (p373.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w373 := single (acs := []) (i := copyReg .rcx .rdx) ha p373 rfl (by decide)
    (show step (copyReg .rcx .rdx) s373 = s376 from movStep _ _ _ p373.frame.live) rfl ⟨rfl,rfl⟩
  let s380 := shifted s376 .shr .rcx 8 (get s376 .rcx >>> 8) 4
  have p380 : At e s380 380 := p376.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w376 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p376 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s376 = s380 from shrStep _ .rcx 8 8 4 p376.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s384 := next (put s380 .r10 (addr (u64At m (a.view+24)))) 4
  have p384 : At e s384 384 := (p380.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr380 : get s380 .rdi = addr a.view :=
    (p380.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w380 := single (i := load .r10 (addr 24) 4) ha p380 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s380 = s384 from by
      rw [loadStep _ _ _ _ p380.frame.live, viewWord ha p380.frame ptr380 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s380 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr380,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s387 := maskResult s384
  have p387 : At e s387 387 := p384.mask
  have w384 := single (acs := []) (i := binReg .and .rcx .r10) ha p384 rfl (by decide)
    (show step (binReg .and .rcx .r10) s384 = s387 from maskStep _ p384.frame.live) rfl ⟨rfl,rfl⟩
  let s390 := retainResult s387
  have p390 : At e s390 390 := p387.retain
  have w387 := single (acs := []) (i := binReg .and .rdx .r10) ha p387 rfl (by decide)
    (show step (binReg .and .rdx .r10) s387 = s390 from retainStep _ p387.frame.live) rfl ⟨rfl,rfl⟩
  let s393 := addResult s390 .rdx (get s390 .rcx) 3
  have p393 : At e s393 393 := p390.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w390 := single (acs := []) (i := binReg .add .rdx .rcx) ha p390 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s390 = s393 from addStep _ _ _ p390.frame.live) rfl ⟨rfl,rfl⟩
  let s396 := addResult s393 .rax (get s393 .rdx) 3
  have p396 : At e s396 396 := p393.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w393 := single (acs := []) (i := binReg .add .rax .rdx) ha p393 rfl (by decide)
    (show step (binReg .add .rax .rdx) s393 = s396 from addStep _ _ _ p393.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w353.append w356).append w360).append w364).append w367).append w370).append w373).append w376).append w380).append w384).append w387).append w390).append w393)
  refine ⟨s396,p396,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s356,s360,s364,s367,s370,s373,s376,s380,s384,s387,s390,s393,s396,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
