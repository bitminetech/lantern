import LanternProofs.X86_64.lantern_payload_vote.Read4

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

def group4Trace : List Nat := [417, 420, 423, 426, 429, 432, 435, 438, 442, 446, 449, 452]

def group4Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup4 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s417 : Cpu}
    (p417 : At e s417 417)
    (hb : get s417 .rdx = matching m a 4)
    (hi : get s417 .rax = accumulate m a 4) :
    ∃ t, At e t 455 ∧
      get t .rdx = nibbles (matching m a 4) ∧
      get t .rax = accumulate m a 4 ∧
      Fragment a.preset e s417 t group4Trace (group4Access a) := by
  let s420 := next (put s417 .rcx (get s417 .rdx)) 3
  have p420 : At e s420 420 := (p417.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w417 := single (acs := []) (i := copyReg .rcx .rdx) ha p417 rfl (by decide)
    (show step (copyReg .rcx .rdx) s417 = s420 from movStep _ _ _ p417.frame.live) rfl ⟨rfl,rfl⟩
  let s423 := shifted s420 .shr .rcx 1 (get s420 .rcx >>> 1) 3
  have p423 : At e s423 423 := p420.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w420 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p420 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s420 = s423 from shrStep _ .rcx 1 1 3 p420.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s426 := next (put s423 .r10 (addr (u64At m (a.view+0)))) 3
  have p426 : At e s426 426 := (p423.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr423 : get s423 .rdi = addr a.view :=
    (p423.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w423 := single (i := load .r10 (addr 0) 3) ha p423 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s423 = s426 from by
      rw [loadStep _ _ _ _ p423.frame.live, viewWord ha p423.frame ptr423 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s423 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr423,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s429 := maskResult s426
  have p429 : At e s429 429 := p426.mask
  have w426 := single (acs := []) (i := binReg .and .rcx .r10) ha p426 rfl (by decide)
    (show step (binReg .and .rcx .r10) s426 = s429 from maskStep _ p426.frame.live) rfl ⟨rfl,rfl⟩
  let s432 := retainResult s429
  have p432 : At e s432 432 := p429.retain
  have w429 := single (acs := []) (i := binReg .and .rdx .r10) ha p429 rfl (by decide)
    (show step (binReg .and .rdx .r10) s429 = s432 from retainStep _ p429.frame.live) rfl ⟨rfl,rfl⟩
  let s435 := addResult s432 .rdx (get s432 .rcx) 3
  have p435 : At e s435 435 := p432.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w432 := single (acs := []) (i := binReg .add .rdx .rcx) ha p432 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s432 = s435 from addStep _ _ _ p432.frame.live) rfl ⟨rfl,rfl⟩
  let s438 := next (put s435 .rcx (get s435 .rdx)) 3
  have p438 : At e s438 438 := (p435.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w435 := single (acs := []) (i := copyReg .rcx .rdx) ha p435 rfl (by decide)
    (show step (copyReg .rcx .rdx) s435 = s438 from movStep _ _ _ p435.frame.live) rfl ⟨rfl,rfl⟩
  let s442 := shifted s438 .shr .rcx 2 (get s438 .rcx >>> 2) 4
  have p442 : At e s442 442 := p438.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w438 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p438 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s438 = s442 from shrStep _ .rcx 2 2 4 p438.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s446 := next (put s442 .r10 (addr (u64At m (a.view+8)))) 4
  have p446 : At e s446 446 := (p442.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr442 : get s442 .rdi = addr a.view :=
    (p442.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w442 := single (i := load .r10 (addr 8) 4) ha p442 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s442 = s446 from by
      rw [loadStep _ _ _ _ p442.frame.live, viewWord ha p442.frame ptr442 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s442 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr442,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s449 := maskResult s446
  have p449 : At e s449 449 := p446.mask
  have w446 := single (acs := []) (i := binReg .and .rcx .r10) ha p446 rfl (by decide)
    (show step (binReg .and .rcx .r10) s446 = s449 from maskStep _ p446.frame.live) rfl ⟨rfl,rfl⟩
  let s452 := retainResult s449
  have p452 : At e s452 452 := p449.retain
  have w449 := single (acs := []) (i := binReg .and .rdx .r10) ha p449 rfl (by decide)
    (show step (binReg .and .rdx .r10) s449 = s452 from retainStep _ p449.frame.live) rfl ⟨rfl,rfl⟩
  let s455 := addResult s452 .rdx (get s452 .rcx) 3
  have p455 : At e s455 455 := p452.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w452 := single (acs := []) (i := binReg .add .rdx .rcx) ha p452 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s452 = s455 from addStep _ _ _ p452.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w417.append w420).append w423).append w426).append w429).append w432).append w435).append w438).append w442).append w446).append w449).append w452)
  refine ⟨s455,p455,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s420,s423,s426,s429,s432,s435,s438,s442,s446,s449,s452,s455,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s420,s423,s426,s429,s432,s435,s438,s442,s446,s449,s452,s455,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
