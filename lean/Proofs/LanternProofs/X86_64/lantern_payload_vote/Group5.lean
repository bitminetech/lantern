import LanternProofs.X86_64.lantern_payload_vote.Read5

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

def group5Trace : List Nat := [522, 525, 528, 531, 534, 537, 540, 543, 547, 551, 554, 557]

def group5Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup5 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s522 : Cpu}
    (p522 : At e s522 522)
    (hb : get s522 .rdx = matching m a 5)
    (hi : get s522 .rax = accumulate m a 5) :
    ∃ t, At e t 560 ∧
      get t .rdx = nibbles (matching m a 5) ∧
      get t .rax = accumulate m a 5 ∧
      Fragment a.preset e s522 t group5Trace (group5Access a) := by
  let s525 := next (put s522 .rcx (get s522 .rdx)) 3
  have p525 : At e s525 525 := (p522.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w522 := single (acs := []) (i := copyReg .rcx .rdx) ha p522 rfl (by decide)
    (show step (copyReg .rcx .rdx) s522 = s525 from movStep _ _ _ p522.frame.live) rfl ⟨rfl,rfl⟩
  let s528 := shifted s525 .shr .rcx 1 (get s525 .rcx >>> 1) 3
  have p528 : At e s528 528 := p525.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w525 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p525 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s525 = s528 from shrStep _ .rcx 1 1 3 p525.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s531 := next (put s528 .r10 (addr (u64At m (a.view+0)))) 3
  have p531 : At e s531 531 := (p528.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr528 : get s528 .rdi = addr a.view :=
    (p528.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w528 := single (i := load .r10 (addr 0) 3) ha p528 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s528 = s531 from by
      rw [loadStep _ _ _ _ p528.frame.live, viewWord ha p528.frame ptr528 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s528 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr528,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s534 := maskResult s531
  have p534 : At e s534 534 := p531.mask
  have w531 := single (acs := []) (i := binReg .and .rcx .r10) ha p531 rfl (by decide)
    (show step (binReg .and .rcx .r10) s531 = s534 from maskStep _ p531.frame.live) rfl ⟨rfl,rfl⟩
  let s537 := retainResult s534
  have p537 : At e s537 537 := p534.retain
  have w534 := single (acs := []) (i := binReg .and .rdx .r10) ha p534 rfl (by decide)
    (show step (binReg .and .rdx .r10) s534 = s537 from retainStep _ p534.frame.live) rfl ⟨rfl,rfl⟩
  let s540 := addResult s537 .rdx (get s537 .rcx) 3
  have p540 : At e s540 540 := p537.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w537 := single (acs := []) (i := binReg .add .rdx .rcx) ha p537 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s537 = s540 from addStep _ _ _ p537.frame.live) rfl ⟨rfl,rfl⟩
  let s543 := next (put s540 .rcx (get s540 .rdx)) 3
  have p543 : At e s543 543 := (p540.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w540 := single (acs := []) (i := copyReg .rcx .rdx) ha p540 rfl (by decide)
    (show step (copyReg .rcx .rdx) s540 = s543 from movStep _ _ _ p540.frame.live) rfl ⟨rfl,rfl⟩
  let s547 := shifted s543 .shr .rcx 2 (get s543 .rcx >>> 2) 4
  have p547 : At e s547 547 := p543.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w543 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p543 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s543 = s547 from shrStep _ .rcx 2 2 4 p543.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s551 := next (put s547 .r10 (addr (u64At m (a.view+8)))) 4
  have p551 : At e s551 551 := (p547.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr547 : get s547 .rdi = addr a.view :=
    (p547.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w547 := single (i := load .r10 (addr 8) 4) ha p547 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s547 = s551 from by
      rw [loadStep _ _ _ _ p547.frame.live, viewWord ha p547.frame ptr547 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s547 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr547,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s554 := maskResult s551
  have p554 : At e s554 554 := p551.mask
  have w551 := single (acs := []) (i := binReg .and .rcx .r10) ha p551 rfl (by decide)
    (show step (binReg .and .rcx .r10) s551 = s554 from maskStep _ p551.frame.live) rfl ⟨rfl,rfl⟩
  let s557 := retainResult s554
  have p557 : At e s557 557 := p554.retain
  have w554 := single (acs := []) (i := binReg .and .rdx .r10) ha p554 rfl (by decide)
    (show step (binReg .and .rdx .r10) s554 = s557 from retainStep _ p554.frame.live) rfl ⟨rfl,rfl⟩
  let s560 := addResult s557 .rdx (get s557 .rcx) 3
  have p560 : At e s560 560 := p557.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w557 := single (acs := []) (i := binReg .add .rdx .rcx) ha p557 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s557 = s560 from addStep _ _ _ p557.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w522.append w525).append w528).append w531).append w534).append w537).append w540).append w543).append w547).append w551).append w554).append w557)
  refine ⟨s560,p560,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s525,s528,s531,s534,s537,s540,s543,s547,s551,s554,s557,s560,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s525,s528,s531,s534,s537,s540,s543,s547,s551,s554,s557,s560,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
