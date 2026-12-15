import LanternProofs.X86_64.lantern_payload_vote.Read0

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

def group0Trace : List Nat := [18, 21, 24, 27, 30, 33, 36, 39, 43, 47, 50, 53]

def group0Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup0 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s18 : Cpu}
    (p18 : At e s18 18)
    (hb : get s18 .rdx = matching m a 0) :
    ∃ t, At e t 56 ∧
      get t .rdx = nibbles (matching m a 0) ∧
      Fragment a.preset e s18 t group0Trace (group0Access a) := by
  let s21 := next (put s18 .rcx (get s18 .rdx)) 3
  have p21 : At e s21 21 := (p18.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w18 := single (acs := []) (i := copyReg .rcx .rdx) ha p18 rfl (by decide)
    (show step (copyReg .rcx .rdx) s18 = s21 from movStep _ _ _ p18.frame.live) rfl ⟨rfl,rfl⟩
  let s24 := shifted s21 .shr .rcx 1 (get s21 .rcx >>> 1) 3
  have p24 : At e s24 24 := p21.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w21 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p21 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s21 = s24 from shrStep _ .rcx 1 1 3 p21.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s27 := next (put s24 .r10 (addr (u64At m (a.view+0)))) 3
  have p27 : At e s27 27 := (p24.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr24 : get s24 .rdi = addr a.view :=
    (p24.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w24 := single (i := load .r10 (addr 0) 3) ha p24 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s24 = s27 from by
      rw [loadStep _ _ _ _ p24.frame.live, viewWord ha p24.frame ptr24 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s24 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr24,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s30 := maskResult s27
  have p30 : At e s30 30 := p27.mask
  have w27 := single (acs := []) (i := binReg .and .rcx .r10) ha p27 rfl (by decide)
    (show step (binReg .and .rcx .r10) s27 = s30 from maskStep _ p27.frame.live) rfl ⟨rfl,rfl⟩
  let s33 := retainResult s30
  have p33 : At e s33 33 := p30.retain
  have w30 := single (acs := []) (i := binReg .and .rdx .r10) ha p30 rfl (by decide)
    (show step (binReg .and .rdx .r10) s30 = s33 from retainStep _ p30.frame.live) rfl ⟨rfl,rfl⟩
  let s36 := addResult s33 .rdx (get s33 .rcx) 3
  have p36 : At e s36 36 := p33.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w33 := single (acs := []) (i := binReg .add .rdx .rcx) ha p33 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s33 = s36 from addStep _ _ _ p33.frame.live) rfl ⟨rfl,rfl⟩
  let s39 := next (put s36 .rcx (get s36 .rdx)) 3
  have p39 : At e s39 39 := (p36.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w36 := single (acs := []) (i := copyReg .rcx .rdx) ha p36 rfl (by decide)
    (show step (copyReg .rcx .rdx) s36 = s39 from movStep _ _ _ p36.frame.live) rfl ⟨rfl,rfl⟩
  let s43 := shifted s39 .shr .rcx 2 (get s39 .rcx >>> 2) 4
  have p43 : At e s43 43 := p39.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w39 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p39 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s39 = s43 from shrStep _ .rcx 2 2 4 p39.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s47 := next (put s43 .r10 (addr (u64At m (a.view+8)))) 4
  have p47 : At e s47 47 := (p43.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr43 : get s43 .rdi = addr a.view :=
    (p43.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w43 := single (i := load .r10 (addr 8) 4) ha p43 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s43 = s47 from by
      rw [loadStep _ _ _ _ p43.frame.live, viewWord ha p43.frame ptr43 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s43 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr43,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s50 := maskResult s47
  have p50 : At e s50 50 := p47.mask
  have w47 := single (acs := []) (i := binReg .and .rcx .r10) ha p47 rfl (by decide)
    (show step (binReg .and .rcx .r10) s47 = s50 from maskStep _ p47.frame.live) rfl ⟨rfl,rfl⟩
  let s53 := retainResult s50
  have p53 : At e s53 53 := p50.retain
  have w50 := single (acs := []) (i := binReg .and .rdx .r10) ha p50 rfl (by decide)
    (show step (binReg .and .rdx .r10) s50 = s53 from retainStep _ p50.frame.live) rfl ⟨rfl,rfl⟩
  let s56 := addResult s53 .rdx (get s53 .rcx) 3
  have p56 : At e s56 56 := p53.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w53 := single (acs := []) (i := binReg .add .rdx .rcx) ha p53 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s53 = s56 from addStep _ _ _ p53.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w18.append w21).append w24).append w27).append w30).append w33).append w36).append w39).append w43).append w47).append w50).append w53)
  refine ⟨s56,p56,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s21,s24,s27,s30,s33,s36,s39,s43,s47,s50,s53,s56,hb,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
