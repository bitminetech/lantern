import LanternProofs.X86_64.lantern_payload_vote.Group0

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

def count0Trace : List Nat := [56, 59, 63, 67, 70, 73, 76, 79, 83, 87, 90, 93, 96]

def count0Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount0 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s56 : Cpu}
    (p56 : At e s56 56)
    (hb : get s56 .rdx = nibbles (matching m a 0)) :
    ∃ t, At e t 99 ∧
      get t .rax = accumulate m a 1 ∧
      Fragment a.preset e s56 t count0Trace (count0Access a) := by
  let s59 := next (put s56 .rcx (get s56 .rdx)) 3
  have p59 : At e s59 59 := (p56.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w56 := single (acs := []) (i := copyReg .rcx .rdx) ha p56 rfl (by decide)
    (show step (copyReg .rcx .rdx) s56 = s59 from movStep _ _ _ p56.frame.live) rfl ⟨rfl,rfl⟩
  let s63 := shifted s59 .shr .rcx 4 (get s59 .rcx >>> 4) 4
  have p63 : At e s63 63 := p59.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w59 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p59 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s59 = s63 from shrStep _ .rcx 4 4 4 p59.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s67 := next (put s63 .r10 (addr (u64At m (a.view+16)))) 4
  have p67 : At e s67 67 := (p63.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr63 : get s63 .rdi = addr a.view :=
    (p63.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w63 := single (i := load .r10 (addr 16) 4) ha p63 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s63 = s67 from by
      rw [loadStep _ _ _ _ p63.frame.live, viewWord ha p63.frame ptr63 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s63 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr63,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s70 := maskResult s67
  have p70 : At e s70 70 := p67.mask
  have w67 := single (acs := []) (i := binReg .and .rcx .r10) ha p67 rfl (by decide)
    (show step (binReg .and .rcx .r10) s67 = s70 from maskStep _ p67.frame.live) rfl ⟨rfl,rfl⟩
  let s73 := retainResult s70
  have p73 : At e s73 73 := p70.retain
  have w70 := single (acs := []) (i := binReg .and .rdx .r10) ha p70 rfl (by decide)
    (show step (binReg .and .rdx .r10) s70 = s73 from retainStep _ p70.frame.live) rfl ⟨rfl,rfl⟩
  let s76 := addResult s73 .rdx (get s73 .rcx) 3
  have p76 : At e s76 76 := p73.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w73 := single (acs := []) (i := binReg .add .rdx .rcx) ha p73 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s73 = s76 from addStep _ _ _ p73.frame.live) rfl ⟨rfl,rfl⟩
  let s79 := next (put s76 .rcx (get s76 .rdx)) 3
  have p79 : At e s79 79 := (p76.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w76 := single (acs := []) (i := copyReg .rcx .rdx) ha p76 rfl (by decide)
    (show step (copyReg .rcx .rdx) s76 = s79 from movStep _ _ _ p76.frame.live) rfl ⟨rfl,rfl⟩
  let s83 := shifted s79 .shr .rcx 8 (get s79 .rcx >>> 8) 4
  have p83 : At e s83 83 := p79.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w79 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p79 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s79 = s83 from shrStep _ .rcx 8 8 4 p79.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s87 := next (put s83 .r10 (addr (u64At m (a.view+24)))) 4
  have p87 : At e s87 87 := (p83.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr83 : get s83 .rdi = addr a.view :=
    (p83.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w83 := single (i := load .r10 (addr 24) 4) ha p83 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s83 = s87 from by
      rw [loadStep _ _ _ _ p83.frame.live, viewWord ha p83.frame ptr83 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s83 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr83,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s90 := maskResult s87
  have p90 : At e s90 90 := p87.mask
  have w87 := single (acs := []) (i := binReg .and .rcx .r10) ha p87 rfl (by decide)
    (show step (binReg .and .rcx .r10) s87 = s90 from maskStep _ p87.frame.live) rfl ⟨rfl,rfl⟩
  let s93 := retainResult s90
  have p93 : At e s93 93 := p90.retain
  have w90 := single (acs := []) (i := binReg .and .rdx .r10) ha p90 rfl (by decide)
    (show step (binReg .and .rdx .r10) s90 = s93 from retainStep _ p90.frame.live) rfl ⟨rfl,rfl⟩
  let s96 := addResult s93 .rdx (get s93 .rcx) 3
  have p96 : At e s96 96 := p93.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w93 := single (acs := []) (i := binReg .add .rdx .rcx) ha p93 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s93 = s96 from addStep _ _ _ p93.frame.live) rfl ⟨rfl,rfl⟩
  let s99 := next (put s96 .rax (get s96 .rdx)) 3
  have p99 : At e s99 99 := (p96.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w96 := single (acs := []) (i := copyReg .rax .rdx) ha p96 rfl (by decide)
    (show step (copyReg .rax .rdx) s96 = s99 from movStep _ _ _ p96.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w56.append w59).append w63).append w67).append w70).append w73).append w76).append w79).append w83).append w87).append w90).append w93).append w96)
  refine ⟨s99,p99,?_,all⟩
  · skip
    rw [accumulate,accumulate,show (0 : Lantern.Reference.Address) = 0#64 from rfl,BitVec.zero_add]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s59,s63,s67,s70,s73,s76,s79,s83,s87,s90,s93,s96,s99,hb,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
