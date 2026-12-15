import LanternProofs.X86_64.lantern_payload_vote.Group7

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

def count7Trace : List Nat := [770, 773, 777, 781, 784, 787, 790, 793, 797, 801, 804, 807, 810]

def count7Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount7 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s770 : Cpu}
    (p770 : At e s770 770)
    (hb : get s770 .rdx = nibbles (matching m a 7))
    (hi : get s770 .rax = accumulate m a 7) :
    ∃ t, At e t 813 ∧
      get t .rax = accumulate m a 8 ∧
      Fragment a.preset e s770 t count7Trace (count7Access a) := by
  let s773 := next (put s770 .rcx (get s770 .rdx)) 3
  have p773 : At e s773 773 := (p770.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w770 := single (acs := []) (i := copyReg .rcx .rdx) ha p770 rfl (by decide)
    (show step (copyReg .rcx .rdx) s770 = s773 from movStep _ _ _ p770.frame.live) rfl ⟨rfl,rfl⟩
  let s777 := shifted s773 .shr .rcx 4 (get s773 .rcx >>> 4) 4
  have p777 : At e s777 777 := p773.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w773 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p773 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s773 = s777 from shrStep _ .rcx 4 4 4 p773.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s781 := next (put s777 .r10 (addr (u64At m (a.view+16)))) 4
  have p781 : At e s781 781 := (p777.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr777 : get s777 .rdi = addr a.view :=
    (p777.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w777 := single (i := load .r10 (addr 16) 4) ha p777 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s777 = s781 from by
      rw [loadStep _ _ _ _ p777.frame.live, viewWord ha p777.frame ptr777 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s777 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr777,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s784 := maskResult s781
  have p784 : At e s784 784 := p781.mask
  have w781 := single (acs := []) (i := binReg .and .rcx .r10) ha p781 rfl (by decide)
    (show step (binReg .and .rcx .r10) s781 = s784 from maskStep _ p781.frame.live) rfl ⟨rfl,rfl⟩
  let s787 := retainResult s784
  have p787 : At e s787 787 := p784.retain
  have w784 := single (acs := []) (i := binReg .and .rdx .r10) ha p784 rfl (by decide)
    (show step (binReg .and .rdx .r10) s784 = s787 from retainStep _ p784.frame.live) rfl ⟨rfl,rfl⟩
  let s790 := addResult s787 .rdx (get s787 .rcx) 3
  have p790 : At e s790 790 := p787.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w787 := single (acs := []) (i := binReg .add .rdx .rcx) ha p787 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s787 = s790 from addStep _ _ _ p787.frame.live) rfl ⟨rfl,rfl⟩
  let s793 := next (put s790 .rcx (get s790 .rdx)) 3
  have p793 : At e s793 793 := (p790.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w790 := single (acs := []) (i := copyReg .rcx .rdx) ha p790 rfl (by decide)
    (show step (copyReg .rcx .rdx) s790 = s793 from movStep _ _ _ p790.frame.live) rfl ⟨rfl,rfl⟩
  let s797 := shifted s793 .shr .rcx 8 (get s793 .rcx >>> 8) 4
  have p797 : At e s797 797 := p793.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w793 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p793 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s793 = s797 from shrStep _ .rcx 8 8 4 p793.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s801 := next (put s797 .r10 (addr (u64At m (a.view+24)))) 4
  have p801 : At e s801 801 := (p797.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr797 : get s797 .rdi = addr a.view :=
    (p797.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w797 := single (i := load .r10 (addr 24) 4) ha p797 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s797 = s801 from by
      rw [loadStep _ _ _ _ p797.frame.live, viewWord ha p797.frame ptr797 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s797 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr797,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s804 := maskResult s801
  have p804 : At e s804 804 := p801.mask
  have w801 := single (acs := []) (i := binReg .and .rcx .r10) ha p801 rfl (by decide)
    (show step (binReg .and .rcx .r10) s801 = s804 from maskStep _ p801.frame.live) rfl ⟨rfl,rfl⟩
  let s807 := retainResult s804
  have p807 : At e s807 807 := p804.retain
  have w804 := single (acs := []) (i := binReg .and .rdx .r10) ha p804 rfl (by decide)
    (show step (binReg .and .rdx .r10) s804 = s807 from retainStep _ p804.frame.live) rfl ⟨rfl,rfl⟩
  let s810 := addResult s807 .rdx (get s807 .rcx) 3
  have p810 : At e s810 810 := p807.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w807 := single (acs := []) (i := binReg .add .rdx .rcx) ha p807 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s807 = s810 from addStep _ _ _ p807.frame.live) rfl ⟨rfl,rfl⟩
  let s813 := addResult s810 .rax (get s810 .rdx) 3
  have p813 : At e s813 813 := p810.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w810 := single (acs := []) (i := binReg .add .rax .rdx) ha p810 rfl (by decide)
    (show step (binReg .add .rax .rdx) s810 = s813 from addStep _ _ _ p810.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w770.append w773).append w777).append w781).append w784).append w787).append w790).append w793).append w797).append w801).append w804).append w807).append w810)
  refine ⟨s813,p813,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s773,s777,s781,s784,s787,s790,s793,s797,s801,s804,s807,s810,s813,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
