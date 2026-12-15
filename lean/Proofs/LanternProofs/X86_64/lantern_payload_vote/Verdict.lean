import LanternProofs.X86_64.lantern_payload_vote.Sum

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

def verdictTrace : List Nat := [841, 845, 848, 852, 856, 860, 863, 867, 870, 873]

def verdictAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+48),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+40),8⟩]

theorem doVerdict {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s841 : Cpu}
    (p841 : At e s841 841)
    (hi : get s841 .rax = collapse (accumulate m a 8)) :
    ∃ t, At e t 876 ∧
      get t .rax = addr (Lantern.Reference.PayloadVote.ref m a) ∧
      Fragment a.preset e s841 t verdictTrace (verdictAccess a) := by
  let s845 := next (put s841 .rdx (addr (u64At m (a.view+48)))) 4
  have p845 : At e s845 845 := (p841.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr841 : get s841 .rdi = addr a.view :=
    (p841.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w841 := single (i := load .rdx (addr 48) 4) ha p841 rfl (by decide)
    (show step (load .rdx (addr 48) 4) s841 = s845 from by
      rw [loadStep _ _ _ _ p841.frame.live, viewWord ha p841.frame ptr841 48 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 48) 4) s841 = [⟨false,addr (a.view+48),8⟩] from by
      rw [viewRead,ptr841,← show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s848 := subResult s845 .rdx (get s845 .rax) 3
  have p848 : At e s848 848 := p845.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w845 := single (acs := []) (i := binReg .sub .rdx .rax) ha p845 rfl (by decide)
    (show step (binReg .sub .rdx .rax) s845 = s848 from subStep _ _ _ p845.frame.live) rfl ⟨rfl,rfl⟩
  let s852 := shifted s848 .shr .rdx 63 (get s848 .rdx >>> 63) 4
  have p852 : At e s852 852 := p848.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w848 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p848 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s848 = s852 from shrStep _ .rdx 63 63 4 p848.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s856 := next (put s852 .rcx (addr (u64At m (a.view+32)))) 4
  have p856 : At e s856 856 := (p852.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr852 : get s852 .rdi = addr a.view :=
    (p852.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w852 := single (i := load .rcx (addr 32) 4) ha p852 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s852 = s856 from by
      rw [loadStep _ _ _ _ p852.frame.live, viewWord ha p852.frame ptr852 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s852 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr852,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s860 := shifted s856 .shr .rcx 63 (get s856 .rcx >>> 63) 4
  have p860 : At e s860 860 := p856.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w856 := single (acs := []) (i := fixed .shr .rcx 63 4) ha p856 rfl (by decide)
    (show step (fixed .shr .rcx 63 4) s856 = s860 from shrStep _ .rcx 63 63 4 p856.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s863 := flipResult s860
  have p863 : At e s863 863 := p860.flip
  have w860 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p860 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s860 = s863 from flipStep _ p860.frame.live) rfl ⟨rfl,rfl⟩
  let s867 := next (put s863 .r10 (addr (u64At m (a.view+40)))) 4
  have p867 : At e s867 867 := (p863.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr863 : get s863 .rdi = addr a.view :=
    (p863.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w863 := single (i := load .r10 (addr 40) 4) ha p863 rfl (by decide)
    (show step (load .r10 (addr 40) 4) s863 = s867 from by
      rw [loadStep _ _ _ _ p863.frame.live, viewWord ha p863.frame ptr863 40 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 40) 4) s863 = [⟨false,addr (a.view+40),8⟩] from by
      rw [viewRead,ptr863,← show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s870 := retainResult s867
  have p870 : At e s870 870 := p867.retain
  have w867 := single (acs := []) (i := binReg .and .rdx .r10) ha p867 rfl (by decide)
    (show step (binReg .and .rdx .r10) s867 = s870 from retainStep _ p867.frame.live) rfl ⟨rfl,rfl⟩
  let s873 := flipResult s870
  have p873 : At e s873 873 := p870.flip
  have w870 := single (acs := []) (i := binReg .xor .rdx .rcx) ha p870 rfl (by decide)
    (show step (binReg .xor .rdx .rcx) s870 = s873 from flipStep _ p870.frame.live) rfl ⟨rfl,rfl⟩
  let s876 := next (put s873 .rax (get s873 .rdx)) 3
  have p876 : At e s876 876 := (p873.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w873 := single (acs := []) (i := copyReg .rax .rdx) ha p873 rfl (by decide)
    (show step (copyReg .rax .rdx) s873 = s876 from movStep _ _ _ p873.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((w841.append w845).append w848).append w852).append w856).append w860).append w863).append w867).append w870).append w873)
  refine ⟨s876,p876,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s845,s848,s852,s856,s860,s863,s867,s870,s873,s876,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,outcome] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
