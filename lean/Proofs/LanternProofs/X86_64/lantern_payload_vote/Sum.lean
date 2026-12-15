import LanternProofs.X86_64.lantern_payload_vote.Count7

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

def sumTrace : List Nat := [813, 816, 820, 823, 826, 830, 833, 837]

def sumAccess (_a : Args) : List DataAccess := []

theorem doSum {e : Env} {m : Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s813 : Cpu}
    (p813 : At e s813 813)
    (hi : get s813 .rax = accumulate m a 8) :
    ∃ t, At e t 841 ∧
      get t .rax = collapse (accumulate m a 8) ∧
      Fragment a.preset e s813 t sumTrace (sumAccess a) := by
  let s816 := next (put s813 .rdx (get s813 .rax)) 3
  have p816 : At e s816 816 := (p813.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w813 := single (acs := []) (i := copyReg .rdx .rax) ha p813 rfl (by decide)
    (show step (copyReg .rdx .rax) s813 = s816 from movStep _ _ _ p813.frame.live) rfl ⟨rfl,rfl⟩
  let s820 := shifted s816 .shr .rdx 32 (get s816 .rdx >>> 32) 4
  have p820 : At e s820 820 := p816.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 32 _ 4
  have w816 := single (acs := []) (i := fixed .shr .rdx 32 4) ha p816 rfl (by decide)
    (show step (fixed .shr .rdx 32 4) s816 = s820 from shrStep _ .rdx 32 32 4 p816.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s823 := addResult s820 .rax (get s820 .rdx) 3
  have p823 : At e s823 823 := p820.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w820 := single (acs := []) (i := binReg .add .rax .rdx) ha p820 rfl (by decide)
    (show step (binReg .add .rax .rdx) s820 = s823 from addStep _ _ _ p820.frame.live) rfl ⟨rfl,rfl⟩
  let s826 := next (put s823 .rdx (get s823 .rax)) 3
  have p826 : At e s826 826 := (p823.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w823 := single (acs := []) (i := copyReg .rdx .rax) ha p823 rfl (by decide)
    (show step (copyReg .rdx .rax) s823 = s826 from movStep _ _ _ p823.frame.live) rfl ⟨rfl,rfl⟩
  let s830 := shifted s826 .shr .rdx 16 (get s826 .rdx >>> 16) 4
  have p830 : At e s830 830 := p826.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 16 _ 4
  have w826 := single (acs := []) (i := fixed .shr .rdx 16 4) ha p826 rfl (by decide)
    (show step (fixed .shr .rdx 16 4) s826 = s830 from shrStep _ .rdx 16 16 4 p826.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s833 := addResult s830 .rax (get s830 .rdx) 3
  have p833 : At e s833 833 := p830.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w830 := single (acs := []) (i := binReg .add .rax .rdx) ha p830 rfl (by decide)
    (show step (binReg .add .rax .rdx) s830 = s833 from addStep _ _ _ p830.frame.live) rfl ⟨rfl,rfl⟩
  let s837 := shifted s833 .shl .rax 48 (get s833 .rax <<< 48) 4
  have p837 : At e s837 837 := p833.shiftedAt .shl (r := .rax) (by simp [kept,sysvCalleeSaved]) 48 _ 4
  have w833 := single (acs := []) (i := fixed .shl .rax 48 4) ha p833 rfl (by decide)
    (show step (fixed .shl .rax 48 4) s833 = s837 from shlStep _ .rax 48 48 4 p833.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s841 := shifted s837 .shr .rax 48 (get s837 .rax >>> 48) 4
  have p841 : At e s841 841 := p837.shiftedAt .shr (r := .rax) (by simp [kept,sysvCalleeSaved]) 48 _ 4
  have w837 := single (acs := []) (i := fixed .shr .rax 48 4) ha p837 rfl (by decide)
    (show step (fixed .shr .rax 48 4) s837 = s841 from shrStep _ .rax 48 48 4 p837.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := (((((((w813.append w816).append w820).append w823).append w826).append w830).append w833).append w837)
  refine ⟨s841,p841,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s816,s820,s823,s826,s830,s833,s837,s841,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,collapse] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
