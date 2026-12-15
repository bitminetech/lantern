import LanternProofs.X86_64.lantern_block_scratch.Sizes

namespace Lantern.Proofs.X86_64.lantern_block_scratch

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def attestTrace : List Nat := [34, 37, 40, 46, 50, 53, 56, 59, 62, 65, 68, 72, 76, 79]

def attestAccess (_a : Args) : List DataAccess := []

theorem doAttest {e : Env} {m : Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s34 : Cpu}
    (p34 : At e s34 34)
    (hi : get s34 .rax = ((((addr (field m a 0) <<< 3) <<< 2) + (addr (field m a 0) <<< 3)) <<< 1) + addr (field m a 8))
    (hb : get s34 .rdx = (addr (field m a 0) <<< 3) + addr (field m a 16)) :
    ∃ t, At e t 82 ∧
      get t .rax = test1 m a ∧
      Fragment a.preset e s34 t attestTrace (attestAccess a) := by
  let s37 := next (put s34 .rcx (get s34 .rdx)) 3
  have p37 : At e s37 37 := (p34.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w34 := single (acs := []) (i := copyReg .rcx .rdx) ha p34 rfl (by decide)
    (show step (copyReg .rcx .rdx) s34 = s37 from movStep _ _ _ p34.frame.live) rfl ⟨rfl,rfl⟩
  let s40 := subResult s37 .rcx (get s37 .rax) 3
  have p40 : At e s40 40 := p37.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w37 := single (acs := []) (i := binReg .sub .rcx .rax) ha p37 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s37 = s40 from subStep _ _ _ p37.frame.live) rfl ⟨rfl,rfl⟩
  let s46 := next (put s40 .r10 (0)) 6
  have p46 : At e s46 46 := (p40.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w40 := single (acs := []) (i := literal .r10 0 6) ha p40 rfl (by decide)
    (show step (literal .r10 0 6) s40 = s46 from literalStep _ _ _ _ p40.frame.live) rfl ⟨rfl,rfl⟩
  let s50 := subResult s46 .r10 (1) 4
  have p50 : At e s50 50 := p46.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w46 := single (acs := []) (i := binImm .sub .r10 1) ha p46 rfl (by decide)
    (show step (binImm .sub .r10 1) s46 = s50 from subImmStep _ _ _ p46.frame.live) rfl ⟨rfl,rfl⟩
  let s53 := subResult s50 .r10 (get s50 .rdx) 3
  have p53 : At e s53 53 := p50.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w50 := single (acs := []) (i := binReg .sub .r10 .rdx) ha p50 rfl (by decide)
    (show step (binReg .sub .r10 .rdx) s50 = s53 from subStep _ _ _ p50.frame.live) rfl ⟨rfl,rfl⟩
  let s56 := next (put s53 .rdx (get s53 .rax)) 3
  have p56 : At e s56 56 := (p53.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w53 := single (acs := []) (i := copyReg .rdx .rax) ha p53 rfl (by decide)
    (show step (copyReg .rdx .rax) s53 = s56 from movStep _ _ _ p53.frame.live) rfl ⟨rfl,rfl⟩
  let s59 := uniteResult s56
  have p59 : At e s59 59 := p56.unite
  have w56 := single (acs := []) (i := binReg .or .rdx .r10) ha p56 rfl (by decide)
    (show step (binReg .or .rdx .r10) s56 = s59 from uniteStep _ p56.frame.live) rfl ⟨rfl,rfl⟩
  let s62 := meetResult s59
  have p62 : At e s62 62 := p59.meet
  have w59 := single (acs := []) (i := binReg .and .rdx .rcx) ha p59 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s59 = s62 from meetStep _ p59.frame.live) rfl ⟨rfl,rfl⟩
  let s65 := retainResult s62
  have p65 : At e s65 65 := p62.retain
  have w62 := single (acs := []) (i := binReg .and .r10 .rax) ha p62 rfl (by decide)
    (show step (binReg .and .r10 .rax) s62 = s65 from retainStep _ p62.frame.live) rfl ⟨rfl,rfl⟩
  let s68 := uniteResult s65
  have p68 : At e s68 68 := p65.unite
  have w65 := single (acs := []) (i := binReg .or .rdx .r10) ha p65 rfl (by decide)
    (show step (binReg .or .rdx .r10) s65 = s68 from uniteStep _ p65.frame.live) rfl ⟨rfl,rfl⟩
  let s72 := shifted s68 .shr .rdx 63 (get s68 .rdx >>> 63) 4
  have p72 : At e s72 72 := p68.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w68 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p68 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s68 = s72 from shrStep _ .rdx 63 63 4 p68.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s76 := subResult s72 .rdx (1) 4
  have p76 : At e s76 76 := p72.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w72 := single (acs := []) (i := binImm .sub .rdx 1) ha p72 rfl (by decide)
    (show step (binImm .sub .rdx 1) s72 = s76 from subImmStep _ _ _ p72.frame.live) rfl ⟨rfl,rfl⟩
  let s79 := maskResult s76
  have p79 : At e s79 79 := p76.mask
  have w76 := single (acs := []) (i := binReg .and .rcx .rdx) ha p76 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s76 = s79 from maskStep _ p76.frame.live) rfl ⟨rfl,rfl⟩
  let s82 := addResult s79 .rax (get s79 .rcx) 3
  have p82 : At e s82 82 := p79.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w79 := single (acs := []) (i := binReg .add .rax .rcx) ha p79 rfl (by decide)
    (show step (binReg .add .rax .rcx) s79 = s82 from addStep _ _ _ p79.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((w34.append w37).append w40).append w46).append w50).append w53).append w56).append w59).append w62).append w65).append w68).append w72).append w76).append w79)
  refine ⟨s82,p82,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s37,s40,s46,s50,s53,s56,s59,s62,s65,s68,s72,s76,s79,s82,hi,hb,test1,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
