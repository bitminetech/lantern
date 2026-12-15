import LanternProofs.X86_64.lantern_block_scratch.LoadWithdrawals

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

def withdrawalsTrace : List Nat := [86, 89, 92, 98, 102, 105, 108, 111, 114, 117, 120, 124, 128, 131]

def withdrawalsAccess (_a : Args) : List DataAccess := []

theorem doWithdrawals {e : Env} {m : Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s86 : Cpu}
    (p86 : At e s86 86)
    (hi : get s86 .rax = test1 m a)
    (hb : get s86 .rdx = addr (field m a 24)) :
    ∃ t, At e t 134 ∧
      get t .rax = test2 m a ∧
      Fragment a.preset e s86 t withdrawalsTrace (withdrawalsAccess a) := by
  let s89 := next (put s86 .rcx (get s86 .rdx)) 3
  have p89 : At e s89 89 := (p86.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w86 := single (acs := []) (i := copyReg .rcx .rdx) ha p86 rfl (by decide)
    (show step (copyReg .rcx .rdx) s86 = s89 from movStep _ _ _ p86.frame.live) rfl ⟨rfl,rfl⟩
  let s92 := subResult s89 .rcx (get s89 .rax) 3
  have p92 : At e s92 92 := p89.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w89 := single (acs := []) (i := binReg .sub .rcx .rax) ha p89 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s89 = s92 from subStep _ _ _ p89.frame.live) rfl ⟨rfl,rfl⟩
  let s98 := next (put s92 .r10 (0)) 6
  have p98 : At e s98 98 := (p92.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w92 := single (acs := []) (i := literal .r10 0 6) ha p92 rfl (by decide)
    (show step (literal .r10 0 6) s92 = s98 from literalStep _ _ _ _ p92.frame.live) rfl ⟨rfl,rfl⟩
  let s102 := subResult s98 .r10 (1) 4
  have p102 : At e s102 102 := p98.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w98 := single (acs := []) (i := binImm .sub .r10 1) ha p98 rfl (by decide)
    (show step (binImm .sub .r10 1) s98 = s102 from subImmStep _ _ _ p98.frame.live) rfl ⟨rfl,rfl⟩
  let s105 := subResult s102 .r10 (get s102 .rdx) 3
  have p105 : At e s105 105 := p102.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w102 := single (acs := []) (i := binReg .sub .r10 .rdx) ha p102 rfl (by decide)
    (show step (binReg .sub .r10 .rdx) s102 = s105 from subStep _ _ _ p102.frame.live) rfl ⟨rfl,rfl⟩
  let s108 := next (put s105 .rdx (get s105 .rax)) 3
  have p108 : At e s108 108 := (p105.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w105 := single (acs := []) (i := copyReg .rdx .rax) ha p105 rfl (by decide)
    (show step (copyReg .rdx .rax) s105 = s108 from movStep _ _ _ p105.frame.live) rfl ⟨rfl,rfl⟩
  let s111 := uniteResult s108
  have p111 : At e s111 111 := p108.unite
  have w108 := single (acs := []) (i := binReg .or .rdx .r10) ha p108 rfl (by decide)
    (show step (binReg .or .rdx .r10) s108 = s111 from uniteStep _ p108.frame.live) rfl ⟨rfl,rfl⟩
  let s114 := meetResult s111
  have p114 : At e s114 114 := p111.meet
  have w111 := single (acs := []) (i := binReg .and .rdx .rcx) ha p111 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s111 = s114 from meetStep _ p111.frame.live) rfl ⟨rfl,rfl⟩
  let s117 := retainResult s114
  have p117 : At e s117 117 := p114.retain
  have w114 := single (acs := []) (i := binReg .and .r10 .rax) ha p114 rfl (by decide)
    (show step (binReg .and .r10 .rax) s114 = s117 from retainStep _ p114.frame.live) rfl ⟨rfl,rfl⟩
  let s120 := uniteResult s117
  have p120 : At e s120 120 := p117.unite
  have w117 := single (acs := []) (i := binReg .or .rdx .r10) ha p117 rfl (by decide)
    (show step (binReg .or .rdx .r10) s117 = s120 from uniteStep _ p117.frame.live) rfl ⟨rfl,rfl⟩
  let s124 := shifted s120 .shr .rdx 63 (get s120 .rdx >>> 63) 4
  have p124 : At e s124 124 := p120.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w120 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p120 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s120 = s124 from shrStep _ .rdx 63 63 4 p120.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s128 := subResult s124 .rdx (1) 4
  have p128 : At e s128 128 := p124.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w124 := single (acs := []) (i := binImm .sub .rdx 1) ha p124 rfl (by decide)
    (show step (binImm .sub .rdx 1) s124 = s128 from subImmStep _ _ _ p124.frame.live) rfl ⟨rfl,rfl⟩
  let s131 := maskResult s128
  have p131 : At e s131 131 := p128.mask
  have w128 := single (acs := []) (i := binReg .and .rcx .rdx) ha p128 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s128 = s131 from maskStep _ p128.frame.live) rfl ⟨rfl,rfl⟩
  let s134 := addResult s131 .rax (get s131 .rcx) 3
  have p134 : At e s134 134 := p131.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w131 := single (acs := []) (i := binReg .add .rax .rcx) ha p131 rfl (by decide)
    (show step (binReg .add .rax .rcx) s131 = s134 from addStep _ _ _ p131.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((w86.append w89).append w92).append w98).append w102).append w105).append w108).append w111).append w114).append w117).append w120).append w124).append w128).append w131)
  refine ⟨s134,p134,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s89,s92,s98,s102,s105,s108,s111,s114,s117,s120,s124,s128,s131,s134,hi,hb,test2,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
