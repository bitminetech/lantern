import LanternProofs.X86_64.lantern_block_scratch.LoadPayload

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

def payloadTrace : List Nat := [138, 141, 144, 150, 154, 157, 160, 163, 166, 169, 172, 176, 180, 183]

def payloadAccess (_a : Args) : List DataAccess := []

theorem doPayload {e : Env} {m : Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s138 : Cpu}
    (p138 : At e s138 138)
    (hi : get s138 .rax = test2 m a)
    (hb : get s138 .rdx = addr (field m a 32)) :
    ∃ t, At e t 186 ∧
      get t .rax = test3 m a ∧
      Fragment a.preset e s138 t payloadTrace (payloadAccess a) := by
  let s141 := next (put s138 .rcx (get s138 .rdx)) 3
  have p141 : At e s141 141 := (p138.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w138 := single (acs := []) (i := copyReg .rcx .rdx) ha p138 rfl (by decide)
    (show step (copyReg .rcx .rdx) s138 = s141 from movStep _ _ _ p138.frame.live) rfl ⟨rfl,rfl⟩
  let s144 := subResult s141 .rcx (get s141 .rax) 3
  have p144 : At e s144 144 := p141.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w141 := single (acs := []) (i := binReg .sub .rcx .rax) ha p141 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s141 = s144 from subStep _ _ _ p141.frame.live) rfl ⟨rfl,rfl⟩
  let s150 := next (put s144 .r10 (0)) 6
  have p150 : At e s150 150 := (p144.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w144 := single (acs := []) (i := literal .r10 0 6) ha p144 rfl (by decide)
    (show step (literal .r10 0 6) s144 = s150 from literalStep _ _ _ _ p144.frame.live) rfl ⟨rfl,rfl⟩
  let s154 := subResult s150 .r10 (1) 4
  have p154 : At e s154 154 := p150.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w150 := single (acs := []) (i := binImm .sub .r10 1) ha p150 rfl (by decide)
    (show step (binImm .sub .r10 1) s150 = s154 from subImmStep _ _ _ p150.frame.live) rfl ⟨rfl,rfl⟩
  let s157 := subResult s154 .r10 (get s154 .rdx) 3
  have p157 : At e s157 157 := p154.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w154 := single (acs := []) (i := binReg .sub .r10 .rdx) ha p154 rfl (by decide)
    (show step (binReg .sub .r10 .rdx) s154 = s157 from subStep _ _ _ p154.frame.live) rfl ⟨rfl,rfl⟩
  let s160 := next (put s157 .rdx (get s157 .rax)) 3
  have p160 : At e s160 160 := (p157.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w157 := single (acs := []) (i := copyReg .rdx .rax) ha p157 rfl (by decide)
    (show step (copyReg .rdx .rax) s157 = s160 from movStep _ _ _ p157.frame.live) rfl ⟨rfl,rfl⟩
  let s163 := uniteResult s160
  have p163 : At e s163 163 := p160.unite
  have w160 := single (acs := []) (i := binReg .or .rdx .r10) ha p160 rfl (by decide)
    (show step (binReg .or .rdx .r10) s160 = s163 from uniteStep _ p160.frame.live) rfl ⟨rfl,rfl⟩
  let s166 := meetResult s163
  have p166 : At e s166 166 := p163.meet
  have w163 := single (acs := []) (i := binReg .and .rdx .rcx) ha p163 rfl (by decide)
    (show step (binReg .and .rdx .rcx) s163 = s166 from meetStep _ p163.frame.live) rfl ⟨rfl,rfl⟩
  let s169 := retainResult s166
  have p169 : At e s169 169 := p166.retain
  have w166 := single (acs := []) (i := binReg .and .r10 .rax) ha p166 rfl (by decide)
    (show step (binReg .and .r10 .rax) s166 = s169 from retainStep _ p166.frame.live) rfl ⟨rfl,rfl⟩
  let s172 := uniteResult s169
  have p172 : At e s172 172 := p169.unite
  have w169 := single (acs := []) (i := binReg .or .rdx .r10) ha p169 rfl (by decide)
    (show step (binReg .or .rdx .r10) s169 = s172 from uniteStep _ p169.frame.live) rfl ⟨rfl,rfl⟩
  let s176 := shifted s172 .shr .rdx 63 (get s172 .rdx >>> 63) 4
  have p176 : At e s176 176 := p172.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w172 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p172 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s172 = s176 from shrStep _ .rdx 63 63 4 p172.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s180 := subResult s176 .rdx (1) 4
  have p180 : At e s180 180 := p176.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w176 := single (acs := []) (i := binImm .sub .rdx 1) ha p176 rfl (by decide)
    (show step (binImm .sub .rdx 1) s176 = s180 from subImmStep _ _ _ p176.frame.live) rfl ⟨rfl,rfl⟩
  let s183 := maskResult s180
  have p183 : At e s183 183 := p180.mask
  have w180 := single (acs := []) (i := binReg .and .rcx .rdx) ha p180 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s180 = s183 from maskStep _ p180.frame.live) rfl ⟨rfl,rfl⟩
  let s186 := addResult s183 .rax (get s183 .rcx) 3
  have p186 : At e s186 186 := p183.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w183 := single (acs := []) (i := binReg .add .rax .rcx) ha p183 rfl (by decide)
    (show step (binReg .add .rax .rcx) s183 = s186 from addStep _ _ _ p183.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((w138.append w141).append w144).append w150).append w154).append w157).append w160).append w163).append w166).append w169).append w172).append w176).append w180).append w183)
  refine ⟨s186,p186,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s141,s144,s150,s154,s157,s160,s163,s166,s169,s172,s176,s180,s183,s186,hi,hb,test3,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
