import LanternProofs.X86_64.lantern_node_protocol.Select

namespace Lantern.Proofs.X86_64.lantern_node_protocol

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def earlyTrace : List Nat := [37, 42, 45, 49, 52, 57, 60, 64, 67, 72, 75, 79]

theorem doEarly {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s37 : Cpu}
    (p37 : At e s37 37)
    (hi : get s37 .rax = selected (addr (key m a)))
    (hw : get s37 .r10 = validMask (addr (key m a)))
    (hb : get s37 .rdx = selected (addr (key m a)) + 1) :
    ∃ t, At e t 82 ∧
      get t .rax = selected (addr (key m a)) ∧
      get t .r10 = validMask (addr (key m a)) ∧
      get t .rdx = early (selected (addr (key m a))) ∧
      Fragment a.preset e s37 t earlyTrace [] := by
  let s42 := next (put s37 .rcx (0)) 5
  have p42 : At e s42 42 := (p37.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w37 := single (acs := []) (i := literal .rcx 0 5) ha p37 rfl (by decide)
    (show step (literal .rcx 0 5) s37 = s42 from literalStep _ _ _ _ p37.frame.live) rfl ⟨rfl,rfl⟩
  let s45 := subResult s42 .rcx (get s42 .rax) 3
  have p45 : At e s45 45 := p42.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w42 := single (acs := []) (i := binReg .sub .rcx .rax) ha p42 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s42 = s45 from subStep _ _ _ p42.frame.live) rfl ⟨rfl,rfl⟩
  let s49 := shifted s45 .shr .rcx 63 (get s45 .rcx >>> 63) 4
  have p49 : At e s49 49 := p45.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w45 := single (acs := []) (i := fixed .shr .rcx 63 4) ha p45 rfl (by decide)
    (show step (fixed .shr .rcx 63 4) s45 = s49 from shrStep _ .rcx 63 63 4 p45.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s52 := subResult s49 .rdx (get s49 .rcx) 3
  have p52 : At e s52 52 := p49.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w49 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p49 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s49 = s52 from subStep _ _ _ p49.frame.live) rfl ⟨rfl,rfl⟩
  let s57 := next (put s52 .rcx (3)) 5
  have p57 : At e s57 57 := (p52.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w52 := single (acs := []) (i := literal .rcx 3 5) ha p52 rfl (by decide)
    (show step (literal .rcx 3 5) s52 = s57 from literalStep _ _ _ _ p52.frame.live) rfl ⟨rfl,rfl⟩
  let s60 := subResult s57 .rcx (get s57 .rax) 3
  have p60 : At e s60 60 := p57.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w57 := single (acs := []) (i := binReg .sub .rcx .rax) ha p57 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s57 = s60 from subStep _ _ _ p57.frame.live) rfl ⟨rfl,rfl⟩
  let s64 := shifted s60 .shr .rcx 63 (get s60 .rcx >>> 63) 4
  have p64 : At e s64 64 := p60.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w60 := single (acs := []) (i := fixed .shr .rcx 63 4) ha p60 rfl (by decide)
    (show step (fixed .shr .rcx 63 4) s60 = s64 from shrStep _ .rcx 63 63 4 p60.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s67 := subResult s64 .rdx (get s64 .rcx) 3
  have p67 : At e s67 67 := p64.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w64 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p64 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s64 = s67 from subStep _ _ _ p64.frame.live) rfl ⟨rfl,rfl⟩
  let s72 := next (put s67 .rcx (5)) 5
  have p72 : At e s72 72 := (p67.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w67 := single (acs := []) (i := literal .rcx 5 5) ha p67 rfl (by decide)
    (show step (literal .rcx 5 5) s67 = s72 from literalStep _ _ _ _ p67.frame.live) rfl ⟨rfl,rfl⟩
  let s75 := subResult s72 .rcx (get s72 .rax) 3
  have p75 : At e s75 75 := p72.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w72 := single (acs := []) (i := binReg .sub .rcx .rax) ha p72 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s72 = s75 from subStep _ _ _ p72.frame.live) rfl ⟨rfl,rfl⟩
  let s79 := shifted s75 .shr .rcx 63 (get s75 .rcx >>> 63) 4
  have p79 : At e s79 79 := p75.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w75 := single (acs := []) (i := fixed .shr .rcx 63 4) ha p75 rfl (by decide)
    (show step (fixed .shr .rcx 63 4) s75 = s79 from shrStep _ .rcx 63 63 4 p75.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s82 := subResult s79 .rdx (get s79 .rcx) 3
  have p82 : At e s82 82 := p79.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w79 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p79 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s79 = s82 from subStep _ _ _ p79.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w37.append w42).append w45).append w49).append w52).append w57).append w60).append w64).append w67).append w72).append w75).append w79)
  refine ⟨s82,p82,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s42,s45,s49,s52,s57,s60,s64,s67,s72,s75,s79,s82,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s42,s45,s49,s52,s57,s60,s64,s67,s72,s75,s79,s82,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s42,s45,s49,s52,s57,s60,s64,s67,s72,s75,s79,s82,hi,hw,hb] <;> rfl

end Lantern.Proofs.X86_64.lantern_node_protocol
