import LanternProofs.X86_64.lantern_node_protocol.Early

namespace Lantern.Proofs.X86_64.lantern_node_protocol

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def methodTrace : List Nat := [82, 87, 90, 94, 97, 102, 105, 109, 112, 115, 118]

theorem doMethod {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s82 : Cpu}
    (p82 : At e s82 82)
    (hi : get s82 .rax = selected (addr (key m a)))
    (hw : get s82 .r10 = validMask (addr (key m a)))
    (hb : get s82 .rdx = early (selected (addr (key m a)))) :
    ∃ t, At e t 121 ∧
      get t .r10 = validMask (addr (key m a)) ∧
      get t .rcx = selected (addr (key m a)) <<< 1 ∧
      get t .rdx = methodWord (addr (key m a)) ∧
      Fragment a.preset e s82 t methodTrace [] := by
  let s87 := next (put s82 .rcx (8)) 5
  have p87 : At e s87 87 := (p82.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w82 := single (acs := []) (i := literal .rcx 8 5) ha p82 rfl (by decide)
    (show step (literal .rcx 8 5) s82 = s87 from literalStep _ _ _ _ p82.frame.live) rfl ⟨rfl,rfl⟩
  let s90 := subResult s87 .rcx (get s87 .rax) 3
  have p90 : At e s90 90 := p87.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w87 := single (acs := []) (i := binReg .sub .rcx .rax) ha p87 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s87 = s90 from subStep _ _ _ p87.frame.live) rfl ⟨rfl,rfl⟩
  let s94 := shifted s90 .shr .rcx 63 (get s90 .rcx >>> 63) 4
  have p94 : At e s94 94 := p90.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w90 := single (acs := []) (i := fixed .shr .rcx 63 4) ha p90 rfl (by decide)
    (show step (fixed .shr .rcx 63 4) s90 = s94 from shrStep _ .rcx 63 63 4 p90.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s97 := subResult s94 .rdx (get s94 .rcx) 3
  have p97 : At e s97 97 := p94.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w94 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p94 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s94 = s97 from subStep _ _ _ p94.frame.live) rfl ⟨rfl,rfl⟩
  let s102 := next (put s97 .rcx (9)) 5
  have p102 : At e s102 102 := (p97.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w97 := single (acs := []) (i := literal .rcx 9 5) ha p97 rfl (by decide)
    (show step (literal .rcx 9 5) s97 = s102 from literalStep _ _ _ _ p97.frame.live) rfl ⟨rfl,rfl⟩
  let s105 := subResult s102 .rcx (get s102 .rax) 3
  have p105 : At e s105 105 := p102.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w102 := single (acs := []) (i := binReg .sub .rcx .rax) ha p102 rfl (by decide)
    (show step (binReg .sub .rcx .rax) s102 = s105 from subStep _ _ _ p102.frame.live) rfl ⟨rfl,rfl⟩
  let s109 := shifted s105 .shr .rcx 63 (get s105 .rcx >>> 63) 4
  have p109 : At e s109 109 := p105.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w105 := single (acs := []) (i := fixed .shr .rcx 63 4) ha p105 rfl (by decide)
    (show step (fixed .shr .rcx 63 4) s105 = s109 from shrStep _ .rcx 63 63 4 p105.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s112 := subResult s109 .rdx (get s109 .rcx) 3
  have p112 : At e s112 112 := p109.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w109 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p109 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s109 = s112 from subStep _ _ _ p109.frame.live) rfl ⟨rfl,rfl⟩
  let s115 := applyMaskResult s112
  have p115 : At e s115 115 := p112.applyMask
  have w112 := single (acs := []) (i := binReg .and .rdx .r10) ha p112 rfl (by decide)
    (show step (binReg .and .rdx .r10) s112 = s115 from applyMaskStep _ p112.frame.live) rfl ⟨rfl,rfl⟩
  let s118 := next (put s115 .rcx (get s115 .rax)) 3
  have p118 : At e s118 118 := (p115.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w115 := single (acs := []) (i := copyReg .rcx .rax) ha p115 rfl (by decide)
    (show step (copyReg .rcx .rax) s115 = s118 from movStep _ _ _ p115.frame.live) rfl ⟨rfl,rfl⟩
  let s121 := shifted s118 .shl .rcx 1 (get s118 .rcx <<< 1) 3
  have p121 : At e s121 121 := p118.shiftedAt .shl (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w118 := single (acs := []) (i := fixed .shl .rcx 1 3) ha p118 rfl (by decide)
    (show step (fixed .shl .rcx 1 3) s118 = s121 from shlStep _ .rcx 1 1 3 p118.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := ((((((((((w82.append w87).append w90).append w94).append w97).append w102).append w105).append w109).append w112).append w115).append w118)
  refine ⟨s121,p121,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s87,s90,s94,s97,s102,s105,s109,s112,s115,s118,s121,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s87,s90,s94,s97,s102,s105,s109,s112,s115,s118,s121,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s87,s90,s94,s97,s102,s105,s109,s112,s115,s118,s121,hi,hw,hb] <;> rfl

end Lantern.Proofs.X86_64.lantern_node_protocol
