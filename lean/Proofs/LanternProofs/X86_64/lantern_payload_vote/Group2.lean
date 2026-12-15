import LanternProofs.X86_64.lantern_payload_vote.Read2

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

def group2Trace : List Nat := [216, 219, 222, 225, 228, 231, 234, 237, 241, 245, 248, 251]

def group2Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup2 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s216 : Cpu}
    (p216 : At e s216 216)
    (hb : get s216 .rdx = matching m a 2)
    (hi : get s216 .rax = accumulate m a 2) :
    ∃ t, At e t 254 ∧
      get t .rdx = nibbles (matching m a 2) ∧
      get t .rax = accumulate m a 2 ∧
      Fragment a.preset e s216 t group2Trace (group2Access a) := by
  let s219 := next (put s216 .rcx (get s216 .rdx)) 3
  have p219 : At e s219 219 := (p216.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w216 := single (acs := []) (i := copyReg .rcx .rdx) ha p216 rfl (by decide)
    (show step (copyReg .rcx .rdx) s216 = s219 from movStep _ _ _ p216.frame.live) rfl ⟨rfl,rfl⟩
  let s222 := shifted s219 .shr .rcx 1 (get s219 .rcx >>> 1) 3
  have p222 : At e s222 222 := p219.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w219 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p219 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s219 = s222 from shrStep _ .rcx 1 1 3 p219.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s225 := next (put s222 .r10 (addr (u64At m (a.view+0)))) 3
  have p225 : At e s225 225 := (p222.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr222 : get s222 .rdi = addr a.view :=
    (p222.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w222 := single (i := load .r10 (addr 0) 3) ha p222 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s222 = s225 from by
      rw [loadStep _ _ _ _ p222.frame.live, viewWord ha p222.frame ptr222 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s222 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr222,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s228 := maskResult s225
  have p228 : At e s228 228 := p225.mask
  have w225 := single (acs := []) (i := binReg .and .rcx .r10) ha p225 rfl (by decide)
    (show step (binReg .and .rcx .r10) s225 = s228 from maskStep _ p225.frame.live) rfl ⟨rfl,rfl⟩
  let s231 := retainResult s228
  have p231 : At e s231 231 := p228.retain
  have w228 := single (acs := []) (i := binReg .and .rdx .r10) ha p228 rfl (by decide)
    (show step (binReg .and .rdx .r10) s228 = s231 from retainStep _ p228.frame.live) rfl ⟨rfl,rfl⟩
  let s234 := addResult s231 .rdx (get s231 .rcx) 3
  have p234 : At e s234 234 := p231.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w231 := single (acs := []) (i := binReg .add .rdx .rcx) ha p231 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s231 = s234 from addStep _ _ _ p231.frame.live) rfl ⟨rfl,rfl⟩
  let s237 := next (put s234 .rcx (get s234 .rdx)) 3
  have p237 : At e s237 237 := (p234.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w234 := single (acs := []) (i := copyReg .rcx .rdx) ha p234 rfl (by decide)
    (show step (copyReg .rcx .rdx) s234 = s237 from movStep _ _ _ p234.frame.live) rfl ⟨rfl,rfl⟩
  let s241 := shifted s237 .shr .rcx 2 (get s237 .rcx >>> 2) 4
  have p241 : At e s241 241 := p237.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w237 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p237 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s237 = s241 from shrStep _ .rcx 2 2 4 p237.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s245 := next (put s241 .r10 (addr (u64At m (a.view+8)))) 4
  have p245 : At e s245 245 := (p241.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr241 : get s241 .rdi = addr a.view :=
    (p241.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w241 := single (i := load .r10 (addr 8) 4) ha p241 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s241 = s245 from by
      rw [loadStep _ _ _ _ p241.frame.live, viewWord ha p241.frame ptr241 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s241 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr241,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s248 := maskResult s245
  have p248 : At e s248 248 := p245.mask
  have w245 := single (acs := []) (i := binReg .and .rcx .r10) ha p245 rfl (by decide)
    (show step (binReg .and .rcx .r10) s245 = s248 from maskStep _ p245.frame.live) rfl ⟨rfl,rfl⟩
  let s251 := retainResult s248
  have p251 : At e s251 251 := p248.retain
  have w248 := single (acs := []) (i := binReg .and .rdx .r10) ha p248 rfl (by decide)
    (show step (binReg .and .rdx .r10) s248 = s251 from retainStep _ p248.frame.live) rfl ⟨rfl,rfl⟩
  let s254 := addResult s251 .rdx (get s251 .rcx) 3
  have p254 : At e s254 254 := p251.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w251 := single (acs := []) (i := binReg .add .rdx .rcx) ha p251 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s251 = s254 from addStep _ _ _ p251.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w216.append w219).append w222).append w225).append w228).append w231).append w234).append w237).append w241).append w245).append w248).append w251)
  refine ⟨s254,p254,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s219,s222,s225,s228,s231,s234,s237,s241,s245,s248,s251,s254,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s219,s222,s225,s228,s231,s234,s237,s241,s245,s248,s251,s254,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
