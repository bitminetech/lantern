import LanternProofs.X86_64.lantern_payload_vote.Group2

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

def count2Trace : List Nat := [254, 257, 261, 265, 268, 271, 274, 277, 281, 285, 288, 291, 294]

def count2Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount2 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s254 : Cpu}
    (p254 : At e s254 254)
    (hb : get s254 .rdx = nibbles (matching m a 2))
    (hi : get s254 .rax = accumulate m a 2) :
    ∃ t, At e t 297 ∧
      get t .rax = accumulate m a 3 ∧
      Fragment a.preset e s254 t count2Trace (count2Access a) := by
  let s257 := next (put s254 .rcx (get s254 .rdx)) 3
  have p257 : At e s257 257 := (p254.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w254 := single (acs := []) (i := copyReg .rcx .rdx) ha p254 rfl (by decide)
    (show step (copyReg .rcx .rdx) s254 = s257 from movStep _ _ _ p254.frame.live) rfl ⟨rfl,rfl⟩
  let s261 := shifted s257 .shr .rcx 4 (get s257 .rcx >>> 4) 4
  have p261 : At e s261 261 := p257.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w257 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p257 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s257 = s261 from shrStep _ .rcx 4 4 4 p257.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s265 := next (put s261 .r10 (addr (u64At m (a.view+16)))) 4
  have p265 : At e s265 265 := (p261.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr261 : get s261 .rdi = addr a.view :=
    (p261.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w261 := single (i := load .r10 (addr 16) 4) ha p261 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s261 = s265 from by
      rw [loadStep _ _ _ _ p261.frame.live, viewWord ha p261.frame ptr261 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s261 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr261,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s268 := maskResult s265
  have p268 : At e s268 268 := p265.mask
  have w265 := single (acs := []) (i := binReg .and .rcx .r10) ha p265 rfl (by decide)
    (show step (binReg .and .rcx .r10) s265 = s268 from maskStep _ p265.frame.live) rfl ⟨rfl,rfl⟩
  let s271 := retainResult s268
  have p271 : At e s271 271 := p268.retain
  have w268 := single (acs := []) (i := binReg .and .rdx .r10) ha p268 rfl (by decide)
    (show step (binReg .and .rdx .r10) s268 = s271 from retainStep _ p268.frame.live) rfl ⟨rfl,rfl⟩
  let s274 := addResult s271 .rdx (get s271 .rcx) 3
  have p274 : At e s274 274 := p271.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w271 := single (acs := []) (i := binReg .add .rdx .rcx) ha p271 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s271 = s274 from addStep _ _ _ p271.frame.live) rfl ⟨rfl,rfl⟩
  let s277 := next (put s274 .rcx (get s274 .rdx)) 3
  have p277 : At e s277 277 := (p274.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w274 := single (acs := []) (i := copyReg .rcx .rdx) ha p274 rfl (by decide)
    (show step (copyReg .rcx .rdx) s274 = s277 from movStep _ _ _ p274.frame.live) rfl ⟨rfl,rfl⟩
  let s281 := shifted s277 .shr .rcx 8 (get s277 .rcx >>> 8) 4
  have p281 : At e s281 281 := p277.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w277 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p277 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s277 = s281 from shrStep _ .rcx 8 8 4 p277.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s285 := next (put s281 .r10 (addr (u64At m (a.view+24)))) 4
  have p285 : At e s285 285 := (p281.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr281 : get s281 .rdi = addr a.view :=
    (p281.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w281 := single (i := load .r10 (addr 24) 4) ha p281 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s281 = s285 from by
      rw [loadStep _ _ _ _ p281.frame.live, viewWord ha p281.frame ptr281 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s281 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr281,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s288 := maskResult s285
  have p288 : At e s288 288 := p285.mask
  have w285 := single (acs := []) (i := binReg .and .rcx .r10) ha p285 rfl (by decide)
    (show step (binReg .and .rcx .r10) s285 = s288 from maskStep _ p285.frame.live) rfl ⟨rfl,rfl⟩
  let s291 := retainResult s288
  have p291 : At e s291 291 := p288.retain
  have w288 := single (acs := []) (i := binReg .and .rdx .r10) ha p288 rfl (by decide)
    (show step (binReg .and .rdx .r10) s288 = s291 from retainStep _ p288.frame.live) rfl ⟨rfl,rfl⟩
  let s294 := addResult s291 .rdx (get s291 .rcx) 3
  have p294 : At e s294 294 := p291.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w291 := single (acs := []) (i := binReg .add .rdx .rcx) ha p291 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s291 = s294 from addStep _ _ _ p291.frame.live) rfl ⟨rfl,rfl⟩
  let s297 := addResult s294 .rax (get s294 .rdx) 3
  have p297 : At e s297 297 := p294.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w294 := single (acs := []) (i := binReg .add .rax .rdx) ha p294 rfl (by decide)
    (show step (binReg .add .rax .rdx) s294 = s297 from addStep _ _ _ p294.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w254.append w257).append w261).append w265).append w268).append w271).append w274).append w277).append w281).append w285).append w288).append w291).append w294)
  refine ⟨s297,p297,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s257,s261,s265,s268,s271,s274,s277,s281,s285,s288,s291,s294,s297,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
