import LanternProofs.X86_64.lantern_payload_vote.Group1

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

def count1Trace : List Nat := [155, 158, 162, 166, 169, 172, 175, 178, 182, 186, 189, 192, 195]

def count1Access (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩]

theorem doCount1 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s155 : Cpu}
    (p155 : At e s155 155)
    (hb : get s155 .rdx = nibbles (matching m a 1))
    (hi : get s155 .rax = accumulate m a 1) :
    ∃ t, At e t 198 ∧
      get t .rax = accumulate m a 2 ∧
      Fragment a.preset e s155 t count1Trace (count1Access a) := by
  let s158 := next (put s155 .rcx (get s155 .rdx)) 3
  have p158 : At e s158 158 := (p155.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w155 := single (acs := []) (i := copyReg .rcx .rdx) ha p155 rfl (by decide)
    (show step (copyReg .rcx .rdx) s155 = s158 from movStep _ _ _ p155.frame.live) rfl ⟨rfl,rfl⟩
  let s162 := shifted s158 .shr .rcx 4 (get s158 .rcx >>> 4) 4
  have p162 : At e s162 162 := p158.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w158 := single (acs := []) (i := fixed .shr .rcx 4 4) ha p158 rfl (by decide)
    (show step (fixed .shr .rcx 4 4) s158 = s162 from shrStep _ .rcx 4 4 4 p158.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s166 := next (put s162 .r10 (addr (u64At m (a.view+16)))) 4
  have p166 : At e s166 166 := (p162.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr162 : get s162 .rdi = addr a.view :=
    (p162.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w162 := single (i := load .r10 (addr 16) 4) ha p162 rfl (by decide)
    (show step (load .r10 (addr 16) 4) s162 = s166 from by
      rw [loadStep _ _ _ _ p162.frame.live, viewWord ha p162.frame ptr162 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 16) 4) s162 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr162,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s169 := maskResult s166
  have p169 : At e s169 169 := p166.mask
  have w166 := single (acs := []) (i := binReg .and .rcx .r10) ha p166 rfl (by decide)
    (show step (binReg .and .rcx .r10) s166 = s169 from maskStep _ p166.frame.live) rfl ⟨rfl,rfl⟩
  let s172 := retainResult s169
  have p172 : At e s172 172 := p169.retain
  have w169 := single (acs := []) (i := binReg .and .rdx .r10) ha p169 rfl (by decide)
    (show step (binReg .and .rdx .r10) s169 = s172 from retainStep _ p169.frame.live) rfl ⟨rfl,rfl⟩
  let s175 := addResult s172 .rdx (get s172 .rcx) 3
  have p175 : At e s175 175 := p172.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w172 := single (acs := []) (i := binReg .add .rdx .rcx) ha p172 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s172 = s175 from addStep _ _ _ p172.frame.live) rfl ⟨rfl,rfl⟩
  let s178 := next (put s175 .rcx (get s175 .rdx)) 3
  have p178 : At e s178 178 := (p175.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w175 := single (acs := []) (i := copyReg .rcx .rdx) ha p175 rfl (by decide)
    (show step (copyReg .rcx .rdx) s175 = s178 from movStep _ _ _ p175.frame.live) rfl ⟨rfl,rfl⟩
  let s182 := shifted s178 .shr .rcx 8 (get s178 .rcx >>> 8) 4
  have p182 : At e s182 182 := p178.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w178 := single (acs := []) (i := fixed .shr .rcx 8 4) ha p178 rfl (by decide)
    (show step (fixed .shr .rcx 8 4) s178 = s182 from shrStep _ .rcx 8 8 4 p178.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s186 := next (put s182 .r10 (addr (u64At m (a.view+24)))) 4
  have p186 : At e s186 186 := (p182.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr182 : get s182 .rdi = addr a.view :=
    (p182.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w182 := single (i := load .r10 (addr 24) 4) ha p182 rfl (by decide)
    (show step (load .r10 (addr 24) 4) s182 = s186 from by
      rw [loadStep _ _ _ _ p182.frame.live, viewWord ha p182.frame ptr182 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 24) 4) s182 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr182,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s189 := maskResult s186
  have p189 : At e s189 189 := p186.mask
  have w186 := single (acs := []) (i := binReg .and .rcx .r10) ha p186 rfl (by decide)
    (show step (binReg .and .rcx .r10) s186 = s189 from maskStep _ p186.frame.live) rfl ⟨rfl,rfl⟩
  let s192 := retainResult s189
  have p192 : At e s192 192 := p189.retain
  have w189 := single (acs := []) (i := binReg .and .rdx .r10) ha p189 rfl (by decide)
    (show step (binReg .and .rdx .r10) s189 = s192 from retainStep _ p189.frame.live) rfl ⟨rfl,rfl⟩
  let s195 := addResult s192 .rdx (get s192 .rcx) 3
  have p195 : At e s195 195 := p192.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w192 := single (acs := []) (i := binReg .add .rdx .rcx) ha p192 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s192 = s195 from addStep _ _ _ p192.frame.live) rfl ⟨rfl,rfl⟩
  let s198 := addResult s195 .rax (get s195 .rdx) 3
  have p198 : At e s198 198 := p195.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w195 := single (acs := []) (i := binReg .add .rax .rdx) ha p195 rfl (by decide)
    (show step (binReg .add .rax .rdx) s195 = s198 from addStep _ _ _ p195.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w155.append w158).append w162).append w166).append w169).append w172).append w175).append w178).append w182).append w186).append w189).append w192).append w195)
  refine ⟨s198,p198,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s158,s162,s166,s169,s172,s175,s178,s182,s186,s189,s192,s195,s198,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
