import LanternProofs.X86_64.lantern_validator_room.Current

namespace Lantern.Proofs.X86_64.lantern_validator_room

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ValidatorRoom

set_option maxHeartbeats 4000000

def inactivityTrace : List Nat := [151, 155, 159, 162, 166, 170, 173, 176, 179, 182, 186, 190, 193]

def inactivityAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+96),8⟩, ⟨false,addr (a.view+112),8⟩, ⟨false,addr (a.view+104),8⟩]

theorem doInactivity {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s151 : Cpu}
    (p151 : At e s151 151)
    (hi : get s151 .rax = test4 m a) :
    ∃ t, At e t 196 ∧
      get t .rax = addr (Lantern.Reference.ValidatorRoom.ref m a) ∧
      Fragment a.preset e s151 t inactivityTrace (inactivityAccess a) := by
  let s155 := next (put s151 .rcx (addr (u64At m (a.view+96)))) 4
  have p155 : At e s155 155 := (p151.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr151 : get s151 .rdi = addr a.view :=
    (p151.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w151 := single (i := load .rcx (addr 96) 4) ha p151 rfl (by decide)
    (show step (load .rcx (addr 96) 4) s151 = s155 from by
      rw [loadStep _ _ _ _ p151.frame.live, viewWord ha p151.frame ptr151 96 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 96) 4) s151 = [⟨false,addr (a.view+96),8⟩] from by
      rw [viewRead,ptr151,← show addr (a.view+96) = addr a.view + addr 96 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s159 := next (put s155 .rdx (addr (u64At m (a.view+112)))) 4
  have p159 : At e s159 159 := (p155.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr155 : get s155 .rdi = addr a.view :=
    (p155.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w155 := single (i := load .rdx (addr 112) 4) ha p155 rfl (by decide)
    (show step (load .rdx (addr 112) 4) s155 = s159 from by
      rw [loadStep _ _ _ _ p155.frame.live, viewWord ha p155.frame ptr155 112 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 112) 4) s155 = [⟨false,addr (a.view+112),8⟩] from by
      rw [viewRead,ptr155,← show addr (a.view+112) = addr a.view + addr 112 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s162 := subResult s159 .rdx (get s159 .rcx) 3
  have p162 : At e s162 162 := p159.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w159 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p159 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s159 = s162 from subStep _ _ _ p159.frame.live) rfl ⟨rfl,rfl⟩
  let s166 := shifted s162 .shr .rdx 3 (get s162 .rdx >>> 3) 4
  have p166 : At e s166 166 := p162.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w162 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p162 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s162 = s166 from shrStep _ .rdx 3 3 4 p162.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s170 := next (put s166 .rcx (addr (u64At m (a.view+104)))) 4
  have p170 : At e s170 170 := (p166.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr166 : get s166 .rdi = addr a.view :=
    (p166.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w166 := single (i := load .rcx (addr 104) 4) ha p166 rfl (by decide)
    (show step (load .rcx (addr 104) 4) s166 = s170 from by
      rw [loadStep _ _ _ _ p166.frame.live, viewWord ha p166.frame ptr166 104 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 104) 4) s166 = [⟨false,addr (a.view+104),8⟩] from by
      rw [viewRead,ptr166,← show addr (a.view+104) = addr a.view + addr 104 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s173 := subResult s170 .rdx (get s170 .rcx) 3
  have p173 : At e s173 173 := p170.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w170 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p170 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s170 = s173 from subStep _ _ _ p170.frame.live) rfl ⟨rfl,rfl⟩
  let s176 := next (put s173 .rcx (get s173 .rax)) 3
  have p176 : At e s176 176 := (p173.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w173 := single (acs := []) (i := copyReg .rcx .rax) ha p173 rfl (by decide)
    (show step (copyReg .rcx .rax) s173 = s176 from movStep _ _ _ p173.frame.live) rfl ⟨rfl,rfl⟩
  let s179 := subResult s176 .rcx (get s176 .rdx) 3
  have p179 : At e s179 179 := p176.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w176 := single (acs := []) (i := binReg .sub .rcx .rdx) ha p176 rfl (by decide)
    (show step (binReg .sub .rcx .rdx) s176 = s179 from subStep _ _ _ p176.frame.live) rfl ⟨rfl,rfl⟩
  let s182 := uniteResult s179
  have p182 : At e s182 182 := p179.unite
  have w179 := single (acs := []) (i := binReg .or .rdx .rcx) ha p179 rfl (by decide)
    (show step (binReg .or .rdx .rcx) s179 = s182 from uniteStep _ p179.frame.live) rfl ⟨rfl,rfl⟩
  let s186 := shifted s182 .shr .rdx 63 (get s182 .rdx >>> 63) 4
  have p186 : At e s186 186 := p182.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w182 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p182 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s182 = s186 from shrStep _ .rdx 63 63 4 p182.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s190 := subResult s186 .rdx (1) 4
  have p190 : At e s190 190 := p186.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w186 := single (acs := []) (i := binImm .sub .rdx 1) ha p186 rfl (by decide)
    (show step (binImm .sub .rdx 1) s186 = s190 from subImmStep _ _ _ p186.frame.live) rfl ⟨rfl,rfl⟩
  let s193 := maskResult s190
  have p193 : At e s193 193 := p190.mask
  have w190 := single (acs := []) (i := binReg .and .rcx .rdx) ha p190 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s190 = s193 from maskStep _ p190.frame.live) rfl ⟨rfl,rfl⟩
  let s196 := subResult s193 .rax (get s193 .rcx) 3
  have p196 : At e s196 196 := p193.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w193 := single (acs := []) (i := binReg .sub .rax .rcx) ha p193 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s193 = s196 from subStep _ _ _ p193.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w151.append w155).append w159).append w162).append w166).append w170).append w173).append w176).append w179).append w182).append w186).append w190).append w193)
  refine ⟨s196,p196,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,s155,s159,s162,s166,s170,s173,s176,s179,s182,s186,s190,s193,s196,hi,test5,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.X86_64.lantern_validator_room
