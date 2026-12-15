import LanternProofs.X86_64.lantern_validator_room.Balances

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

def previousTrace : List Nat := [69, 73, 77, 80, 84, 87, 90, 93, 96, 100, 104, 107]

def previousAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+48),8⟩, ⟨false,addr (a.view+64),8⟩, ⟨false,addr (a.view+56),8⟩]

theorem doPrevious {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s69 : Cpu}
    (p69 : At e s69 69)
    (hi : get s69 .rax = test2 m a) :
    ∃ t, At e t 110 ∧
      get t .rax = test3 m a ∧
      Fragment a.preset e s69 t previousTrace (previousAccess a) := by
  let s73 := next (put s69 .rcx (addr (u64At m (a.view+48)))) 4
  have p73 : At e s73 73 := (p69.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr69 : get s69 .rdi = addr a.view :=
    (p69.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w69 := single (i := load .rcx (addr 48) 4) ha p69 rfl (by decide)
    (show step (load .rcx (addr 48) 4) s69 = s73 from by
      rw [loadStep _ _ _ _ p69.frame.live, viewWord ha p69.frame ptr69 48 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 48) 4) s69 = [⟨false,addr (a.view+48),8⟩] from by
      rw [viewRead,ptr69,← show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s77 := next (put s73 .rdx (addr (u64At m (a.view+64)))) 4
  have p77 : At e s77 77 := (p73.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr73 : get s73 .rdi = addr a.view :=
    (p73.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w73 := single (i := load .rdx (addr 64) 4) ha p73 rfl (by decide)
    (show step (load .rdx (addr 64) 4) s73 = s77 from by
      rw [loadStep _ _ _ _ p73.frame.live, viewWord ha p73.frame ptr73 64 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 64) 4) s73 = [⟨false,addr (a.view+64),8⟩] from by
      rw [viewRead,ptr73,← show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s80 := subResult s77 .rdx (get s77 .rcx) 3
  have p80 : At e s80 80 := p77.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w77 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p77 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s77 = s80 from subStep _ _ _ p77.frame.live) rfl ⟨rfl,rfl⟩
  let s84 := next (put s80 .rcx (addr (u64At m (a.view+56)))) 4
  have p84 : At e s84 84 := (p80.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr80 : get s80 .rdi = addr a.view :=
    (p80.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w80 := single (i := load .rcx (addr 56) 4) ha p80 rfl (by decide)
    (show step (load .rcx (addr 56) 4) s80 = s84 from by
      rw [loadStep _ _ _ _ p80.frame.live, viewWord ha p80.frame ptr80 56 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 56) 4) s80 = [⟨false,addr (a.view+56),8⟩] from by
      rw [viewRead,ptr80,← show addr (a.view+56) = addr a.view + addr 56 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s87 := subResult s84 .rdx (get s84 .rcx) 3
  have p87 : At e s87 87 := p84.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w84 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p84 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s84 = s87 from subStep _ _ _ p84.frame.live) rfl ⟨rfl,rfl⟩
  let s90 := next (put s87 .rcx (get s87 .rax)) 3
  have p90 : At e s90 90 := (p87.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w87 := single (acs := []) (i := copyReg .rcx .rax) ha p87 rfl (by decide)
    (show step (copyReg .rcx .rax) s87 = s90 from movStep _ _ _ p87.frame.live) rfl ⟨rfl,rfl⟩
  let s93 := subResult s90 .rcx (get s90 .rdx) 3
  have p93 : At e s93 93 := p90.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w90 := single (acs := []) (i := binReg .sub .rcx .rdx) ha p90 rfl (by decide)
    (show step (binReg .sub .rcx .rdx) s90 = s93 from subStep _ _ _ p90.frame.live) rfl ⟨rfl,rfl⟩
  let s96 := uniteResult s93
  have p96 : At e s96 96 := p93.unite
  have w93 := single (acs := []) (i := binReg .or .rdx .rcx) ha p93 rfl (by decide)
    (show step (binReg .or .rdx .rcx) s93 = s96 from uniteStep _ p93.frame.live) rfl ⟨rfl,rfl⟩
  let s100 := shifted s96 .shr .rdx 63 (get s96 .rdx >>> 63) 4
  have p100 : At e s100 100 := p96.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w96 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p96 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s96 = s100 from shrStep _ .rdx 63 63 4 p96.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s104 := subResult s100 .rdx (1) 4
  have p104 : At e s104 104 := p100.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w100 := single (acs := []) (i := binImm .sub .rdx 1) ha p100 rfl (by decide)
    (show step (binImm .sub .rdx 1) s100 = s104 from subImmStep _ _ _ p100.frame.live) rfl ⟨rfl,rfl⟩
  let s107 := maskResult s104
  have p107 : At e s107 107 := p104.mask
  have w104 := single (acs := []) (i := binReg .and .rcx .rdx) ha p104 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s104 = s107 from maskStep _ p104.frame.live) rfl ⟨rfl,rfl⟩
  let s110 := subResult s107 .rax (get s107 .rcx) 3
  have p110 : At e s110 110 := p107.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w107 := single (acs := []) (i := binReg .sub .rax .rcx) ha p107 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s107 = s110 from subStep _ _ _ p107.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w69.append w73).append w77).append w80).append w84).append w87).append w90).append w93).append w96).append w100).append w104).append w107)
  refine ⟨s110,p110,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,s73,s77,s80,s84,s87,s90,s93,s96,s100,s104,s107,s110,hi,test3,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.X86_64.lantern_validator_room
