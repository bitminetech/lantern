import LanternProofs.X86_64.lantern_validator_room.Validators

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

def balancesTrace : List Nat := [24, 28, 32, 35, 39, 43, 46, 49, 52, 55, 59, 63, 66]

def balancesAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+24),8⟩, ⟨false,addr (a.view+40),8⟩, ⟨false,addr (a.view+32),8⟩]

theorem doBalances {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s24 : Cpu}
    (p24 : At e s24 24)
    (hi : get s24 .rax = test1 m a) :
    ∃ t, At e t 69 ∧
      get t .rax = test2 m a ∧
      Fragment a.preset e s24 t balancesTrace (balancesAccess a) := by
  let s28 := next (put s24 .rcx (addr (u64At m (a.view+24)))) 4
  have p28 : At e s28 28 := (p24.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr24 : get s24 .rdi = addr a.view :=
    (p24.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w24 := single (i := load .rcx (addr 24) 4) ha p24 rfl (by decide)
    (show step (load .rcx (addr 24) 4) s24 = s28 from by
      rw [loadStep _ _ _ _ p24.frame.live, viewWord ha p24.frame ptr24 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 24) 4) s24 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr24,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s32 := next (put s28 .rdx (addr (u64At m (a.view+40)))) 4
  have p32 : At e s32 32 := (p28.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr28 : get s28 .rdi = addr a.view :=
    (p28.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w28 := single (i := load .rdx (addr 40) 4) ha p28 rfl (by decide)
    (show step (load .rdx (addr 40) 4) s28 = s32 from by
      rw [loadStep _ _ _ _ p28.frame.live, viewWord ha p28.frame ptr28 40 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 40) 4) s28 = [⟨false,addr (a.view+40),8⟩] from by
      rw [viewRead,ptr28,← show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s35 := subResult s32 .rdx (get s32 .rcx) 3
  have p35 : At e s35 35 := p32.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w32 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p32 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s32 = s35 from subStep _ _ _ p32.frame.live) rfl ⟨rfl,rfl⟩
  let s39 := shifted s35 .shr .rdx 3 (get s35 .rdx >>> 3) 4
  have p39 : At e s39 39 := p35.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w35 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p35 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s35 = s39 from shrStep _ .rdx 3 3 4 p35.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s43 := next (put s39 .rcx (addr (u64At m (a.view+32)))) 4
  have p43 : At e s43 43 := (p39.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr39 : get s39 .rdi = addr a.view :=
    (p39.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w39 := single (i := load .rcx (addr 32) 4) ha p39 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s39 = s43 from by
      rw [loadStep _ _ _ _ p39.frame.live, viewWord ha p39.frame ptr39 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s39 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr39,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s46 := subResult s43 .rdx (get s43 .rcx) 3
  have p46 : At e s46 46 := p43.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w43 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p43 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s43 = s46 from subStep _ _ _ p43.frame.live) rfl ⟨rfl,rfl⟩
  let s49 := next (put s46 .rcx (get s46 .rax)) 3
  have p49 : At e s49 49 := (p46.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w46 := single (acs := []) (i := copyReg .rcx .rax) ha p46 rfl (by decide)
    (show step (copyReg .rcx .rax) s46 = s49 from movStep _ _ _ p46.frame.live) rfl ⟨rfl,rfl⟩
  let s52 := subResult s49 .rcx (get s49 .rdx) 3
  have p52 : At e s52 52 := p49.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w49 := single (acs := []) (i := binReg .sub .rcx .rdx) ha p49 rfl (by decide)
    (show step (binReg .sub .rcx .rdx) s49 = s52 from subStep _ _ _ p49.frame.live) rfl ⟨rfl,rfl⟩
  let s55 := uniteResult s52
  have p55 : At e s55 55 := p52.unite
  have w52 := single (acs := []) (i := binReg .or .rdx .rcx) ha p52 rfl (by decide)
    (show step (binReg .or .rdx .rcx) s52 = s55 from uniteStep _ p52.frame.live) rfl ⟨rfl,rfl⟩
  let s59 := shifted s55 .shr .rdx 63 (get s55 .rdx >>> 63) 4
  have p59 : At e s59 59 := p55.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w55 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p55 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s55 = s59 from shrStep _ .rdx 63 63 4 p55.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s63 := subResult s59 .rdx (1) 4
  have p63 : At e s63 63 := p59.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w59 := single (acs := []) (i := binImm .sub .rdx 1) ha p59 rfl (by decide)
    (show step (binImm .sub .rdx 1) s59 = s63 from subImmStep _ _ _ p59.frame.live) rfl ⟨rfl,rfl⟩
  let s66 := maskResult s63
  have p66 : At e s66 66 := p63.mask
  have w63 := single (acs := []) (i := binReg .and .rcx .rdx) ha p63 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s63 = s66 from maskStep _ p63.frame.live) rfl ⟨rfl,rfl⟩
  let s69 := subResult s66 .rax (get s66 .rcx) 3
  have p69 : At e s69 69 := p66.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w66 := single (acs := []) (i := binReg .sub .rax .rcx) ha p66 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s66 = s69 from subStep _ _ _ p66.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w24.append w28).append w32).append w35).append w39).append w43).append w46).append w49).append w52).append w55).append w59).append w63).append w66)
  refine ⟨s69,p69,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,s28,s32,s35,s39,s43,s46,s49,s52,s55,s59,s63,s66,s69,hi,test2,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.X86_64.lantern_validator_room
