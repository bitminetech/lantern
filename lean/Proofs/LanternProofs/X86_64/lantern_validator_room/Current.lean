import LanternProofs.X86_64.lantern_validator_room.Previous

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

def currentTrace : List Nat := [110, 114, 118, 121, 125, 128, 131, 134, 137, 141, 145, 148]

def currentAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+72),8⟩, ⟨false,addr (a.view+88),8⟩, ⟨false,addr (a.view+80),8⟩]

theorem doCurrent {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s110 : Cpu}
    (p110 : At e s110 110)
    (hi : get s110 .rax = test3 m a) :
    ∃ t, At e t 151 ∧
      get t .rax = test4 m a ∧
      Fragment a.preset e s110 t currentTrace (currentAccess a) := by
  let s114 := next (put s110 .rcx (addr (u64At m (a.view+72)))) 4
  have p114 : At e s114 114 := (p110.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr110 : get s110 .rdi = addr a.view :=
    (p110.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w110 := single (i := load .rcx (addr 72) 4) ha p110 rfl (by decide)
    (show step (load .rcx (addr 72) 4) s110 = s114 from by
      rw [loadStep _ _ _ _ p110.frame.live, viewWord ha p110.frame ptr110 72 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 72) 4) s110 = [⟨false,addr (a.view+72),8⟩] from by
      rw [viewRead,ptr110,← show addr (a.view+72) = addr a.view + addr 72 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s118 := next (put s114 .rdx (addr (u64At m (a.view+88)))) 4
  have p118 : At e s118 118 := (p114.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr114 : get s114 .rdi = addr a.view :=
    (p114.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w114 := single (i := load .rdx (addr 88) 4) ha p114 rfl (by decide)
    (show step (load .rdx (addr 88) 4) s114 = s118 from by
      rw [loadStep _ _ _ _ p114.frame.live, viewWord ha p114.frame ptr114 88 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 88) 4) s114 = [⟨false,addr (a.view+88),8⟩] from by
      rw [viewRead,ptr114,← show addr (a.view+88) = addr a.view + addr 88 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s121 := subResult s118 .rdx (get s118 .rcx) 3
  have p121 : At e s121 121 := p118.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w118 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p118 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s118 = s121 from subStep _ _ _ p118.frame.live) rfl ⟨rfl,rfl⟩
  let s125 := next (put s121 .rcx (addr (u64At m (a.view+80)))) 4
  have p125 : At e s125 125 := (p121.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr121 : get s121 .rdi = addr a.view :=
    (p121.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w121 := single (i := load .rcx (addr 80) 4) ha p121 rfl (by decide)
    (show step (load .rcx (addr 80) 4) s121 = s125 from by
      rw [loadStep _ _ _ _ p121.frame.live, viewWord ha p121.frame ptr121 80 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 80) 4) s121 = [⟨false,addr (a.view+80),8⟩] from by
      rw [viewRead,ptr121,← show addr (a.view+80) = addr a.view + addr 80 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s128 := subResult s125 .rdx (get s125 .rcx) 3
  have p128 : At e s128 128 := p125.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w125 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p125 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s125 = s128 from subStep _ _ _ p125.frame.live) rfl ⟨rfl,rfl⟩
  let s131 := next (put s128 .rcx (get s128 .rax)) 3
  have p131 : At e s131 131 := (p128.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w128 := single (acs := []) (i := copyReg .rcx .rax) ha p128 rfl (by decide)
    (show step (copyReg .rcx .rax) s128 = s131 from movStep _ _ _ p128.frame.live) rfl ⟨rfl,rfl⟩
  let s134 := subResult s131 .rcx (get s131 .rdx) 3
  have p134 : At e s134 134 := p131.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w131 := single (acs := []) (i := binReg .sub .rcx .rdx) ha p131 rfl (by decide)
    (show step (binReg .sub .rcx .rdx) s131 = s134 from subStep _ _ _ p131.frame.live) rfl ⟨rfl,rfl⟩
  let s137 := uniteResult s134
  have p137 : At e s137 137 := p134.unite
  have w134 := single (acs := []) (i := binReg .or .rdx .rcx) ha p134 rfl (by decide)
    (show step (binReg .or .rdx .rcx) s134 = s137 from uniteStep _ p134.frame.live) rfl ⟨rfl,rfl⟩
  let s141 := shifted s137 .shr .rdx 63 (get s137 .rdx >>> 63) 4
  have p141 : At e s141 141 := p137.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w137 := single (acs := []) (i := fixed .shr .rdx 63 4) ha p137 rfl (by decide)
    (show step (fixed .shr .rdx 63 4) s137 = s141 from shrStep _ .rdx 63 63 4 p137.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s145 := subResult s141 .rdx (1) 4
  have p145 : At e s145 145 := p141.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w141 := single (acs := []) (i := binImm .sub .rdx 1) ha p141 rfl (by decide)
    (show step (binImm .sub .rdx 1) s141 = s145 from subImmStep _ _ _ p141.frame.live) rfl ⟨rfl,rfl⟩
  let s148 := maskResult s145
  have p148 : At e s148 148 := p145.mask
  have w145 := single (acs := []) (i := binReg .and .rcx .rdx) ha p145 rfl (by decide)
    (show step (binReg .and .rcx .rdx) s145 = s148 from maskStep _ p145.frame.live) rfl ⟨rfl,rfl⟩
  let s151 := subResult s148 .rax (get s148 .rcx) 3
  have p151 : At e s151 151 := p148.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w148 := single (acs := []) (i := binReg .sub .rax .rcx) ha p148 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s148 = s151 from subStep _ _ _ p148.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w110.append w114).append w118).append w121).append w125).append w128).append w131).append w134).append w137).append w141).append w145).append w148)
  refine ⟨s151,p151,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,s114,s118,s121,s125,s128,s131,s134,s137,s141,s145,s148,s151,hi,test4,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.X86_64.lantern_validator_room
