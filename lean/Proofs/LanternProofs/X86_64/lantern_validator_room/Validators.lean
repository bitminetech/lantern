import LanternProofs.X86_64.lantern_validator_room.Steps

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

def validatorsTrace : List Nat := [0, 3, 7, 10, 14, 18, 21]

def validatorsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doValidators {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 24 ∧
      get t .rax = test1 m a ∧
      Fragment a.preset e e.cpu t validatorsTrace (validatorsAccess a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put s0 .rcx (addr (u64At m (a.view+0)))) 3
  have p3 : At e s3 3 := (p0.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr0 : get s0 .rdi = addr a.view :=
    (p0.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w0 := single (i := load .rcx (addr 0) 3) ha p0 rfl (by decide)
    (show step (load .rcx (addr 0) 3) s0 = s3 from by
      rw [loadStep _ _ _ _ p0.frame.live, viewWord ha p0.frame ptr0 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 0) 3) s0 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr0,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s7 := next (put s3 .rdx (addr (u64At m (a.view+16)))) 4
  have p7 : At e s7 7 := (p3.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr3 : get s3 .rdi = addr a.view :=
    (p3.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w3 := single (i := load .rdx (addr 16) 4) ha p3 rfl (by decide)
    (show step (load .rdx (addr 16) 4) s3 = s7 from by
      rw [loadStep _ _ _ _ p3.frame.live, viewWord ha p3.frame ptr3 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 16) 4) s3 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr3,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s10 := subResult s7 .rdx (get s7 .rcx) 3
  have p10 : At e s10 10 := p7.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w7 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p7 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s7 = s10 from subStep _ _ _ p7.frame.live) rfl ⟨rfl,rfl⟩
  let s14 := shifted s10 .shr .rdx 7 (get s10 .rdx >>> 7) 4
  have p14 : At e s14 14 := p10.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 7 _ 4
  have w10 := single (acs := []) (i := fixed .shr .rdx 7 4) ha p10 rfl (by decide)
    (show step (fixed .shr .rdx 7 4) s10 = s14 from shrStep _ .rdx 7 7 4 p10.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s18 := next (put s14 .rcx (addr (u64At m (a.view+8)))) 4
  have p18 : At e s18 18 := (p14.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr14 : get s14 .rdi = addr a.view :=
    (p14.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w14 := single (i := load .rcx (addr 8) 4) ha p14 rfl (by decide)
    (show step (load .rcx (addr 8) 4) s14 = s18 from by
      rw [loadStep _ _ _ _ p14.frame.live, viewWord ha p14.frame ptr14 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 8) 4) s14 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr14,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s21 := subResult s18 .rdx (get s18 .rcx) 3
  have p21 : At e s21 21 := p18.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w18 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p18 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s18 = s21 from subStep _ _ _ p18.frame.live) rfl ⟨rfl,rfl⟩
  let s24 := next (put s21 .rax (get s21 .rdx)) 3
  have p24 : At e s24 24 := (p21.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w21 := single (acs := []) (i := copyReg .rax .rdx) ha p21 rfl (by decide)
    (show step (copyReg .rax .rdx) s21 = s24 from movStep _ _ _ p21.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((w0.append w3).append w7).append w10).append w14).append w18).append w21)
  refine ⟨s24,p24,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,s3,s7,s10,s14,s18,s21,s24,test1,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.X86_64.lantern_validator_room
