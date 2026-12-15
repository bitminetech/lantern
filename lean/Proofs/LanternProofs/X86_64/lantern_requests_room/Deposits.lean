import LanternProofs.X86_64.lantern_requests_room.Steps

namespace Lantern.Proofs.X86_64.lantern_requests_room

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom

set_option maxHeartbeats 4000000

def depositsTrace : List Nat := [0, 5, 8, 12, 15, 19, 23, 27, 30, 34, 37, 41, 44, 47, 50, 53, 57, 60]

def depositsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+8),8⟩, ⟨false,addr (a.view+80),8⟩, ⟨false,addr (a.view+96),8⟩, ⟨false,addr (a.view+104),8⟩]

theorem doDeposits {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 63 ∧
      get t .rax = test1 m a ∧
      Fragment a.preset e e.cpu t depositsTrace (depositsAccess a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s5 := next (put s0 .rax (0)) 5
  have p5 : At e s5 5 := (p0.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w0 := single (acs := []) (i := literal .rax 0 5) ha p0 rfl (by decide)
    (show step (literal .rax 0 5) s0 = s5 from literalStep _ _ _ _ p0.frame.live) rfl ⟨rfl,rfl⟩
  let s8 := next (put s5 .rcx (addr (u64At m (a.view+0)))) 3
  have p8 : At e s8 8 := (p5.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr5 : get s5 .rdi = addr a.view :=
    (p5.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w5 := single (i := load .rcx (addr 0) 3) ha p5 rfl (by decide)
    (show step (load .rcx (addr 0) 3) s5 = s8 from by
      rw [loadStep _ _ _ _ p5.frame.live, viewWord ha p5.frame ptr5 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 0) 3) s5 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr5,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s12 := next (put s8 .rdx (addr (u64At m (a.view+16)))) 4
  have p12 : At e s12 12 := (p8.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr8 : get s8 .rdi = addr a.view :=
    (p8.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w8 := single (i := load .rdx (addr 16) 4) ha p8 rfl (by decide)
    (show step (load .rdx (addr 16) 4) s8 = s12 from by
      rw [loadStep _ _ _ _ p8.frame.live, viewWord ha p8.frame ptr8 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 16) 4) s8 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr8,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s15 := subResult s12 .rdx (get s12 .rcx) 3
  have p15 : At e s15 15 := p12.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w12 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p12 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s12 = s15 from subStep _ _ _ p12.frame.live) rfl ⟨rfl,rfl⟩
  let s19 := shifted s15 .shr .rdx 3 (get s15 .rdx >>> 3) 4
  have p19 : At e s19 19 := p15.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w15 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p15 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s15 = s19 from shrStep _ .rdx 3 3 4 p15.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s23 := next (put s19 .r8 (addr (u64At m (a.view+8)))) 4
  have p23 : At e s23 23 := (p19.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr19 : get s19 .rdi = addr a.view :=
    (p19.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w19 := single (i := load .r8 (addr 8) 4) ha p19 rfl (by decide)
    (show step (load .r8 (addr 8) 4) s19 = s23 from by
      rw [loadStep _ _ _ _ p19.frame.live, viewWord ha p19.frame ptr19 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 8) 4) s19 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr19,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s27 := next (put s23 .rcx (addr (u64At m (a.view+80)))) 4
  have p27 : At e s27 27 := (p23.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr23 : get s23 .rdi = addr a.view :=
    (p23.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w23 := single (i := load .rcx (addr 80) 4) ha p23 rfl (by decide)
    (show step (load .rcx (addr 80) 4) s23 = s27 from by
      rw [loadStep _ _ _ _ p23.frame.live, viewWord ha p23.frame ptr23 80 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 80) 4) s23 = [⟨false,addr (a.view+80),8⟩] from by
      rw [viewRead,ptr23,← show addr (a.view+80) = addr a.view + addr 80 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s30 := addResult s27 .r8 (get s27 .rcx) 3
  have p30 : At e s30 30 := p27.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w27 := single (acs := []) (i := binReg .add .r8 .rcx) ha p27 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s27 = s30 from addStep _ _ _ p27.frame.live) rfl ⟨rfl,rfl⟩
  let s34 := next (put s30 .rcx (addr (u64At m (a.view+96)))) 4
  have p34 : At e s34 34 := (p30.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr30 : get s30 .rdi = addr a.view :=
    (p30.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w30 := single (i := load .rcx (addr 96) 4) ha p30 rfl (by decide)
    (show step (load .rcx (addr 96) 4) s30 = s34 from by
      rw [loadStep _ _ _ _ p30.frame.live, viewWord ha p30.frame ptr30 96 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 96) 4) s30 = [⟨false,addr (a.view+96),8⟩] from by
      rw [viewRead,ptr30,← show addr (a.view+96) = addr a.view + addr 96 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s37 := addResult s34 .r8 (get s34 .rcx) 3
  have p37 : At e s37 37 := p34.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w34 := single (acs := []) (i := binReg .add .r8 .rcx) ha p34 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s34 = s37 from addStep _ _ _ p34.frame.live) rfl ⟨rfl,rfl⟩
  let s41 := next (put s37 .rcx (addr (u64At m (a.view+104)))) 4
  have p41 : At e s41 41 := (p37.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr37 : get s37 .rdi = addr a.view :=
    (p37.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w37 := single (i := load .rcx (addr 104) 4) ha p37 rfl (by decide)
    (show step (load .rcx (addr 104) 4) s37 = s41 from by
      rw [loadStep _ _ _ _ p37.frame.live, viewWord ha p37.frame ptr37 104 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 104) 4) s37 = [⟨false,addr (a.view+104),8⟩] from by
      rw [viewRead,ptr37,← show addr (a.view+104) = addr a.view + addr 104 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s44 := addResult s41 .r8 (get s41 .rcx) 3
  have p44 : At e s44 44 := p41.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w41 := single (acs := []) (i := binReg .add .r8 .rcx) ha p41 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s41 = s44 from addStep _ _ _ p41.frame.live) rfl ⟨rfl,rfl⟩
  let s47 := next (put s44 .rcx (get s44 .r8)) 3
  have p47 : At e s47 47 := (p44.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w44 := single (acs := []) (i := copyReg .rcx .r8) ha p44 rfl (by decide)
    (show step (copyReg .rcx .r8) s44 = s47 from movStep _ _ _ p44.frame.live) rfl ⟨rfl,rfl⟩
  let s50 := shifted s47 .shl .r8 1 (get s47 .r8 <<< 1) 3
  have p50 : At e s50 50 := p47.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w47 := single (acs := []) (i := fixed .shl .r8 1 3) ha p47 rfl (by decide)
    (show step (fixed .shl .r8 1 3) s47 = s50 from shlStep _ .r8 1 1 3 p47.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s53 := addResult s50 .r8 (get s50 .rcx) 3
  have p53 : At e s53 53 := p50.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w50 := single (acs := []) (i := binReg .add .r8 .rcx) ha p50 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s50 = s53 from addStep _ _ _ p50.frame.live) rfl ⟨rfl,rfl⟩
  let s57 := shifted s53 .shl .r8 3 (get s53 .r8 <<< 3) 4
  have p57 : At e s57 57 := p53.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w53 := single (acs := []) (i := fixed .shl .r8 3 4) ha p53 rfl (by decide)
    (show step (fixed .shl .r8 3 4) s53 = s57 from shlStep _ .r8 3 3 4 p53.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s60 := subResult s57 .rdx (get s57 .r8) 3
  have p60 : At e s60 60 := p57.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w57 := single (acs := []) (i := binReg .sub .rdx .r8) ha p57 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s57 = s60 from subStep _ _ _ p57.frame.live) rfl ⟨rfl,rfl⟩
  let s63 := uniteResult s60
  have p63 : At e s63 63 := p60.unite
  have w60 := single (acs := []) (i := binReg .or .rax .rdx) ha p60 rfl (by decide)
    (show step (binReg .or .rax .rdx) s60 = s63 from uniteStep _ p60.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((((((w0.append w5).append w8).append w12).append w15).append w19).append w23).append w27).append w30).append w34).append w37).append w41).append w44).append w47).append w50).append w53).append w57).append w60)
  refine ⟨s63,p63,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s5,s8,s12,s15,s19,s23,s27,s30,s34,s37,s41,s44,s47,s50,s53,s57,s60,s63,test1,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_requests_room
