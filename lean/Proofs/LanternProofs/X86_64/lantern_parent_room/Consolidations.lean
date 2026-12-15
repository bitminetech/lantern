import LanternProofs.X86_64.lantern_parent_room.Withdrawals

namespace Lantern.Proofs.X86_64.lantern_parent_room

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ParentRoom

set_option maxHeartbeats 4000000

def consolidationsTrace : List Nat := [97, 101, 105, 108, 112, 116, 120, 123, 126, 129]

def consolidationsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+48),8⟩, ⟨false,addr (a.view+40),8⟩, ⟨false,addr (a.view+104),8⟩]

theorem doConsolidations {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s97 : Cpu}
    (p97 : At e s97 97)
    (hi : get s97 .rax = test2 m a) :
    ∃ t, At e t 132 ∧
      get t .rax = test3 m a ∧
      Fragment a.preset e s97 t consolidationsTrace (consolidationsAccess a) := by
  let s101 := next (put s97 .rcx (addr (u64At m (a.view+32)))) 4
  have p101 : At e s101 101 := (p97.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr97 : get s97 .rdi = addr a.view :=
    (p97.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w97 := single (i := load .rcx (addr 32) 4) ha p97 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s97 = s101 from by
      rw [loadStep _ _ _ _ p97.frame.live, viewWord ha p97.frame ptr97 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s97 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr97,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s105 := next (put s101 .rdx (addr (u64At m (a.view+48)))) 4
  have p105 : At e s105 105 := (p101.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr101 : get s101 .rdi = addr a.view :=
    (p101.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w101 := single (i := load .rdx (addr 48) 4) ha p101 rfl (by decide)
    (show step (load .rdx (addr 48) 4) s101 = s105 from by
      rw [loadStep _ _ _ _ p101.frame.live, viewWord ha p101.frame ptr101 48 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 48) 4) s101 = [⟨false,addr (a.view+48),8⟩] from by
      rw [viewRead,ptr101,← show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s108 := subResult s105 .rdx (get s105 .rcx) 3
  have p108 : At e s108 108 := p105.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w105 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p105 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s105 = s108 from subStep _ _ _ p105.frame.live) rfl ⟨rfl,rfl⟩
  let s112 := shifted s108 .shr .rdx 3 (get s108 .rdx >>> 3) 4
  have p112 : At e s112 112 := p108.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w108 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p108 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s108 = s112 from shrStep _ .rdx 3 3 4 p108.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s116 := next (put s112 .r8 (addr (u64At m (a.view+40)))) 4
  have p116 : At e s116 116 := (p112.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr112 : get s112 .rdi = addr a.view :=
    (p112.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w112 := single (i := load .r8 (addr 40) 4) ha p112 rfl (by decide)
    (show step (load .r8 (addr 40) 4) s112 = s116 from by
      rw [loadStep _ _ _ _ p112.frame.live, viewWord ha p112.frame ptr112 40 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 40) 4) s112 = [⟨false,addr (a.view+40),8⟩] from by
      rw [viewRead,ptr112,← show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s120 := next (put s116 .rcx (addr (u64At m (a.view+104)))) 4
  have p120 : At e s120 120 := (p116.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr116 : get s116 .rdi = addr a.view :=
    (p116.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w116 := single (i := load .rcx (addr 104) 4) ha p116 rfl (by decide)
    (show step (load .rcx (addr 104) 4) s116 = s120 from by
      rw [loadStep _ _ _ _ p116.frame.live, viewWord ha p116.frame ptr116 104 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 104) 4) s116 = [⟨false,addr (a.view+104),8⟩] from by
      rw [viewRead,ptr116,← show addr (a.view+104) = addr a.view + addr 104 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s123 := addResult s120 .r8 (get s120 .rcx) 3
  have p123 : At e s123 123 := p120.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w120 := single (acs := []) (i := binReg .add .r8 .rcx) ha p120 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s120 = s123 from addStep _ _ _ p120.frame.live) rfl ⟨rfl,rfl⟩
  let s126 := shifted s123 .shl .r8 1 (get s123 .r8 <<< 1) 3
  have p126 : At e s126 126 := p123.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w123 := single (acs := []) (i := fixed .shl .r8 1 3) ha p123 rfl (by decide)
    (show step (fixed .shl .r8 1 3) s123 = s126 from shlStep _ .r8 1 1 3 p123.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s129 := subResult s126 .rdx (get s126 .r8) 3
  have p129 : At e s129 129 := p126.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w126 := single (acs := []) (i := binReg .sub .rdx .r8) ha p126 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s126 = s129 from subStep _ _ _ p126.frame.live) rfl ⟨rfl,rfl⟩
  let s132 := uniteResult s129
  have p132 : At e s132 132 := p129.unite
  have w129 := single (acs := []) (i := binReg .or .rax .rdx) ha p129 rfl (by decide)
    (show step (binReg .or .rax .rdx) s129 = s132 from uniteStep _ p129.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((w97.append w101).append w105).append w108).append w112).append w116).append w120).append w123).append w126).append w129)
  refine ⟨s132,p132,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s101,s105,s108,s112,s116,s120,s123,s126,s129,s132,hi,test3,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_parent_room
