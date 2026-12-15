import LanternProofs.X86_64.lantern_requests_room.Deposits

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

def withdrawalsTrace : List Nat := [63, 67, 71, 74, 78, 82, 86, 89, 92, 95, 98, 101]

def withdrawalsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+24),8⟩, ⟨false,addr (a.view+88),8⟩]

theorem doWithdrawals {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s63 : Cpu}
    (p63 : At e s63 63)
    (hi : get s63 .rax = test1 m a) :
    ∃ t, At e t 104 ∧
      get t .rax = test2 m a ∧
      Fragment a.preset e s63 t withdrawalsTrace (withdrawalsAccess a) := by
  let s67 := next (put s63 .rcx (addr (u64At m (a.view+16)))) 4
  have p67 : At e s67 67 := (p63.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr63 : get s63 .rdi = addr a.view :=
    (p63.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w63 := single (i := load .rcx (addr 16) 4) ha p63 rfl (by decide)
    (show step (load .rcx (addr 16) 4) s63 = s67 from by
      rw [loadStep _ _ _ _ p63.frame.live, viewWord ha p63.frame ptr63 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 16) 4) s63 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr63,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s71 := next (put s67 .rdx (addr (u64At m (a.view+32)))) 4
  have p71 : At e s71 71 := (p67.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr67 : get s67 .rdi = addr a.view :=
    (p67.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w67 := single (i := load .rdx (addr 32) 4) ha p67 rfl (by decide)
    (show step (load .rdx (addr 32) 4) s67 = s71 from by
      rw [loadStep _ _ _ _ p67.frame.live, viewWord ha p67.frame ptr67 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 32) 4) s67 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr67,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s74 := subResult s71 .rdx (get s71 .rcx) 3
  have p74 : At e s74 74 := p71.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w71 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p71 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s71 = s74 from subStep _ _ _ p71.frame.live) rfl ⟨rfl,rfl⟩
  let s78 := shifted s74 .shr .rdx 3 (get s74 .rdx >>> 3) 4
  have p78 : At e s78 78 := p74.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w74 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p74 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s74 = s78 from shrStep _ .rdx 3 3 4 p74.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s82 := next (put s78 .r8 (addr (u64At m (a.view+24)))) 4
  have p82 : At e s82 82 := (p78.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr78 : get s78 .rdi = addr a.view :=
    (p78.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w78 := single (i := load .r8 (addr 24) 4) ha p78 rfl (by decide)
    (show step (load .r8 (addr 24) 4) s78 = s82 from by
      rw [loadStep _ _ _ _ p78.frame.live, viewWord ha p78.frame ptr78 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 24) 4) s78 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr78,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s86 := next (put s82 .rcx (addr (u64At m (a.view+88)))) 4
  have p86 : At e s86 86 := (p82.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr82 : get s82 .rdi = addr a.view :=
    (p82.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w82 := single (i := load .rcx (addr 88) 4) ha p82 rfl (by decide)
    (show step (load .rcx (addr 88) 4) s82 = s86 from by
      rw [loadStep _ _ _ _ p82.frame.live, viewWord ha p82.frame ptr82 88 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 88) 4) s82 = [⟨false,addr (a.view+88),8⟩] from by
      rw [viewRead,ptr82,← show addr (a.view+88) = addr a.view + addr 88 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s89 := addResult s86 .r8 (get s86 .rcx) 3
  have p89 : At e s89 89 := p86.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w86 := single (acs := []) (i := binReg .add .r8 .rcx) ha p86 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s86 = s89 from addStep _ _ _ p86.frame.live) rfl ⟨rfl,rfl⟩
  let s92 := next (put s89 .rcx (get s89 .r8)) 3
  have p92 : At e s92 92 := (p89.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w89 := single (acs := []) (i := copyReg .rcx .r8) ha p89 rfl (by decide)
    (show step (copyReg .rcx .r8) s89 = s92 from movStep _ _ _ p89.frame.live) rfl ⟨rfl,rfl⟩
  let s95 := shifted s92 .shl .r8 1 (get s92 .r8 <<< 1) 3
  have p95 : At e s95 95 := p92.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w92 := single (acs := []) (i := fixed .shl .r8 1 3) ha p92 rfl (by decide)
    (show step (fixed .shl .r8 1 3) s92 = s95 from shlStep _ .r8 1 1 3 p92.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s98 := addResult s95 .r8 (get s95 .rcx) 3
  have p98 : At e s98 98 := p95.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w95 := single (acs := []) (i := binReg .add .r8 .rcx) ha p95 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s95 = s98 from addStep _ _ _ p95.frame.live) rfl ⟨rfl,rfl⟩
  let s101 := subResult s98 .rdx (get s98 .r8) 3
  have p101 : At e s101 101 := p98.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w98 := single (acs := []) (i := binReg .sub .rdx .r8) ha p98 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s98 = s101 from subStep _ _ _ p98.frame.live) rfl ⟨rfl,rfl⟩
  let s104 := uniteResult s101
  have p104 : At e s104 104 := p101.unite
  have w101 := single (acs := []) (i := binReg .or .rax .rdx) ha p101 rfl (by decide)
    (show step (binReg .or .rax .rdx) s101 = s104 from uniteStep _ p101.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w63.append w67).append w71).append w74).append w78).append w82).append w86).append w89).append w92).append w95).append w98).append w101)
  refine ⟨s104,p104,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s67,s71,s74,s78,s82,s86,s89,s92,s95,s98,s101,s104,hi,test2,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_requests_room
