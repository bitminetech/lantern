import LanternProofs.X86_64.lantern_parent_room.Deposits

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

def withdrawalsTrace : List Nat := [56, 60, 64, 67, 71, 75, 79, 82, 85, 88, 91, 94]

def withdrawalsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+24),8⟩, ⟨false,addr (a.view+96),8⟩]

theorem doWithdrawals {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s56 : Cpu}
    (p56 : At e s56 56)
    (hi : get s56 .rax = test1 m a) :
    ∃ t, At e t 97 ∧
      get t .rax = test2 m a ∧
      Fragment a.preset e s56 t withdrawalsTrace (withdrawalsAccess a) := by
  let s60 := next (put s56 .rcx (addr (u64At m (a.view+16)))) 4
  have p60 : At e s60 60 := (p56.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr56 : get s56 .rdi = addr a.view :=
    (p56.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w56 := single (i := load .rcx (addr 16) 4) ha p56 rfl (by decide)
    (show step (load .rcx (addr 16) 4) s56 = s60 from by
      rw [loadStep _ _ _ _ p56.frame.live, viewWord ha p56.frame ptr56 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 16) 4) s56 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr56,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s64 := next (put s60 .rdx (addr (u64At m (a.view+32)))) 4
  have p64 : At e s64 64 := (p60.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr60 : get s60 .rdi = addr a.view :=
    (p60.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w60 := single (i := load .rdx (addr 32) 4) ha p60 rfl (by decide)
    (show step (load .rdx (addr 32) 4) s60 = s64 from by
      rw [loadStep _ _ _ _ p60.frame.live, viewWord ha p60.frame ptr60 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 32) 4) s60 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr60,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s67 := subResult s64 .rdx (get s64 .rcx) 3
  have p67 : At e s67 67 := p64.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w64 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p64 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s64 = s67 from subStep _ _ _ p64.frame.live) rfl ⟨rfl,rfl⟩
  let s71 := shifted s67 .shr .rdx 3 (get s67 .rdx >>> 3) 4
  have p71 : At e s71 71 := p67.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w67 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p67 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s67 = s71 from shrStep _ .rdx 3 3 4 p67.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s75 := next (put s71 .r8 (addr (u64At m (a.view+24)))) 4
  have p75 : At e s75 75 := (p71.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr71 : get s71 .rdi = addr a.view :=
    (p71.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w71 := single (i := load .r8 (addr 24) 4) ha p71 rfl (by decide)
    (show step (load .r8 (addr 24) 4) s71 = s75 from by
      rw [loadStep _ _ _ _ p71.frame.live, viewWord ha p71.frame ptr71 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 24) 4) s71 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr71,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s79 := next (put s75 .rcx (addr (u64At m (a.view+96)))) 4
  have p79 : At e s79 79 := (p75.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr75 : get s75 .rdi = addr a.view :=
    (p75.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w75 := single (i := load .rcx (addr 96) 4) ha p75 rfl (by decide)
    (show step (load .rcx (addr 96) 4) s75 = s79 from by
      rw [loadStep _ _ _ _ p75.frame.live, viewWord ha p75.frame ptr75 96 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 96) 4) s75 = [⟨false,addr (a.view+96),8⟩] from by
      rw [viewRead,ptr75,← show addr (a.view+96) = addr a.view + addr 96 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s82 := addResult s79 .r8 (get s79 .rcx) 3
  have p82 : At e s82 82 := p79.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w79 := single (acs := []) (i := binReg .add .r8 .rcx) ha p79 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s79 = s82 from addStep _ _ _ p79.frame.live) rfl ⟨rfl,rfl⟩
  let s85 := next (put s82 .rcx (get s82 .r8)) 3
  have p85 : At e s85 85 := (p82.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w82 := single (acs := []) (i := copyReg .rcx .r8) ha p82 rfl (by decide)
    (show step (copyReg .rcx .r8) s82 = s85 from movStep _ _ _ p82.frame.live) rfl ⟨rfl,rfl⟩
  let s88 := shifted s85 .shl .r8 1 (get s85 .r8 <<< 1) 3
  have p88 : At e s88 88 := p85.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w85 := single (acs := []) (i := fixed .shl .r8 1 3) ha p85 rfl (by decide)
    (show step (fixed .shl .r8 1 3) s85 = s88 from shlStep _ .r8 1 1 3 p85.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s91 := addResult s88 .r8 (get s88 .rcx) 3
  have p91 : At e s91 91 := p88.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w88 := single (acs := []) (i := binReg .add .r8 .rcx) ha p88 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s88 = s91 from addStep _ _ _ p88.frame.live) rfl ⟨rfl,rfl⟩
  let s94 := subResult s91 .rdx (get s91 .r8) 3
  have p94 : At e s94 94 := p91.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w91 := single (acs := []) (i := binReg .sub .rdx .r8) ha p91 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s91 = s94 from subStep _ _ _ p91.frame.live) rfl ⟨rfl,rfl⟩
  let s97 := uniteResult s94
  have p97 : At e s97 97 := p94.unite
  have w94 := single (acs := []) (i := binReg .or .rax .rdx) ha p94 rfl (by decide)
    (show step (binReg .or .rax .rdx) s94 = s97 from uniteStep _ p94.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w56.append w60).append w64).append w67).append w71).append w75).append w79).append w82).append w85).append w88).append w91).append w94)
  refine ⟨s97,p97,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s60,s64,s67,s71,s75,s79,s82,s85,s88,s91,s94,s97,hi,test2,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_parent_room
