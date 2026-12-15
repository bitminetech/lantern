import LanternProofs.X86_64.lantern_parent_room.Consolidations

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

def buildersTrace : List Nat := [132, 136, 140, 143, 147, 151, 155, 158, 161, 164, 167, 171, 174]

def buildersAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+48),8⟩, ⟨false,addr (a.view+64),8⟩, ⟨false,addr (a.view+56),8⟩, ⟨false,addr (a.view+112),8⟩]

theorem doBuilders {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s132 : Cpu}
    (p132 : At e s132 132)
    (hi : get s132 .rax = test3 m a) :
    ∃ t, At e t 177 ∧
      get t .rax = test4 m a ∧
      Fragment a.preset e s132 t buildersTrace (buildersAccess a) := by
  let s136 := next (put s132 .rcx (addr (u64At m (a.view+48)))) 4
  have p136 : At e s136 136 := (p132.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr132 : get s132 .rdi = addr a.view :=
    (p132.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w132 := single (i := load .rcx (addr 48) 4) ha p132 rfl (by decide)
    (show step (load .rcx (addr 48) 4) s132 = s136 from by
      rw [loadStep _ _ _ _ p132.frame.live, viewWord ha p132.frame ptr132 48 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 48) 4) s132 = [⟨false,addr (a.view+48),8⟩] from by
      rw [viewRead,ptr132,← show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s140 := next (put s136 .rdx (addr (u64At m (a.view+64)))) 4
  have p140 : At e s140 140 := (p136.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr136 : get s136 .rdi = addr a.view :=
    (p136.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w136 := single (i := load .rdx (addr 64) 4) ha p136 rfl (by decide)
    (show step (load .rdx (addr 64) 4) s136 = s140 from by
      rw [loadStep _ _ _ _ p136.frame.live, viewWord ha p136.frame ptr136 64 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 64) 4) s136 = [⟨false,addr (a.view+64),8⟩] from by
      rw [viewRead,ptr136,← show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s143 := subResult s140 .rdx (get s140 .rcx) 3
  have p143 : At e s143 143 := p140.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w140 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p140 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s140 = s143 from subStep _ _ _ p140.frame.live) rfl ⟨rfl,rfl⟩
  let s147 := shifted s143 .shr .rdx 3 (get s143 .rdx >>> 3) 4
  have p147 : At e s147 147 := p143.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w143 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p143 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s143 = s147 from shrStep _ .rdx 3 3 4 p143.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s151 := next (put s147 .r8 (addr (u64At m (a.view+56)))) 4
  have p151 : At e s151 151 := (p147.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr147 : get s147 .rdi = addr a.view :=
    (p147.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w147 := single (i := load .r8 (addr 56) 4) ha p147 rfl (by decide)
    (show step (load .r8 (addr 56) 4) s147 = s151 from by
      rw [loadStep _ _ _ _ p147.frame.live, viewWord ha p147.frame ptr147 56 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 56) 4) s147 = [⟨false,addr (a.view+56),8⟩] from by
      rw [viewRead,ptr147,← show addr (a.view+56) = addr a.view + addr 56 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s155 := next (put s151 .rcx (addr (u64At m (a.view+112)))) 4
  have p155 : At e s155 155 := (p151.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr151 : get s151 .rdi = addr a.view :=
    (p151.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w151 := single (i := load .rcx (addr 112) 4) ha p151 rfl (by decide)
    (show step (load .rcx (addr 112) 4) s151 = s155 from by
      rw [loadStep _ _ _ _ p151.frame.live, viewWord ha p151.frame ptr151 112 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 112) 4) s151 = [⟨false,addr (a.view+112),8⟩] from by
      rw [viewRead,ptr151,← show addr (a.view+112) = addr a.view + addr 112 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s158 := addResult s155 .r8 (get s155 .rcx) 3
  have p158 : At e s158 158 := p155.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w155 := single (acs := []) (i := binReg .add .r8 .rcx) ha p155 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s155 = s158 from addStep _ _ _ p155.frame.live) rfl ⟨rfl,rfl⟩
  let s161 := next (put s158 .rcx (get s158 .r8)) 3
  have p161 : At e s161 161 := (p158.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w158 := single (acs := []) (i := copyReg .rcx .r8) ha p158 rfl (by decide)
    (show step (copyReg .rcx .r8) s158 = s161 from movStep _ _ _ p158.frame.live) rfl ⟨rfl,rfl⟩
  let s164 := shifted s161 .shl .r8 1 (get s161 .r8 <<< 1) 3
  have p164 : At e s164 164 := p161.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w161 := single (acs := []) (i := fixed .shl .r8 1 3) ha p161 rfl (by decide)
    (show step (fixed .shl .r8 1 3) s161 = s164 from shlStep _ .r8 1 1 3 p161.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s167 := addResult s164 .r8 (get s164 .rcx) 3
  have p167 : At e s167 167 := p164.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w164 := single (acs := []) (i := binReg .add .r8 .rcx) ha p164 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s164 = s167 from addStep _ _ _ p164.frame.live) rfl ⟨rfl,rfl⟩
  let s171 := shifted s167 .shl .r8 2 (get s167 .r8 <<< 2) 4
  have p171 : At e s171 171 := p167.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w167 := single (acs := []) (i := fixed .shl .r8 2 4) ha p167 rfl (by decide)
    (show step (fixed .shl .r8 2 4) s167 = s171 from shlStep _ .r8 2 2 4 p167.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s174 := subResult s171 .rdx (get s171 .r8) 3
  have p174 : At e s174 174 := p171.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w171 := single (acs := []) (i := binReg .sub .rdx .r8) ha p171 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s171 = s174 from subStep _ _ _ p171.frame.live) rfl ⟨rfl,rfl⟩
  let s177 := uniteResult s174
  have p177 : At e s177 177 := p174.unite
  have w174 := single (acs := []) (i := binReg .or .rax .rdx) ha p174 rfl (by decide)
    (show step (binReg .or .rax .rdx) s174 = s177 from uniteStep _ p174.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w132.append w136).append w140).append w143).append w147).append w151).append w155).append w158).append w161).append w164).append w167).append w171).append w174)
  refine ⟨s177,p177,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s136,s140,s143,s147,s151,s155,s158,s161,s164,s167,s171,s174,s177,hi,test4,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_parent_room
