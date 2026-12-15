import LanternProofs.X86_64.lantern_parent_room.Builders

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

def pendingTrace : List Nat := [177, 181, 185, 188, 192, 196, 200, 203, 207, 210, 213, 216]

def pendingAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+64),8⟩, ⟨false,addr (a.view+80),8⟩, ⟨false,addr (a.view+72),8⟩]

theorem doPending {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s177 : Cpu}
    (p177 : At e s177 177)
    (hi : get s177 .rax = test4 m a) :
    ∃ t, At e t 220 ∧
      get t .rax = addr (Lantern.Reference.ParentRoom.ref m a) ∧
      Fragment a.preset e s177 t pendingTrace (pendingAccess a) := by
  let s181 := next (put s177 .rcx (addr (u64At m (a.view+64)))) 4
  have p181 : At e s181 181 := (p177.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr177 : get s177 .rdi = addr a.view :=
    (p177.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w177 := single (i := load .rcx (addr 64) 4) ha p177 rfl (by decide)
    (show step (load .rcx (addr 64) 4) s177 = s181 from by
      rw [loadStep _ _ _ _ p177.frame.live, viewWord ha p177.frame ptr177 64 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 64) 4) s177 = [⟨false,addr (a.view+64),8⟩] from by
      rw [viewRead,ptr177,← show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s185 := next (put s181 .rdx (addr (u64At m (a.view+80)))) 4
  have p185 : At e s185 185 := (p181.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr181 : get s181 .rdi = addr a.view :=
    (p181.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w181 := single (i := load .rdx (addr 80) 4) ha p181 rfl (by decide)
    (show step (load .rdx (addr 80) 4) s181 = s185 from by
      rw [loadStep _ _ _ _ p181.frame.live, viewWord ha p181.frame ptr181 80 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 80) 4) s181 = [⟨false,addr (a.view+80),8⟩] from by
      rw [viewRead,ptr181,← show addr (a.view+80) = addr a.view + addr 80 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s188 := subResult s185 .rdx (get s185 .rcx) 3
  have p188 : At e s188 188 := p185.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w185 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p185 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s185 = s188 from subStep _ _ _ p185.frame.live) rfl ⟨rfl,rfl⟩
  let s192 := shifted s188 .shr .rdx 3 (get s188 .rdx >>> 3) 4
  have p192 : At e s192 192 := p188.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w188 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p188 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s188 = s192 from shrStep _ .rdx 3 3 4 p188.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s196 := next (put s192 .r8 (addr (u64At m (a.view+72)))) 4
  have p196 : At e s196 196 := (p192.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr192 : get s192 .rdi = addr a.view :=
    (p192.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w192 := single (i := load .r8 (addr 72) 4) ha p192 rfl (by decide)
    (show step (load .r8 (addr 72) 4) s192 = s196 from by
      rw [loadStep _ _ _ _ p192.frame.live, viewWord ha p192.frame ptr192 72 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 72) 4) s192 = [⟨false,addr (a.view+72),8⟩] from by
      rw [viewRead,ptr192,← show addr (a.view+72) = addr a.view + addr 72 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s200 := addResult s196 .r8 (1) 4
  have p200 : At e s200 200 := p196.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w196 := single (acs := []) (i := binImm .add .r8 1) ha p196 rfl (by decide)
    (show step (binImm .add .r8 1) s196 = s200 from addImmStep _ _ _ p196.frame.live) rfl ⟨rfl,rfl⟩
  let s203 := next (put s200 .rcx (get s200 .r8)) 3
  have p203 : At e s203 203 := (p200.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w200 := single (acs := []) (i := copyReg .rcx .r8) ha p200 rfl (by decide)
    (show step (copyReg .rcx .r8) s200 = s203 from movStep _ _ _ p200.frame.live) rfl ⟨rfl,rfl⟩
  let s207 := shifted s203 .shl .r8 2 (get s203 .r8 <<< 2) 4
  have p207 : At e s207 207 := p203.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w203 := single (acs := []) (i := fixed .shl .r8 2 4) ha p203 rfl (by decide)
    (show step (fixed .shl .r8 2 4) s203 = s207 from shlStep _ .r8 2 2 4 p203.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s210 := addResult s207 .r8 (get s207 .rcx) 3
  have p210 : At e s210 210 := p207.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w207 := single (acs := []) (i := binReg .add .r8 .rcx) ha p207 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s207 = s210 from addStep _ _ _ p207.frame.live) rfl ⟨rfl,rfl⟩
  let s213 := subResult s210 .rdx (get s210 .r8) 3
  have p213 : At e s213 213 := p210.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w210 := single (acs := []) (i := binReg .sub .rdx .r8) ha p210 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s210 = s213 from subStep _ _ _ p210.frame.live) rfl ⟨rfl,rfl⟩
  let s216 := uniteResult s213
  have p216 : At e s216 216 := p213.unite
  have w213 := single (acs := []) (i := binReg .or .rax .rdx) ha p213 rfl (by decide)
    (show step (binReg .or .rax .rdx) s213 = s216 from uniteStep _ p213.frame.live) rfl ⟨rfl,rfl⟩
  let s220 := shifted s216 .shr .rax 63 (get s216 .rax >>> 63) 4
  have p220 : At e s220 220 := p216.shiftedAt .shr (r := .rax) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w216 := single (acs := []) (i := fixed .shr .rax 63 4) ha p216 rfl (by decide)
    (show step (fixed .shr .rax 63 4) s216 = s220 from shrStep _ .rax 63 63 4 p216.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w177.append w181).append w185).append w188).append w192).append w196).append w200).append w203).append w207).append w210).append w213).append w216)
  refine ⟨s220,p220,?_,all⟩
  · rw [← status he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s181,s185,s188,s192,s196,s200,s203,s207,s210,s213,s216,s220,hi,test5,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_parent_room
