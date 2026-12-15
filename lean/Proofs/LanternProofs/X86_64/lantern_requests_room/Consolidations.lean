import LanternProofs.X86_64.lantern_requests_room.Withdrawals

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

def consolidationsTrace : List Nat := [104, 108, 112, 115, 119, 123, 127, 130, 133, 136]

def consolidationsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+32),8⟩, ⟨false,addr (a.view+48),8⟩, ⟨false,addr (a.view+40),8⟩, ⟨false,addr (a.view+96),8⟩]

theorem doConsolidations {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s104 : Cpu}
    (p104 : At e s104 104)
    (hi : get s104 .rax = test2 m a) :
    ∃ t, At e t 139 ∧
      get t .rax = test3 m a ∧
      Fragment a.preset e s104 t consolidationsTrace (consolidationsAccess a) := by
  let s108 := next (put s104 .rcx (addr (u64At m (a.view+32)))) 4
  have p108 : At e s108 108 := (p104.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr104 : get s104 .rdi = addr a.view :=
    (p104.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w104 := single (i := load .rcx (addr 32) 4) ha p104 rfl (by decide)
    (show step (load .rcx (addr 32) 4) s104 = s108 from by
      rw [loadStep _ _ _ _ p104.frame.live, viewWord ha p104.frame ptr104 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 32) 4) s104 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr104,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s112 := next (put s108 .rdx (addr (u64At m (a.view+48)))) 4
  have p112 : At e s112 112 := (p108.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr108 : get s108 .rdi = addr a.view :=
    (p108.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w108 := single (i := load .rdx (addr 48) 4) ha p108 rfl (by decide)
    (show step (load .rdx (addr 48) 4) s108 = s112 from by
      rw [loadStep _ _ _ _ p108.frame.live, viewWord ha p108.frame ptr108 48 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 48) 4) s108 = [⟨false,addr (a.view+48),8⟩] from by
      rw [viewRead,ptr108,← show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s115 := subResult s112 .rdx (get s112 .rcx) 3
  have p115 : At e s115 115 := p112.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w112 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p112 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s112 = s115 from subStep _ _ _ p112.frame.live) rfl ⟨rfl,rfl⟩
  let s119 := shifted s115 .shr .rdx 3 (get s115 .rdx >>> 3) 4
  have p119 : At e s119 119 := p115.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w115 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p115 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s115 = s119 from shrStep _ .rdx 3 3 4 p115.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s123 := next (put s119 .r8 (addr (u64At m (a.view+40)))) 4
  have p123 : At e s123 123 := (p119.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr119 : get s119 .rdi = addr a.view :=
    (p119.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w119 := single (i := load .r8 (addr 40) 4) ha p119 rfl (by decide)
    (show step (load .r8 (addr 40) 4) s119 = s123 from by
      rw [loadStep _ _ _ _ p119.frame.live, viewWord ha p119.frame ptr119 40 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 40) 4) s119 = [⟨false,addr (a.view+40),8⟩] from by
      rw [viewRead,ptr119,← show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s127 := next (put s123 .rcx (addr (u64At m (a.view+96)))) 4
  have p127 : At e s127 127 := (p123.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr123 : get s123 .rdi = addr a.view :=
    (p123.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w123 := single (i := load .rcx (addr 96) 4) ha p123 rfl (by decide)
    (show step (load .rcx (addr 96) 4) s123 = s127 from by
      rw [loadStep _ _ _ _ p123.frame.live, viewWord ha p123.frame ptr123 96 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 96) 4) s123 = [⟨false,addr (a.view+96),8⟩] from by
      rw [viewRead,ptr123,← show addr (a.view+96) = addr a.view + addr 96 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s130 := addResult s127 .r8 (get s127 .rcx) 3
  have p130 : At e s130 130 := p127.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w127 := single (acs := []) (i := binReg .add .r8 .rcx) ha p127 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s127 = s130 from addStep _ _ _ p127.frame.live) rfl ⟨rfl,rfl⟩
  let s133 := shifted s130 .shl .r8 1 (get s130 .r8 <<< 1) 3
  have p133 : At e s133 133 := p130.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w130 := single (acs := []) (i := fixed .shl .r8 1 3) ha p130 rfl (by decide)
    (show step (fixed .shl .r8 1 3) s130 = s133 from shlStep _ .r8 1 1 3 p130.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s136 := subResult s133 .rdx (get s133 .r8) 3
  have p136 : At e s136 136 := p133.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w133 := single (acs := []) (i := binReg .sub .rdx .r8) ha p133 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s133 = s136 from subStep _ _ _ p133.frame.live) rfl ⟨rfl,rfl⟩
  let s139 := uniteResult s136
  have p139 : At e s139 139 := p136.unite
  have w136 := single (acs := []) (i := binReg .or .rax .rdx) ha p136 rfl (by decide)
    (show step (binReg .or .rax .rdx) s136 = s139 from uniteStep _ p136.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((w104.append w108).append w112).append w115).append w119).append w123).append w127).append w130).append w133).append w136)
  refine ⟨s139,p139,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s108,s112,s115,s119,s123,s127,s130,s133,s136,s139,hi,test3,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_requests_room
