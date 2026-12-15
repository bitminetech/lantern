import LanternProofs.X86_64.lantern_requests_room.Consolidations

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

def votesTrace : List Nat := [139, 143, 147, 150, 154, 158, 162, 165, 169, 172, 175, 178]

def votesAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+56),8⟩, ⟨false,addr (a.view+72),8⟩, ⟨false,addr (a.view+64),8⟩]

theorem doVotes {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s139 : Cpu}
    (p139 : At e s139 139)
    (hi : get s139 .rax = test3 m a) :
    ∃ t, At e t 182 ∧
      get t .rax = addr (Lantern.Reference.RequestsRoom.ref m a) ∧
      Fragment a.preset e s139 t votesTrace (votesAccess a) := by
  let s143 := next (put s139 .rcx (addr (u64At m (a.view+56)))) 4
  have p143 : At e s143 143 := (p139.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr139 : get s139 .rdi = addr a.view :=
    (p139.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w139 := single (i := load .rcx (addr 56) 4) ha p139 rfl (by decide)
    (show step (load .rcx (addr 56) 4) s139 = s143 from by
      rw [loadStep _ _ _ _ p139.frame.live, viewWord ha p139.frame ptr139 56 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 56) 4) s139 = [⟨false,addr (a.view+56),8⟩] from by
      rw [viewRead,ptr139,← show addr (a.view+56) = addr a.view + addr 56 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s147 := next (put s143 .rdx (addr (u64At m (a.view+72)))) 4
  have p147 : At e s147 147 := (p143.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr143 : get s143 .rdi = addr a.view :=
    (p143.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w143 := single (i := load .rdx (addr 72) 4) ha p143 rfl (by decide)
    (show step (load .rdx (addr 72) 4) s143 = s147 from by
      rw [loadStep _ _ _ _ p143.frame.live, viewWord ha p143.frame ptr143 72 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 72) 4) s143 = [⟨false,addr (a.view+72),8⟩] from by
      rw [viewRead,ptr143,← show addr (a.view+72) = addr a.view + addr 72 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s150 := subResult s147 .rdx (get s147 .rcx) 3
  have p150 : At e s150 150 := p147.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w147 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p147 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s147 = s150 from subStep _ _ _ p147.frame.live) rfl ⟨rfl,rfl⟩
  let s154 := shifted s150 .shr .rdx 3 (get s150 .rdx >>> 3) 4
  have p154 : At e s154 154 := p150.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w150 := single (acs := []) (i := fixed .shr .rdx 3 4) ha p150 rfl (by decide)
    (show step (fixed .shr .rdx 3 4) s150 = s154 from shrStep _ .rdx 3 3 4 p150.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s158 := next (put s154 .r8 (addr (u64At m (a.view+64)))) 4
  have p158 : At e s158 158 := (p154.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr154 : get s154 .rdi = addr a.view :=
    (p154.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList]))
  have w154 := single (i := load .r8 (addr 64) 4) ha p154 rfl (by decide)
    (show step (load .r8 (addr 64) 4) s154 = s158 from by
      rw [loadStep _ _ _ _ p154.frame.live, viewWord ha p154.frame ptr154 64 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 64) 4) s154 = [⟨false,addr (a.view+64),8⟩] from by
      rw [viewRead,ptr154,← show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s162 := addResult s158 .r8 (1) 4
  have p162 : At e s162 162 := p158.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w158 := single (acs := []) (i := binImm .add .r8 1) ha p158 rfl (by decide)
    (show step (binImm .add .r8 1) s158 = s162 from addImmStep _ _ _ p158.frame.live) rfl ⟨rfl,rfl⟩
  let s165 := next (put s162 .rcx (get s162 .r8)) 3
  have p165 : At e s165 165 := (p162.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w162 := single (acs := []) (i := copyReg .rcx .r8) ha p162 rfl (by decide)
    (show step (copyReg .rcx .r8) s162 = s165 from movStep _ _ _ p162.frame.live) rfl ⟨rfl,rfl⟩
  let s169 := shifted s165 .shl .r8 3 (get s165 .r8 <<< 3) 4
  have p169 : At e s169 169 := p165.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w165 := single (acs := []) (i := fixed .shl .r8 3 4) ha p165 rfl (by decide)
    (show step (fixed .shl .r8 3 4) s165 = s169 from shlStep _ .r8 3 3 4 p165.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s172 := addResult s169 .r8 (get s169 .rcx) 3
  have p172 : At e s172 172 := p169.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w169 := single (acs := []) (i := binReg .add .r8 .rcx) ha p169 rfl (by decide)
    (show step (binReg .add .r8 .rcx) s169 = s172 from addStep _ _ _ p169.frame.live) rfl ⟨rfl,rfl⟩
  let s175 := subResult s172 .rdx (get s172 .r8) 3
  have p175 : At e s175 175 := p172.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w172 := single (acs := []) (i := binReg .sub .rdx .r8) ha p172 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s172 = s175 from subStep _ _ _ p172.frame.live) rfl ⟨rfl,rfl⟩
  let s178 := uniteResult s175
  have p178 : At e s178 178 := p175.unite
  have w175 := single (acs := []) (i := binReg .or .rax .rdx) ha p175 rfl (by decide)
    (show step (binReg .or .rax .rdx) s175 = s178 from uniteStep _ p175.frame.live) rfl ⟨rfl,rfl⟩
  let s182 := shifted s178 .shr .rax 63 (get s178 .rax >>> 63) 4
  have p182 : At e s182 182 := p178.shiftedAt .shr (r := .rax) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w178 := single (acs := []) (i := fixed .shr .rax 63 4) ha p178 rfl (by decide)
    (show step (fixed .shr .rax 63 4) s178 = s182 from shrStep _ .rax 63 63 4 p178.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w139.append w143).append w147).append w150).append w154).append w158).append w162).append w165).append w169).append w172).append w175).append w178)
  refine ⟨s182,p182,?_,all⟩
  · rw [← status he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,s143,s147,s150,s154,s158,s162,s165,s169,s172,s175,s178,s182,hi,test4,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.X86_64.lantern_requests_room
