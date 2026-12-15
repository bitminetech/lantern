import LanternProofs.X86_64.lantern_node_protocol.Steps

namespace Lantern.Proofs.X86_64.lantern_node_protocol

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def selectTrace : List Nat := [0, 3, 9, 12, 15, 19, 24, 27, 30, 33]

def stemAccess (_ : Memory) (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩]

theorem doSelect {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 37 ∧
      get t .rax = selected (addr (key m a)) ∧
      get t .r10 = validMask (addr (key m a)) ∧
      get t .rdx = selected (addr (key m a)) + 1 ∧
      Fragment a.preset e e.cpu t selectTrace (stemAccess m a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put s0 .rax (addr (u64At m (a.view+0)))) 3
  have p3 : At e s3 3 := (p0.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr0 : get s0 .rdi = addr a.view :=
    (p0.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w0 := single (i := load .rax (addr 0) 3) ha p0 rfl (by decide)
    (show step (load .rax (addr 0) 3) s0 = s3 from by
      rw [loadStep _ _ _ _ p0.frame.live, viewWord ha p0.frame ptr0 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rax (addr 0) 3) s0 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr0,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s9 := next (put s3 .r10 (21)) 6
  have p9 : At e s9 9 := (p3.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w3 := single (acs := []) (i := literal .r10 21 6) ha p3 rfl (by decide)
    (show step (literal .r10 21 6) s3 = s9 from literalStep _ _ _ _ p3.frame.live) rfl ⟨rfl,rfl⟩
  let s12 := subResult s9 .r10 (get s9 .rax) 3
  have p12 : At e s12 12 := p9.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w9 := single (acs := []) (i := binReg .sub .r10 .rax) ha p9 rfl (by decide)
    (show step (binReg .sub .r10 .rax) s9 = s12 from subStep _ _ _ p9.frame.live) rfl ⟨rfl,rfl⟩
  let s15 := uniteResult s12
  have p15 : At e s15 15 := p12.unite
  have w12 := single (acs := []) (i := binReg .or .r10 .rax) ha p12 rfl (by decide)
    (show step (binReg .or .r10 .rax) s12 = s15 from uniteStep _ p12.frame.live) rfl ⟨rfl,rfl⟩
  let s19 := shifted s15 .shr .r10 63 (get s15 .r10 >>> 63) 4
  have p19 : At e s19 19 := p15.shiftedAt .shr (r := .r10) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w15 := single (acs := []) (i := fixed .shr .r10 63 4) ha p15 rfl (by decide)
    (show step (fixed .shr .r10 63 4) s15 = s19 from shrStep _ .r10 63 63 4 p15.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s24 := next (put s19 .rcx (1)) 5
  have p24 : At e s24 24 := (p19.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w19 := single (acs := []) (i := literal .rcx 1 5) ha p19 rfl (by decide)
    (show step (literal .rcx 1 5) s19 = s24 from literalStep _ _ _ _ p19.frame.live) rfl ⟨rfl,rfl⟩
  let s27 := subResult s24 .r10 (get s24 .rcx) 3
  have p27 : At e s27 27 := p24.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w24 := single (acs := []) (i := binReg .sub .r10 .rcx) ha p24 rfl (by decide)
    (show step (binReg .sub .r10 .rcx) s24 = s27 from subStep _ _ _ p24.frame.live) rfl ⟨rfl,rfl⟩
  let s30 := chooseResult s27
  have p30 : At e s30 30 := p27.choose
  have w27 := single (acs := []) (i := binReg .and .rax .r10) ha p27 rfl (by decide)
    (show step (binReg .and .rax .r10) s27 = s30 from chooseStep _ p27.frame.live) rfl ⟨rfl,rfl⟩
  let s33 := next (put s30 .rdx (get s30 .rax)) 3
  have p33 : At e s33 33 := (p30.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w30 := single (acs := []) (i := copyReg .rdx .rax) ha p30 rfl (by decide)
    (show step (copyReg .rdx .rax) s30 = s33 from movStep _ _ _ p30.frame.live) rfl ⟨rfl,rfl⟩
  let s37 := addResult s33 .rdx (1) 4
  have p37 : At e s37 37 := p33.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w33 := single (acs := []) (i := binImm .add .rdx 1) ha p33 rfl (by decide)
    (show step (binImm .add .rdx 1) s33 = s37 from addImmStep _ _ _ p33.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((w0.append w3).append w9).append w12).append w15).append w19).append w24).append w27).append w30).append w33)
  refine ⟨s37,p37,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s3,s9,s12,s15,s19,s24,s27,s30,s33,s37] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s3,s9,s12,s15,s19,s24,s27,s30,s33,s37] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s3,s9,s12,s15,s19,s24,s27,s30,s33,s37] <;> rfl

end Lantern.Proofs.X86_64.lantern_node_protocol
