import LanternProofs.X86_64.BeaconStateCopy.Tail
import LanternProofs.X86_64.BeaconStateCopy.Extra
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


theorem blockMove (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Place m a h pos (z::rs) → pos < cap →
    (backend e m a).amount b h pos z s → ∃ c t, (backend e m a).ready c h pos z t ∧ Stable m a c ∧
    (pos + z.used ≤ a.capacity → Update m b c a z pos) ∧
    (backend e m a).segment s t (relocate .x86_64 a h pos z) := by
  intro b s126 h pos z rs stable pl hp hs
  obtain ⟨h126,r0,r1,r2,r3,r4,r5,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  have hu := pl.cur.valid.usedLt he.layout
  have hc := capLt he
  obtain ⟨s129,E126⟩ : ∃ t, t = step i626 s126 := ⟨_,rfl⟩
  have L126 : s126.regs.get .rdx = addr (a.out) := by rw [r2]
  have A126 : accessOf i626 s126 = [⟨false,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i626,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L126
  have p126 := atom ha h126 (op:=i626) rfl (by change 129 ≤ 278;decide) E126 rfl rfl rfl (.read (a.out)) A126
  obtain ⟨T126,U126,k126⟩ := i626Write h126.atPc E126
  obtain ⟨h129,m126⟩ := h126.same T126
  have v126 : s129.regs.get .rax = addr (a.capacity) := by rw [U126,L126,h126.readSpan ha he (header he) he.capacity] <;> rfl
  obtain ⟨s132,E129⟩ : ∃ t, t = step i629 s129 := ⟨_,rfl⟩
  have p129 := atom ha h129 (op:=i629) rfl (by change 132 ≤ 278;decide) E129 rfl rfl rfl .none rfl
  obtain ⟨T129,U129,F129,k129⟩ := i629Write h129.atPc E129
  obtain ⟨h132,m129⟩ := h129.same T129
  have v129 : s132.regs.get .rax = addr a.capacity - addr pos := by rw [U129,v126,((k126 .r8 (by decide)).trans r4)] <;> rfl
  rw [relocate]
  by_cases fit : pos ≤ a.capacity
  case neg =>
    rw [ite_eq_right fit]
    obtain ⟨s187,E132⟩ : ∃ t, t = step i632 s132 := ⟨_,rfl⟩
    have p132 := atom ha h132 (op:=i632) rfl (by change 134 ≤ 278;decide) E132 rfl rfl rfl .none rfl
    have flag132 : Cc.eval .b s132.flags = true := by
      rw [F129,ccBelow,v126,((k126 .r8 (by decide)).trans r4)]
      exact decide_eq_true (by rw [BitVec.lt_def,addrNat hc,addrNat hp];omega)
    obtain ⟨T132,k132,_⟩ := jump632 ha h132.atPc h132.guard E132 true flag132
    obtain ⟨h187,m132⟩ := h132.same T132
    exact ⟨b,s187,⟨h187,((congrArg (fun b => b.get .rdi) k132).trans ((k129 .rdi (by decide)).trans ((k126 .rdi (by decide)).trans r0))),
        ((congrArg (fun b => b.get .rsi) k132).trans ((k129 .rsi (by decide)).trans ((k126 .rsi (by decide)).trans r1))),
        ((congrArg (fun b => b.get .rdx) k132).trans ((k129 .rdx (by decide)).trans ((k126 .rdx (by decide)).trans r2))),
        ((congrArg (fun b => b.get .rcx) k132).trans ((k129 .rcx (by decide)).trans ((k126 .rcx (by decide)).trans r3))),
        ((congrArg (fun b => b.get .r8) k132).trans ((k129 .r8 (by decide)).trans ((k126 .r8 (by decide)).trans r4))),
        ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5))),
        ((congrArg (fun b => b.get .rbx) k132).trans ((k129 .rbx (by decide)).trans ((k126 .rbx (by decide)).trans r9))),
        ((congrArg (fun b => b.get .rbp) k132).trans ((k129 .rbp (by decide)).trans ((k126 .rbp (by decide)).trans r10))),
        ((congrArg (fun b => b.get .r12) k132).trans ((k129 .r12 (by decide)).trans ((k126 .r12 (by decide)).trans r11))),
        ((congrArg (fun b => b.get .r13) k132).trans ((k129 .r13 (by decide)).trans ((k126 .r13 (by decide)).trans r12))),
        ((congrArg (fun b => b.get .r14) k132).trans ((k129 .r14 (by decide)).trans ((k126 .r14 (by decide)).trans r13))),
        ((congrArg (fun b => b.get .r15) k132).trans ((k129 .r15 (by decide)).trans ((k126 .r15 (by decide)).trans r14))),((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m126).trans mem)))⟩,stable,fun ok => (by omega),(p126.join (p129.join p132))⟩
  rw [ite_eq_left fit]
  obtain ⟨s134,E132⟩ : ∃ t, t = step i632 s132 := ⟨_,rfl⟩
  have p132 := atom ha h132 (op:=i632) rfl (by change 134 ≤ 278;decide) E132 rfl rfl rfl .none rfl
  have flag132 : Cc.eval .b s132.flags = false := by
    rw [F129,ccBelow,v126,((k126 .r8 (by decide)).trans r4)]
    exact decide_eq_false (by rw [BitVec.lt_def,addrNat hc,addrNat hp];omega)
  obtain ⟨T132,k132,_⟩ := jump632 ha h132.atPc h132.guard E132 false flag132
  obtain ⟨h134,m132⟩ := h132.same T132
  have left : a.capacity-pos < cap := by omega
  have available : s134.regs.get .rax = addr (a.capacity-pos) := ((congrArg (fun b => b.get .rax) k132).trans v129).trans (addrMinus fit)
  obtain ⟨s137,E134⟩ : ∃ t, t = step i634 s134 := ⟨_,rfl⟩
  have p134 := atom ha h134 (op:=i634) rfl (by change 137 ≤ 278;decide) E134 rfl rfl rfl .none rfl
  obtain ⟨T134,F134,k134⟩ := i634Write h134.atPc E134
  obtain ⟨h137,m134⟩ := h134.same T134
  by_cases ok : pos+z.used ≤ a.capacity
  case neg =>
    rw [ite_eq_right ok]
    obtain ⟨s187,E137⟩ : ∃ t, t = step i637 s137 := ⟨_,rfl⟩
    have p137 := atom ha h137 (op:=i637) rfl (by change 139 ≤ 278;decide) E137 rfl rfl rfl .none rfl
    have flag137 : Cc.eval .b s137.flags = true := by
      rw [F134,ccBelow,available,((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5)))]
      exact decide_eq_true (by rw [BitVec.lt_def,addrNat left,addrNat hu];omega)
    obtain ⟨T137,k137,_⟩ := jump637 ha h137.atPc h137.guard E137 true flag137
    obtain ⟨h187,m137⟩ := h137.same T137
    exact ⟨b,s187,⟨h187,((congrArg (fun b => b.get .rdi) k137).trans ((congrArg (fun b => b.get .rdi) k134).trans ((congrArg (fun b => b.get .rdi) k132).trans ((k129 .rdi (by decide)).trans ((k126 .rdi (by decide)).trans r0))))),
        ((congrArg (fun b => b.get .rsi) k137).trans ((congrArg (fun b => b.get .rsi) k134).trans ((congrArg (fun b => b.get .rsi) k132).trans ((k129 .rsi (by decide)).trans ((k126 .rsi (by decide)).trans r1))))),
        ((congrArg (fun b => b.get .rdx) k137).trans ((congrArg (fun b => b.get .rdx) k134).trans ((congrArg (fun b => b.get .rdx) k132).trans ((k129 .rdx (by decide)).trans ((k126 .rdx (by decide)).trans r2))))),
        ((congrArg (fun b => b.get .rcx) k137).trans ((congrArg (fun b => b.get .rcx) k134).trans ((congrArg (fun b => b.get .rcx) k132).trans ((k129 .rcx (by decide)).trans ((k126 .rcx (by decide)).trans r3))))),
        ((congrArg (fun b => b.get .r8) k137).trans ((congrArg (fun b => b.get .r8) k134).trans ((congrArg (fun b => b.get .r8) k132).trans ((k129 .r8 (by decide)).trans ((k126 .r8 (by decide)).trans r4))))),
        ((congrArg (fun b => b.get .r9) k137).trans ((congrArg (fun b => b.get .r9) k134).trans ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5))))),
        ((congrArg (fun b => b.get .rbx) k137).trans ((congrArg (fun b => b.get .rbx) k134).trans ((congrArg (fun b => b.get .rbx) k132).trans ((k129 .rbx (by decide)).trans ((k126 .rbx (by decide)).trans r9))))),
        ((congrArg (fun b => b.get .rbp) k137).trans ((congrArg (fun b => b.get .rbp) k134).trans ((congrArg (fun b => b.get .rbp) k132).trans ((k129 .rbp (by decide)).trans ((k126 .rbp (by decide)).trans r10))))),
        ((congrArg (fun b => b.get .r12) k137).trans ((congrArg (fun b => b.get .r12) k134).trans ((congrArg (fun b => b.get .r12) k132).trans ((k129 .r12 (by decide)).trans ((k126 .r12 (by decide)).trans r11))))),
        ((congrArg (fun b => b.get .r13) k137).trans ((congrArg (fun b => b.get .r13) k134).trans ((congrArg (fun b => b.get .r13) k132).trans ((k129 .r13 (by decide)).trans ((k126 .r13 (by decide)).trans r12))))),
        ((congrArg (fun b => b.get .r14) k137).trans ((congrArg (fun b => b.get .r14) k134).trans ((congrArg (fun b => b.get .r14) k132).trans ((k129 .r14 (by decide)).trans ((k126 .r14 (by decide)).trans r13))))),
        ((congrArg (fun b => b.get .r15) k137).trans ((congrArg (fun b => b.get .r15) k134).trans ((congrArg (fun b => b.get .r15) k132).trans ((k129 .r15 (by decide)).trans ((k126 .r15 (by decide)).trans r14))))),((congrArg Mem.read m137).trans ((congrArg Mem.read m134).trans ((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m126).trans mem)))))⟩,stable,fun ok => (by omega),(p126.join (p129.join (p132.join (p134.join p137))))⟩
  rw [ite_eq_left ok]
  obtain ⟨s139,E137⟩ : ∃ t, t = step i637 s137 := ⟨_,rfl⟩
  have p137 := atom ha h137 (op:=i637) rfl (by change 139 ≤ 278;decide) E137 rfl rfl rfl .none rfl
  have flag137 : Cc.eval .b s137.flags = false := by
    rw [F134,ccBelow,available,((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5)))]
    exact decide_eq_false (by rw [BitVec.lt_def,addrNat left,addrNat hu];omega)
  obtain ⟨T137,k137,_⟩ := jump637 ha h137.atPc h137.guard E137 false flag137
  obtain ⟨h139,m137⟩ := h137.same T137
  obtain ⟨s142,E139⟩ : ∃ t, t = step i639 s139 := ⟨_,rfl⟩
  have L139 : s139.regs.get .rcx = addr (a.table+h) := by rw [((congrArg (fun b => b.get .rcx) k137).trans ((congrArg (fun b => b.get .rcx) k134).trans ((congrArg (fun b => b.get .rcx) k132).trans ((k129 .rcx (by decide)).trans ((k126 .rcx (by decide)).trans r3)))))]
  have A139 : accessOf i639 s139 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i639,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L139
  have p139 := atom ha h139 (op:=i639) rfl (by change 142 ≤ 278;decide) E139 rfl rfl rfl (.read (a.table+h)) A139
  obtain ⟨T139,U139,k139⟩ := i639Write h139.atPc E139
  obtain ⟨h142,m139⟩ := h139.same T139
  have v139 : s142.regs.get .rax = addr (z.row.field) := by rw [U139,L139,h139.read ha he (pl.cur.firstWord he.layout) pl.cur.loaded.field] <;> rfl
  obtain ⟨s146,E142⟩ : ∃ t, t = step i642 s142 := ⟨_,rfl⟩
  have L142 : s142.regs.get .rdx + s142.regs.get .rax = addr (a.out+z.row.field) := by rw [((k139 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k137).trans ((congrArg (fun b => b.get .rdx) k134).trans ((congrArg (fun b => b.get .rdx) k132).trans ((k129 .rdx (by decide)).trans ((k126 .rdx (by decide)).trans r2)))))),v139,addrPlus]
  have A142 : accessOf i642 s142 = [⟨true,addr (a.out+z.row.field),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i642,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L142
  have p142 := atom ha h142 (op:=i642) rfl (by change 146 ≤ 278;decide) E142 rfl rfl rfl (.write (a.out+z.row.field)) A142
  obtain ⟨T142,k142⟩ := i642Write h142.atPc E142
  rw [L142,((k139 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k137).trans ((congrArg (fun b => b.get .r8) k134).trans ((congrArg (fun b => b.get .r8) k132).trans ((k129 .r8 (by decide)).trans ((k126 .r8 (by decide)).trans r4))))))] at T142
  obtain ⟨h146,wr⟩ := h142.store (patchGrant he pl ok) hp T142
  rw [((congrArg Mem.read m139).trans ((congrArg Mem.read m137).trans ((congrArg Mem.read m134).trans ((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m126).trans mem))))))] at wr
  obtain ⟨s149,E146⟩ : ∃ t, t = step i646 s146 := ⟨_,rfl⟩
  have p146 := atom ha h146 (op:=i646) rfl (by change 149 ≤ 278;decide) E146 rfl rfl rfl .none rfl
  obtain ⟨T146,F146,k146⟩ := i646Write h146.atPc E146
  obtain ⟨h149,m146⟩ := h146.same T146
  by_cases empty : z.used = 0
  · rw [ite_eq_left empty]
    obtain ⟨s187,E149⟩ : ∃ t, t = step i649 s149 := ⟨_,rfl⟩
    have p149 := atom ha h149 (op:=i649) rfl (by change 151 ≤ 278;decide) E149 rfl rfl rfl .none rfl
    have flag149 : Cc.eval .e s149.flags = true := by
      rw [F146,testZero,((congrArg (fun b => b.get .r9) k142).trans ((k139 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k137).trans ((congrArg (fun b => b.get .r9) k134).trans ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5))))))),empty,decide_eq_true (show addr 0 = 0 from rfl)]
    obtain ⟨T149,k149,_⟩ := jump649 ha h149.atPc h149.guard E149 true flag149
    obtain ⟨h187,m149⟩ := h149.same T149
    have mv : Moved s146.mem.read s187.mem.read (a.state+z.offset) (a.out+pos) z.used := by rw [empty,((congrArg Mem.read m149).trans (congrArg Mem.read m146))];exact Moved.empty ..
    have done := update he pl ok stable wr mv
    exact ⟨_,s187,⟨h187,((congrArg (fun b => b.get .rdi) k149).trans ((congrArg (fun b => b.get .rdi) k146).trans ((congrArg (fun b => b.get .rdi) k142).trans ((k139 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k137).trans ((congrArg (fun b => b.get .rdi) k134).trans ((congrArg (fun b => b.get .rdi) k132).trans ((k129 .rdi (by decide)).trans ((k126 .rdi (by decide)).trans r0))))))))),
        ((congrArg (fun b => b.get .rsi) k149).trans ((congrArg (fun b => b.get .rsi) k146).trans ((congrArg (fun b => b.get .rsi) k142).trans ((k139 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k137).trans ((congrArg (fun b => b.get .rsi) k134).trans ((congrArg (fun b => b.get .rsi) k132).trans ((k129 .rsi (by decide)).trans ((k126 .rsi (by decide)).trans r1))))))))),
        ((congrArg (fun b => b.get .rdx) k149).trans ((congrArg (fun b => b.get .rdx) k146).trans ((congrArg (fun b => b.get .rdx) k142).trans ((k139 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k137).trans ((congrArg (fun b => b.get .rdx) k134).trans ((congrArg (fun b => b.get .rdx) k132).trans ((k129 .rdx (by decide)).trans ((k126 .rdx (by decide)).trans r2))))))))),
        ((congrArg (fun b => b.get .rcx) k149).trans ((congrArg (fun b => b.get .rcx) k146).trans ((congrArg (fun b => b.get .rcx) k142).trans ((k139 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k137).trans ((congrArg (fun b => b.get .rcx) k134).trans ((congrArg (fun b => b.get .rcx) k132).trans ((k129 .rcx (by decide)).trans ((k126 .rcx (by decide)).trans r3))))))))),
        ((congrArg (fun b => b.get .r8) k149).trans ((congrArg (fun b => b.get .r8) k146).trans ((congrArg (fun b => b.get .r8) k142).trans ((k139 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k137).trans ((congrArg (fun b => b.get .r8) k134).trans ((congrArg (fun b => b.get .r8) k132).trans ((k129 .r8 (by decide)).trans ((k126 .r8 (by decide)).trans r4))))))))),
        ((congrArg (fun b => b.get .r9) k149).trans ((congrArg (fun b => b.get .r9) k146).trans ((congrArg (fun b => b.get .r9) k142).trans ((k139 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k137).trans ((congrArg (fun b => b.get .r9) k134).trans ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5))))))))),
        ((congrArg (fun b => b.get .rbx) k149).trans ((congrArg (fun b => b.get .rbx) k146).trans ((congrArg (fun b => b.get .rbx) k142).trans ((k139 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k137).trans ((congrArg (fun b => b.get .rbx) k134).trans ((congrArg (fun b => b.get .rbx) k132).trans ((k129 .rbx (by decide)).trans ((k126 .rbx (by decide)).trans r9))))))))),
        ((congrArg (fun b => b.get .rbp) k149).trans ((congrArg (fun b => b.get .rbp) k146).trans ((congrArg (fun b => b.get .rbp) k142).trans ((k139 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k137).trans ((congrArg (fun b => b.get .rbp) k134).trans ((congrArg (fun b => b.get .rbp) k132).trans ((k129 .rbp (by decide)).trans ((k126 .rbp (by decide)).trans r10))))))))),
        ((congrArg (fun b => b.get .r12) k149).trans ((congrArg (fun b => b.get .r12) k146).trans ((congrArg (fun b => b.get .r12) k142).trans ((k139 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k137).trans ((congrArg (fun b => b.get .r12) k134).trans ((congrArg (fun b => b.get .r12) k132).trans ((k129 .r12 (by decide)).trans ((k126 .r12 (by decide)).trans r11))))))))),
        ((congrArg (fun b => b.get .r13) k149).trans ((congrArg (fun b => b.get .r13) k146).trans ((congrArg (fun b => b.get .r13) k142).trans ((k139 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k137).trans ((congrArg (fun b => b.get .r13) k134).trans ((congrArg (fun b => b.get .r13) k132).trans ((k129 .r13 (by decide)).trans ((k126 .r13 (by decide)).trans r12))))))))),
        ((congrArg (fun b => b.get .r14) k149).trans ((congrArg (fun b => b.get .r14) k146).trans ((congrArg (fun b => b.get .r14) k142).trans ((k139 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k137).trans ((congrArg (fun b => b.get .r14) k134).trans ((congrArg (fun b => b.get .r14) k132).trans ((k129 .r14 (by decide)).trans ((k126 .r14 (by decide)).trans r13))))))))),
        ((congrArg (fun b => b.get .r15) k149).trans ((congrArg (fun b => b.get .r15) k146).trans ((congrArg (fun b => b.get .r15) k142).trans ((k139 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k137).trans ((congrArg (fun b => b.get .r15) k134).trans ((congrArg (fun b => b.get .r15) k132).trans ((k129 .r15 (by decide)).trans ((k126 .r15 (by decide)).trans r14))))))))),rfl⟩,done.1,fun _ => done.2,(p126.join (p129.join (p132.join (p134.join (p137.join (p139.join (p142.join (p146.join p149))))))))⟩
  rw [ite_eq_right empty]
  obtain ⟨s151,E149⟩ : ∃ t, t = step i649 s149 := ⟨_,rfl⟩
  have p149 := atom ha h149 (op:=i649) rfl (by change 151 ≤ 278;decide) E149 rfl rfl rfl .none rfl
  have flag149 : Cc.eval .e s149.flags = false := by
    rw [F146,testZero,((congrArg (fun b => b.get .r9) k142).trans ((k139 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k137).trans ((congrArg (fun b => b.get .r9) k134).trans ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5))))))),decide_eq_false (notZero (Nat.pos_of_ne_zero empty) hu)]
  obtain ⟨T149,k149,_⟩ := jump649 ha h149.atPc h149.guard E149 false flag149
  obtain ⟨h151,m149⟩ := h149.same T149
  obtain ⟨s154,E151⟩ : ∃ t, t = step i651 s151 := ⟨_,rfl⟩
  have p151 := atom ha h151 (op:=i651) rfl (by change 154 ≤ 278;decide) E151 rfl rfl rfl .none rfl
  obtain ⟨T151,U151,k151⟩ := i651Write h151.atPc E151
  obtain ⟨h154,m151⟩ := h151.same T151
  have v151 : s154.regs.get .r10 = s151.regs.get .rdi := by rw [U151] <;> rfl
  obtain ⟨s157,E154⟩ : ∃ t, t = step i654 s154 := ⟨_,rfl⟩
  have p154 := atom ha h154 (op:=i654) rfl (by change 157 ≤ 278;decide) E154 rfl rfl rfl .none rfl
  obtain ⟨T154,U154,k154⟩ := i654Write h154.atPc E154
  obtain ⟨h157,m154⟩ := h154.same T154
  have v154 : s157.regs.get .r11 = s154.regs.get .rsi := by rw [U154] <;> rfl
  obtain ⟨s161,E157⟩ : ∃ t, t = step i657 s157 := ⟨_,rfl⟩
  have L157 : s157.regs.get .rdi + s157.regs.get .rax = addr (a.state+z.row.field) := by rw [((k154 .rdi (by decide)).trans ((k151 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k149).trans ((congrArg (fun b => b.get .rdi) k146).trans ((congrArg (fun b => b.get .rdi) k142).trans ((k139 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k137).trans ((congrArg (fun b => b.get .rdi) k134).trans ((congrArg (fun b => b.get .rdi) k132).trans ((k129 .rdi (by decide)).trans ((k126 .rdi (by decide)).trans r0))))))))))),((k154 .rax (by decide)).trans ((k151 .rax (by decide)).trans ((congrArg (fun b => b.get .rax) k149).trans ((congrArg (fun b => b.get .rax) k146).trans ((congrArg (fun b => b.get .rax) k142).trans v139))))),addrPlus]
  have A157 : accessOf i657 s157 = [⟨false,addr (a.state+z.row.field),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i657,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L157
  have p157 := atom ha h157 (op:=i657) rfl (by change 161 ≤ 278;decide) E157 rfl rfl rfl (.read (a.state+z.row.field)) A157
  obtain ⟨T157,U157,k157⟩ := i657Write h157.atPc E157
  obtain ⟨h161,m157⟩ := h157.same T157
  have v157 : s161.regs.get .rsi = addr (z.offset) := by rw [U157,L157,h157.read ha he (pl.cur.offsetWord he.layout) pl.cur.valid.offsetEq] <;> rfl
  obtain ⟨s164,E161⟩ : ∃ t, t = step i661 s161 := ⟨_,rfl⟩
  have p161 := atom ha h161 (op:=i661) rfl (by change 164 ≤ 278;decide) E161 rfl rfl rfl .none rfl
  obtain ⟨T161,U161,k161⟩ := i661Write h161.atPc E161
  obtain ⟨h164,m161⟩ := h161.same T161
  have v161 : s164.regs.get .rsi = addr (a.state+z.offset) := by rw [U161,v157,((k157 .r10 (by decide)).trans ((k154 .r10 (by decide)).trans (v151.trans ((congrArg (fun b => b.get .rdi) k149).trans ((congrArg (fun b => b.get .rdi) k146).trans ((congrArg (fun b => b.get .rdi) k142).trans ((k139 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k137).trans ((congrArg (fun b => b.get .rdi) k134).trans ((congrArg (fun b => b.get .rdi) k132).trans ((k129 .rdi (by decide)).trans ((k126 .rdi (by decide)).trans r0)))))))))))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s167,E164⟩ : ∃ t, t = step i664 s164 := ⟨_,rfl⟩
  have p164 := atom ha h164 (op:=i664) rfl (by change 167 ≤ 278;decide) E164 rfl rfl rfl .none rfl
  obtain ⟨T164,U164,k164⟩ := i664Write h164.atPc E164
  obtain ⟨h167,m164⟩ := h164.same T164
  have v164 : s167.regs.get .rdi = s164.regs.get .rdx := by rw [U164] <;> rfl
  obtain ⟨s170,E167⟩ : ∃ t, t = step i667 s167 := ⟨_,rfl⟩
  have p167 := atom ha h167 (op:=i667) rfl (by change 170 ≤ 278;decide) E167 rfl rfl rfl .none rfl
  obtain ⟨T167,U167,k167⟩ := i667Write h167.atPc E167
  obtain ⟨h170,m167⟩ := h167.same T167
  have v167 : s170.regs.get .rdi = addr (a.size+pos) := by rw [U167,(v164.trans ((k161 .rdx (by decide)).trans ((k157 .rdx (by decide)).trans ((k154 .rdx (by decide)).trans ((k151 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k149).trans ((congrArg (fun b => b.get .rdx) k146).trans ((congrArg (fun b => b.get .rdx) k142).trans ((k139 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k137).trans ((congrArg (fun b => b.get .rdx) k134).trans ((congrArg (fun b => b.get .rdx) k132).trans ((k129 .rdx (by decide)).trans ((k126 .rdx (by decide)).trans r2)))))))))))))),((k164 .r8 (by decide)).trans ((k161 .r8 (by decide)).trans ((k157 .r8 (by decide)).trans ((k154 .r8 (by decide)).trans ((k151 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k149).trans ((congrArg (fun b => b.get .r8) k146).trans ((congrArg (fun b => b.get .r8) k142).trans ((k139 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k137).trans ((congrArg (fun b => b.get .r8) k134).trans ((congrArg (fun b => b.get .r8) k132).trans ((k129 .r8 (by decide)).trans ((k126 .r8 (by decide)).trans r4)))))))))))))),addrPlus] <;> rfl
  obtain ⟨s173,E170⟩ : ∃ t, t = step i670 s170 := ⟨_,rfl⟩
  have p170 := atom ha h170 (op:=i670) rfl (by change 173 ≤ 278;decide) E170 rfl rfl rfl .none rfl
  obtain ⟨T170,U170,k170⟩ := i670Write h170.atPc E170
  obtain ⟨h173,m170⟩ := h170.same T170
  have v170 : s173.regs.get .rax = s170.regs.get .rcx := by rw [U170] <;> rfl
  obtain ⟨s176,E173⟩ : ∃ t, t = step i673 s173 := ⟨_,rfl⟩
  have p173 := atom ha h173 (op:=i673) rfl (by change 176 ≤ 278;decide) E173 rfl rfl rfl .none rfl
  obtain ⟨T173,U173,k173⟩ := i673Write h173.atPc E173
  obtain ⟨h176,m173⟩ := h173.same T173
  have v173 : s176.regs.get .rcx = s173.regs.get .r9 := by rw [U173] <;> rfl
  obtain ⟨s178,h178,p176,mv,K176⟩ := runBytes (idx:=0) (n:=z.used) ha he (pl.transfer he ok) (off:=176) rfl (by decide) (by omega) h176
    ⟨((k173 .rsi (by decide)).trans ((k170 .rsi (by decide)).trans ((k167 .rsi (by decide)).trans ((k164 .rsi (by decide)).trans v161)))),((k173 .rdi (by decide)).trans ((k170 .rdi (by decide)).trans v167)),(v173.trans ((k170 .r9 (by decide)).trans ((k167 .r9 (by decide)).trans ((k164 .r9 (by decide)).trans ((k161 .r9 (by decide)).trans ((k157 .r9 (by decide)).trans ((k154 .r9 (by decide)).trans ((k151 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k149).trans ((congrArg (fun b => b.get .r9) k146).trans ((congrArg (fun b => b.get .r9) k142).trans ((k139 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k137).trans ((congrArg (fun b => b.get .r9) k134).trans ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5)))))))))))))))))⟩
  rw [((congrArg Mem.read m173).trans ((congrArg Mem.read m170).trans ((congrArg Mem.read m167).trans ((congrArg Mem.read m164).trans ((congrArg Mem.read m161).trans ((congrArg Mem.read m157).trans ((congrArg Mem.read m154).trans ((congrArg Mem.read m151).trans ((congrArg Mem.read m149).trans (congrArg Mem.read m146))))))))))] at mv
  obtain ⟨s181,E178⟩ : ∃ t, t = step i678 s178 := ⟨_,rfl⟩
  have p178 := atom ha h178 (op:=i678) rfl (by change 181 ≤ 278;decide) E178 rfl rfl rfl .none rfl
  obtain ⟨T178,U178,k178⟩ := i678Write h178.atPc E178
  obtain ⟨h181,m178⟩ := h178.same T178
  have v178 : s181.regs.get .rcx = s178.regs.get .rax := by rw [U178] <;> rfl
  obtain ⟨s184,E181⟩ : ∃ t, t = step i681 s181 := ⟨_,rfl⟩
  have p181 := atom ha h181 (op:=i681) rfl (by change 184 ≤ 278;decide) E181 rfl rfl rfl .none rfl
  obtain ⟨T181,U181,k181⟩ := i681Write h181.atPc E181
  obtain ⟨h184,m181⟩ := h181.same T181
  have v181 : s184.regs.get .rsi = s181.regs.get .r11 := by rw [U181] <;> rfl
  obtain ⟨s187,E184⟩ : ∃ t, t = step i684 s184 := ⟨_,rfl⟩
  have p184 := atom ha h184 (op:=i684) rfl (by change 187 ≤ 278;decide) E184 rfl rfl rfl .none rfl
  obtain ⟨T184,U184,k184⟩ := i684Write h184.atPc E184
  obtain ⟨h187,m184⟩ := h184.same T184
  have v184 : s187.regs.get .rdi = s184.regs.get .r10 := by rw [U184] <;> rfl
  rw [← ((congrArg Mem.read m184).trans ((congrArg Mem.read m181).trans (congrArg Mem.read m178)))] at mv
  have done := update he pl ok stable wr mv
  exact ⟨_,s187,⟨h187,(v184.trans ((k181 .r10 (by decide)).trans ((k178 .r10 (by decide)).trans ((K176 .r10 (by decide) (by decide) (by decide)).trans ((k173 .r10 (by decide)).trans ((k170 .r10 (by decide)).trans ((k167 .r10 (by decide)).trans ((k164 .r10 (by decide)).trans ((k161 .r10 (by decide)).trans ((k157 .r10 (by decide)).trans ((k154 .r10 (by decide)).trans (v151.trans ((congrArg (fun b => b.get .rdi) k149).trans ((congrArg (fun b => b.get .rdi) k146).trans ((congrArg (fun b => b.get .rdi) k142).trans ((k139 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k137).trans ((congrArg (fun b => b.get .rdi) k134).trans ((congrArg (fun b => b.get .rdi) k132).trans ((k129 .rdi (by decide)).trans ((k126 .rdi (by decide)).trans r0))))))))))))))))))))),
      ((k184 .rsi (by decide)).trans (v181.trans ((k178 .r11 (by decide)).trans ((K176 .r11 (by decide) (by decide) (by decide)).trans ((k173 .r11 (by decide)).trans ((k170 .r11 (by decide)).trans ((k167 .r11 (by decide)).trans ((k164 .r11 (by decide)).trans ((k161 .r11 (by decide)).trans ((k157 .r11 (by decide)).trans (v154.trans ((k151 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k149).trans ((congrArg (fun b => b.get .rsi) k146).trans ((congrArg (fun b => b.get .rsi) k142).trans ((k139 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k137).trans ((congrArg (fun b => b.get .rsi) k134).trans ((congrArg (fun b => b.get .rsi) k132).trans ((k129 .rsi (by decide)).trans ((k126 .rsi (by decide)).trans r1))))))))))))))))))))),
      ((k184 .rdx (by decide)).trans ((k181 .rdx (by decide)).trans ((k178 .rdx (by decide)).trans ((K176 .rdx (by decide) (by decide) (by decide)).trans ((k173 .rdx (by decide)).trans ((k170 .rdx (by decide)).trans ((k167 .rdx (by decide)).trans ((k164 .rdx (by decide)).trans ((k161 .rdx (by decide)).trans ((k157 .rdx (by decide)).trans ((k154 .rdx (by decide)).trans ((k151 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k149).trans ((congrArg (fun b => b.get .rdx) k146).trans ((congrArg (fun b => b.get .rdx) k142).trans ((k139 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k137).trans ((congrArg (fun b => b.get .rdx) k134).trans ((congrArg (fun b => b.get .rdx) k132).trans ((k129 .rdx (by decide)).trans ((k126 .rdx (by decide)).trans r2))))))))))))))))))))),
      ((k184 .rcx (by decide)).trans ((k181 .rcx (by decide)).trans (v178.trans ((K176 .rax (by decide) (by decide) (by decide)).trans ((k173 .rax (by decide)).trans (v170.trans ((k167 .rcx (by decide)).trans ((k164 .rcx (by decide)).trans ((k161 .rcx (by decide)).trans ((k157 .rcx (by decide)).trans ((k154 .rcx (by decide)).trans ((k151 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k149).trans ((congrArg (fun b => b.get .rcx) k146).trans ((congrArg (fun b => b.get .rcx) k142).trans ((k139 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k137).trans ((congrArg (fun b => b.get .rcx) k134).trans ((congrArg (fun b => b.get .rcx) k132).trans ((k129 .rcx (by decide)).trans ((k126 .rcx (by decide)).trans r3))))))))))))))))))))),
      ((k184 .r8 (by decide)).trans ((k181 .r8 (by decide)).trans ((k178 .r8 (by decide)).trans ((K176 .r8 (by decide) (by decide) (by decide)).trans ((k173 .r8 (by decide)).trans ((k170 .r8 (by decide)).trans ((k167 .r8 (by decide)).trans ((k164 .r8 (by decide)).trans ((k161 .r8 (by decide)).trans ((k157 .r8 (by decide)).trans ((k154 .r8 (by decide)).trans ((k151 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k149).trans ((congrArg (fun b => b.get .r8) k146).trans ((congrArg (fun b => b.get .r8) k142).trans ((k139 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k137).trans ((congrArg (fun b => b.get .r8) k134).trans ((congrArg (fun b => b.get .r8) k132).trans ((k129 .r8 (by decide)).trans ((k126 .r8 (by decide)).trans r4))))))))))))))))))))),
      ((k184 .r9 (by decide)).trans ((k181 .r9 (by decide)).trans ((k178 .r9 (by decide)).trans ((K176 .r9 (by decide) (by decide) (by decide)).trans ((k173 .r9 (by decide)).trans ((k170 .r9 (by decide)).trans ((k167 .r9 (by decide)).trans ((k164 .r9 (by decide)).trans ((k161 .r9 (by decide)).trans ((k157 .r9 (by decide)).trans ((k154 .r9 (by decide)).trans ((k151 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k149).trans ((congrArg (fun b => b.get .r9) k146).trans ((congrArg (fun b => b.get .r9) k142).trans ((k139 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k137).trans ((congrArg (fun b => b.get .r9) k134).trans ((congrArg (fun b => b.get .r9) k132).trans ((k129 .r9 (by decide)).trans ((k126 .r9 (by decide)).trans r5))))))))))))))))))))),
      ((k184 .rbx (by decide)).trans ((k181 .rbx (by decide)).trans ((k178 .rbx (by decide)).trans ((K176 .rbx (by decide) (by decide) (by decide)).trans ((k173 .rbx (by decide)).trans ((k170 .rbx (by decide)).trans ((k167 .rbx (by decide)).trans ((k164 .rbx (by decide)).trans ((k161 .rbx (by decide)).trans ((k157 .rbx (by decide)).trans ((k154 .rbx (by decide)).trans ((k151 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k149).trans ((congrArg (fun b => b.get .rbx) k146).trans ((congrArg (fun b => b.get .rbx) k142).trans ((k139 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k137).trans ((congrArg (fun b => b.get .rbx) k134).trans ((congrArg (fun b => b.get .rbx) k132).trans ((k129 .rbx (by decide)).trans ((k126 .rbx (by decide)).trans r9))))))))))))))))))))),
      ((k184 .rbp (by decide)).trans ((k181 .rbp (by decide)).trans ((k178 .rbp (by decide)).trans ((K176 .rbp (by decide) (by decide) (by decide)).trans ((k173 .rbp (by decide)).trans ((k170 .rbp (by decide)).trans ((k167 .rbp (by decide)).trans ((k164 .rbp (by decide)).trans ((k161 .rbp (by decide)).trans ((k157 .rbp (by decide)).trans ((k154 .rbp (by decide)).trans ((k151 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k149).trans ((congrArg (fun b => b.get .rbp) k146).trans ((congrArg (fun b => b.get .rbp) k142).trans ((k139 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k137).trans ((congrArg (fun b => b.get .rbp) k134).trans ((congrArg (fun b => b.get .rbp) k132).trans ((k129 .rbp (by decide)).trans ((k126 .rbp (by decide)).trans r10))))))))))))))))))))),
      ((k184 .r12 (by decide)).trans ((k181 .r12 (by decide)).trans ((k178 .r12 (by decide)).trans ((K176 .r12 (by decide) (by decide) (by decide)).trans ((k173 .r12 (by decide)).trans ((k170 .r12 (by decide)).trans ((k167 .r12 (by decide)).trans ((k164 .r12 (by decide)).trans ((k161 .r12 (by decide)).trans ((k157 .r12 (by decide)).trans ((k154 .r12 (by decide)).trans ((k151 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k149).trans ((congrArg (fun b => b.get .r12) k146).trans ((congrArg (fun b => b.get .r12) k142).trans ((k139 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k137).trans ((congrArg (fun b => b.get .r12) k134).trans ((congrArg (fun b => b.get .r12) k132).trans ((k129 .r12 (by decide)).trans ((k126 .r12 (by decide)).trans r11))))))))))))))))))))),
      ((k184 .r13 (by decide)).trans ((k181 .r13 (by decide)).trans ((k178 .r13 (by decide)).trans ((K176 .r13 (by decide) (by decide) (by decide)).trans ((k173 .r13 (by decide)).trans ((k170 .r13 (by decide)).trans ((k167 .r13 (by decide)).trans ((k164 .r13 (by decide)).trans ((k161 .r13 (by decide)).trans ((k157 .r13 (by decide)).trans ((k154 .r13 (by decide)).trans ((k151 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k149).trans ((congrArg (fun b => b.get .r13) k146).trans ((congrArg (fun b => b.get .r13) k142).trans ((k139 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k137).trans ((congrArg (fun b => b.get .r13) k134).trans ((congrArg (fun b => b.get .r13) k132).trans ((k129 .r13 (by decide)).trans ((k126 .r13 (by decide)).trans r12))))))))))))))))))))),
      ((k184 .r14 (by decide)).trans ((k181 .r14 (by decide)).trans ((k178 .r14 (by decide)).trans ((K176 .r14 (by decide) (by decide) (by decide)).trans ((k173 .r14 (by decide)).trans ((k170 .r14 (by decide)).trans ((k167 .r14 (by decide)).trans ((k164 .r14 (by decide)).trans ((k161 .r14 (by decide)).trans ((k157 .r14 (by decide)).trans ((k154 .r14 (by decide)).trans ((k151 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k149).trans ((congrArg (fun b => b.get .r14) k146).trans ((congrArg (fun b => b.get .r14) k142).trans ((k139 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k137).trans ((congrArg (fun b => b.get .r14) k134).trans ((congrArg (fun b => b.get .r14) k132).trans ((k129 .r14 (by decide)).trans ((k126 .r14 (by decide)).trans r13))))))))))))))))))))),
      ((k184 .r15 (by decide)).trans ((k181 .r15 (by decide)).trans ((k178 .r15 (by decide)).trans ((K176 .r15 (by decide) (by decide) (by decide)).trans ((k173 .r15 (by decide)).trans ((k170 .r15 (by decide)).trans ((k167 .r15 (by decide)).trans ((k164 .r15 (by decide)).trans ((k161 .r15 (by decide)).trans ((k157 .r15 (by decide)).trans ((k154 .r15 (by decide)).trans ((k151 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k149).trans ((congrArg (fun b => b.get .r15) k146).trans ((congrArg (fun b => b.get .r15) k142).trans ((k139 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k137).trans ((congrArg (fun b => b.get .r15) k134).trans ((congrArg (fun b => b.get .r15) k132).trans ((k129 .r15 (by decide)).trans ((k126 .r15 (by decide)).trans r14))))))))))))))))))))),rfl⟩,done.1,fun _ => done.2,(p126.join (p129.join (p132.join (p134.join (p137.join (p139.join (p142.join (p146.join (p149.join (p151.join (p154.join (p157.join (p161.join (p164.join (p167.join (p170.join (p173.join (p176.join (p178.join (p181.join p184))))))))))))))))))))⟩

end Lantern.X86_64.BeaconStateCopy
