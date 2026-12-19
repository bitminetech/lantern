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


theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ b t, (backend e m a).row b 8 a.fixed t ∧ Stable m a b ∧
    (a.fixed ≤ a.capacity → Moved m b (a.state+8) (a.out+8) (a.fixed-8)) ∧
    (backend e m a).segment s t (opening a .x86_64) := by
  intro s hs
  obtain ⟨s14,hs1,p0⟩ := openTable ha he hs
  have hf0 : a.fixed < cap := he.layout.fixedEq ▸ SaturatingSub.u64At_lt m a.table
  obtain ⟨h14,r0,r1,r2,r3,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs1
  by_cases fits : a.fixed ≤ a.capacity
  · rw [opening,ite_eq_left fits]
    obtain ⟨s17,E14⟩ : ∃ t, t = step i514 s14 := ⟨_,rfl⟩
    have L14 : s14.regs.get .rdx = addr (a.out) := by rw [r2]
    have A14 : accessOf i514 s14 = [⟨false,addr (a.out),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i514,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
      simpa [addr,BitVec.add_assoc] using L14
    have p14 := atom ha h14 (op:=i514) rfl (by change 17 ≤ 278;decide) E14 rfl rfl rfl (.read (a.out)) A14
    obtain ⟨T14,F14,k14⟩ := i514Write h14.atPc E14
    obtain ⟨h17,m14⟩ := h14.same T14
    obtain ⟨s19,E17⟩ : ∃ t, t = step i517 s17 := ⟨_,rfl⟩
    have p17 := atom ha h17 (op:=i517) rfl (by change 19 ≤ 278;decide) E17 rfl rfl rfl .none rfl
    have flag17 : Cc.eval .b s17.flags = false := by
      rw [F14,ccBelow,L14,h14.readSpan ha he (header he) he.capacity,r4]
      exact decide_eq_false (by rw [BitVec.lt_def,addrNat (capLt he),addrNat hf0];exact Nat.not_lt.mpr fits)
    obtain ⟨T17,k17,_⟩ := jump517 ha h17.atPc h17.guard E17 false flag17
    obtain ⟨h19,m17⟩ := h17.same T17
    obtain ⟨s22,E19⟩ : ∃ t, t = step i519 s19 := ⟨_,rfl⟩
    have p19 := atom ha h19 (op:=i519) rfl (by change 22 ≤ 278;decide) E19 rfl rfl rfl .none rfl
    obtain ⟨T19,U19,k19⟩ := i519Write h19.atPc E19
    obtain ⟨h22,m19⟩ := h19.same T19
    have v19 : s22.regs.get .r10 = s19.regs.get .rdi := by rw [U19] <;> rfl
    obtain ⟨s25,E22⟩ : ∃ t, t = step i522 s22 := ⟨_,rfl⟩
    have p22 := atom ha h22 (op:=i522) rfl (by change 25 ≤ 278;decide) E22 rfl rfl rfl .none rfl
    obtain ⟨T22,U22,k22⟩ := i522Write h22.atPc E22
    obtain ⟨h25,m22⟩ := h22.same T22
    have v22 : s25.regs.get .r11 = s22.regs.get .rsi := by rw [U22] <;> rfl
    obtain ⟨s28,E25⟩ : ∃ t, t = step i525 s25 := ⟨_,rfl⟩
    have p25 := atom ha h25 (op:=i525) rfl (by change 28 ≤ 278;decide) E25 rfl rfl rfl .none rfl
    obtain ⟨T25,U25,k25⟩ := i525Write h25.atPc E25
    obtain ⟨h28,m25⟩ := h25.same T25
    have v25 : s28.regs.get .rax = s25.regs.get .rcx := by rw [U25] <;> rfl
    obtain ⟨s31,E28⟩ : ∃ t, t = step i528 s28 := ⟨_,rfl⟩
    have p28 := atom ha h28 (op:=i528) rfl (by change 31 ≤ 278;decide) E28 rfl rfl rfl .none rfl
    obtain ⟨T28,U28,k28⟩ := i528Write h28.atPc E28
    obtain ⟨h31,m28⟩ := h28.same T28
    have v28 : s31.regs.get .rsi = s28.regs.get .rdi := by rw [U28] <;> rfl
    obtain ⟨s35,E31⟩ : ∃ t, t = step i531 s31 := ⟨_,rfl⟩
    have p31 := atom ha h31 (op:=i531) rfl (by change 35 ≤ 278;decide) E31 rfl rfl rfl .none rfl
    obtain ⟨T31,U31,k31⟩ := i531Write h31.atPc E31
    obtain ⟨h35,m31⟩ := h31.same T31
    have v31 : s35.regs.get .rsi = addr (a.state+8) := by rw [U31,(v28.trans ((k25 .rdi (by decide)).trans ((k22 .rdi (by decide)).trans ((k19 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k17).trans ((congrArg (fun b => b.get .rdi) k14).trans r0)))))),show (8 : Val) = addr 8 from rfl,addrPlus] <;> rfl
    obtain ⟨s38,E35⟩ : ∃ t, t = step i535 s35 := ⟨_,rfl⟩
    have p35 := atom ha h35 (op:=i535) rfl (by change 38 ≤ 278;decide) E35 rfl rfl rfl .none rfl
    obtain ⟨T35,U35,k35⟩ := i535Write h35.atPc E35
    obtain ⟨h38,m35⟩ := h35.same T35
    have v35 : s38.regs.get .rdi = s35.regs.get .rdx := by rw [U35] <;> rfl
    obtain ⟨s42,E38⟩ : ∃ t, t = step i538 s38 := ⟨_,rfl⟩
    have p38 := atom ha h38 (op:=i538) rfl (by change 42 ≤ 278;decide) E38 rfl rfl rfl .none rfl
    obtain ⟨T38,U38,k38⟩ := i538Write h38.atPc E38
    obtain ⟨h42,m38⟩ := h38.same T38
    have v38 : s42.regs.get .rdi = addr (a.size+8) := by rw [U38,(v35.trans ((k31 .rdx (by decide)).trans ((k28 .rdx (by decide)).trans ((k25 .rdx (by decide)).trans ((k22 .rdx (by decide)).trans ((k19 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k17).trans ((congrArg (fun b => b.get .rdx) k14).trans r2)))))))),show (8 : Val) = addr 8 from rfl,addrPlus] <;> rfl
    obtain ⟨s45,E42⟩ : ∃ t, t = step i542 s42 := ⟨_,rfl⟩
    have p42 := atom ha h42 (op:=i542) rfl (by change 45 ≤ 278;decide) E42 rfl rfl rfl .none rfl
    obtain ⟨T42,U42,k42⟩ := i542Write h42.atPc E42
    obtain ⟨h45,m42⟩ := h42.same T42
    have v42 : s45.regs.get .rcx = s42.regs.get .r8 := by rw [U42] <;> rfl
    obtain ⟨s49,E45⟩ : ∃ t, t = step i545 s45 := ⟨_,rfl⟩
    have p45 := atom ha h45 (op:=i545) rfl (by change 49 ≤ 278;decide) E45 rfl rfl rfl .none rfl
    obtain ⟨T45,U45,k45⟩ := i545Write h45.atPc E45
    obtain ⟨h49,m45⟩ := h45.same T45
    have v45 : s49.regs.get .rcx = addr (a.fixed-8) := by rw [U45,(v42.trans ((k38 .r8 (by decide)).trans ((k35 .r8 (by decide)).trans ((k31 .r8 (by decide)).trans ((k28 .r8 (by decide)).trans ((k25 .r8 (by decide)).trans ((k22 .r8 (by decide)).trans ((k19 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k17).trans ((congrArg (fun b => b.get .r8) k14).trans r4)))))))))),show (8 : Val) = addr 8 from rfl,addrMinus (fixed a).1] <;> rfl
    obtain ⟨s51,h51,p49,mv,K49⟩ := runBytes (idx:=0) (n:=a.fixed-8) ha he (moveFixed he fits) (off:=49) rfl (by decide) (by omega) h49
      ⟨((k45 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k38 .rsi (by decide)).trans ((k35 .rsi (by decide)).trans v31)))),((k45 .rdi (by decide)).trans ((k42 .rdi (by decide)).trans v38)),v45⟩
    rw [((congrArg Mem.read m45).trans ((congrArg Mem.read m42).trans ((congrArg Mem.read m38).trans ((congrArg Mem.read m35).trans ((congrArg Mem.read m31).trans ((congrArg Mem.read m28).trans ((congrArg Mem.read m25).trans ((congrArg Mem.read m22).trans ((congrArg Mem.read m19).trans ((congrArg Mem.read m17).trans ((congrArg Mem.read m14).trans mem)))))))))))] at mv
    obtain ⟨s54,E51⟩ : ∃ t, t = step i551 s51 := ⟨_,rfl⟩
    have p51 := atom ha h51 (op:=i551) rfl (by change 54 ≤ 278;decide) E51 rfl rfl rfl .none rfl
    obtain ⟨T51,U51,k51⟩ := i551Write h51.atPc E51
    obtain ⟨h54,m51⟩ := h51.same T51
    have v51 : s54.regs.get .rcx = s51.regs.get .rax := by rw [U51] <;> rfl
    obtain ⟨s57,E54⟩ : ∃ t, t = step i554 s54 := ⟨_,rfl⟩
    have p54 := atom ha h54 (op:=i554) rfl (by change 57 ≤ 278;decide) E54 rfl rfl rfl .none rfl
    obtain ⟨T54,U54,k54⟩ := i554Write h54.atPc E54
    obtain ⟨h57,m54⟩ := h54.same T54
    have v54 : s57.regs.get .rsi = s54.regs.get .r11 := by rw [U54] <;> rfl
    obtain ⟨s60,E57⟩ : ∃ t, t = step i557 s57 := ⟨_,rfl⟩
    have p57 := atom ha h57 (op:=i557) rfl (by change 60 ≤ 278;decide) E57 rfl rfl rfl .none rfl
    obtain ⟨T57,U57,k57⟩ := i557Write h57.atPc E57
    obtain ⟨h60,m57⟩ := h57.same T57
    have v57 : s60.regs.get .rdi = s57.regs.get .r10 := by rw [U57] <;> rfl
    rw [← ((congrArg Mem.read m57).trans ((congrArg Mem.read m54).trans (congrArg Mem.read m51)))] at mv
    exact ⟨_,s60,⟨h60,(v57.trans ((k54 .r10 (by decide)).trans ((k51 .r10 (by decide)).trans ((K49 .r10 (by decide) (by decide) (by decide)).trans ((k45 .r10 (by decide)).trans ((k42 .r10 (by decide)).trans ((k38 .r10 (by decide)).trans ((k35 .r10 (by decide)).trans ((k31 .r10 (by decide)).trans ((k28 .r10 (by decide)).trans ((k25 .r10 (by decide)).trans ((k22 .r10 (by decide)).trans (v19.trans ((congrArg (fun b => b.get .rdi) k17).trans ((congrArg (fun b => b.get .rdi) k14).trans r0))))))))))))))),
        ((k57 .rsi (by decide)).trans (v54.trans ((k51 .r11 (by decide)).trans ((K49 .r11 (by decide) (by decide) (by decide)).trans ((k45 .r11 (by decide)).trans ((k42 .r11 (by decide)).trans ((k38 .r11 (by decide)).trans ((k35 .r11 (by decide)).trans ((k31 .r11 (by decide)).trans ((k28 .r11 (by decide)).trans ((k25 .r11 (by decide)).trans (v22.trans ((k19 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k17).trans ((congrArg (fun b => b.get .rsi) k14).trans r1))))))))))))))),
        ((k57 .rdx (by decide)).trans ((k54 .rdx (by decide)).trans ((k51 .rdx (by decide)).trans ((K49 .rdx (by decide) (by decide) (by decide)).trans ((k45 .rdx (by decide)).trans ((k42 .rdx (by decide)).trans ((k38 .rdx (by decide)).trans ((k35 .rdx (by decide)).trans ((k31 .rdx (by decide)).trans ((k28 .rdx (by decide)).trans ((k25 .rdx (by decide)).trans ((k22 .rdx (by decide)).trans ((k19 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k17).trans ((congrArg (fun b => b.get .rdx) k14).trans r2))))))))))))))),
        ((k57 .rcx (by decide)).trans ((k54 .rcx (by decide)).trans (v51.trans ((K49 .rax (by decide) (by decide) (by decide)).trans ((k45 .rax (by decide)).trans ((k42 .rax (by decide)).trans ((k38 .rax (by decide)).trans ((k35 .rax (by decide)).trans ((k31 .rax (by decide)).trans ((k28 .rax (by decide)).trans (v25.trans ((k22 .rcx (by decide)).trans ((k19 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k17).trans ((congrArg (fun b => b.get .rcx) k14).trans r3))))))))))))))),
        ((k57 .r8 (by decide)).trans ((k54 .r8 (by decide)).trans ((k51 .r8 (by decide)).trans ((K49 .r8 (by decide) (by decide) (by decide)).trans ((k45 .r8 (by decide)).trans ((k42 .r8 (by decide)).trans ((k38 .r8 (by decide)).trans ((k35 .r8 (by decide)).trans ((k31 .r8 (by decide)).trans ((k28 .r8 (by decide)).trans ((k25 .r8 (by decide)).trans ((k22 .r8 (by decide)).trans ((k19 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k17).trans ((congrArg (fun b => b.get .r8) k14).trans r4))))))))))))))),
        ((k57 .rbx (by decide)).trans ((k54 .rbx (by decide)).trans ((k51 .rbx (by decide)).trans ((K49 .rbx (by decide) (by decide) (by decide)).trans ((k45 .rbx (by decide)).trans ((k42 .rbx (by decide)).trans ((k38 .rbx (by decide)).trans ((k35 .rbx (by decide)).trans ((k31 .rbx (by decide)).trans ((k28 .rbx (by decide)).trans ((k25 .rbx (by decide)).trans ((k22 .rbx (by decide)).trans ((k19 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k17).trans ((congrArg (fun b => b.get .rbx) k14).trans r9))))))))))))))),
        ((k57 .rbp (by decide)).trans ((k54 .rbp (by decide)).trans ((k51 .rbp (by decide)).trans ((K49 .rbp (by decide) (by decide) (by decide)).trans ((k45 .rbp (by decide)).trans ((k42 .rbp (by decide)).trans ((k38 .rbp (by decide)).trans ((k35 .rbp (by decide)).trans ((k31 .rbp (by decide)).trans ((k28 .rbp (by decide)).trans ((k25 .rbp (by decide)).trans ((k22 .rbp (by decide)).trans ((k19 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k17).trans ((congrArg (fun b => b.get .rbp) k14).trans r10))))))))))))))),
        ((k57 .r12 (by decide)).trans ((k54 .r12 (by decide)).trans ((k51 .r12 (by decide)).trans ((K49 .r12 (by decide) (by decide) (by decide)).trans ((k45 .r12 (by decide)).trans ((k42 .r12 (by decide)).trans ((k38 .r12 (by decide)).trans ((k35 .r12 (by decide)).trans ((k31 .r12 (by decide)).trans ((k28 .r12 (by decide)).trans ((k25 .r12 (by decide)).trans ((k22 .r12 (by decide)).trans ((k19 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k17).trans ((congrArg (fun b => b.get .r12) k14).trans r11))))))))))))))),
        ((k57 .r13 (by decide)).trans ((k54 .r13 (by decide)).trans ((k51 .r13 (by decide)).trans ((K49 .r13 (by decide) (by decide) (by decide)).trans ((k45 .r13 (by decide)).trans ((k42 .r13 (by decide)).trans ((k38 .r13 (by decide)).trans ((k35 .r13 (by decide)).trans ((k31 .r13 (by decide)).trans ((k28 .r13 (by decide)).trans ((k25 .r13 (by decide)).trans ((k22 .r13 (by decide)).trans ((k19 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k17).trans ((congrArg (fun b => b.get .r13) k14).trans r12))))))))))))))),
        ((k57 .r14 (by decide)).trans ((k54 .r14 (by decide)).trans ((k51 .r14 (by decide)).trans ((K49 .r14 (by decide) (by decide) (by decide)).trans ((k45 .r14 (by decide)).trans ((k42 .r14 (by decide)).trans ((k38 .r14 (by decide)).trans ((k35 .r14 (by decide)).trans ((k31 .r14 (by decide)).trans ((k28 .r14 (by decide)).trans ((k25 .r14 (by decide)).trans ((k22 .r14 (by decide)).trans ((k19 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k17).trans ((congrArg (fun b => b.get .r14) k14).trans r13))))))))))))))),
        ((k57 .r15 (by decide)).trans ((k54 .r15 (by decide)).trans ((k51 .r15 (by decide)).trans ((K49 .r15 (by decide) (by decide) (by decide)).trans ((k45 .r15 (by decide)).trans ((k42 .r15 (by decide)).trans ((k38 .r15 (by decide)).trans ((k35 .r15 (by decide)).trans ((k31 .r15 (by decide)).trans ((k28 .r15 (by decide)).trans ((k25 .r15 (by decide)).trans ((k22 .r15 (by decide)).trans ((k19 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k17).trans ((congrArg (fun b => b.get .r15) k14).trans r14))))))))))))))),rfl⟩,
      Stable.move (fun _ _ => rfl) (moveFixed he fits) mv,fun _ => mv,p0.join (p14.join (p17.join (p19.join (p22.join (p25.join (p28.join (p31.join (p35.join (p38.join (p42.join (p45.join (p49.join (p51.join (p54.join p57))))))))))))))⟩
  · rw [opening,ite_eq_right fits]
    obtain ⟨s17,E14⟩ : ∃ t, t = step i514 s14 := ⟨_,rfl⟩
    have L14 : s14.regs.get .rdx = addr (a.out) := by rw [r2]
    have A14 : accessOf i514 s14 = [⟨false,addr (a.out),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i514,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
      simpa [addr,BitVec.add_assoc] using L14
    have p14 := atom ha h14 (op:=i514) rfl (by change 17 ≤ 278;decide) E14 rfl rfl rfl (.read (a.out)) A14
    obtain ⟨T14,F14,k14⟩ := i514Write h14.atPc E14
    obtain ⟨h17,m14⟩ := h14.same T14
    obtain ⟨s60,E17⟩ : ∃ t, t = step i517 s17 := ⟨_,rfl⟩
    have p17 := atom ha h17 (op:=i517) rfl (by change 19 ≤ 278;decide) E17 rfl rfl rfl .none rfl
    have flag17 : Cc.eval .b s17.flags = true := by
      rw [F14,ccBelow,L14,h14.readSpan ha he (header he) he.capacity,r4]
      exact decide_eq_true (by rw [BitVec.lt_def,addrNat (capLt he),addrNat hf0];exact Nat.lt_of_not_ge fits)
    obtain ⟨T17,k17,_⟩ := jump517 ha h17.atPc h17.guard E17 true flag17
    obtain ⟨h60,m17⟩ := h17.same T17
    exact ⟨m,s60,⟨h60,((congrArg (fun b => b.get .rdi) k17).trans ((congrArg (fun b => b.get .rdi) k14).trans r0)),
        ((congrArg (fun b => b.get .rsi) k17).trans ((congrArg (fun b => b.get .rsi) k14).trans r1)),
        ((congrArg (fun b => b.get .rdx) k17).trans ((congrArg (fun b => b.get .rdx) k14).trans r2)),
        ((congrArg (fun b => b.get .rcx) k17).trans ((congrArg (fun b => b.get .rcx) k14).trans r3)),
        ((congrArg (fun b => b.get .r8) k17).trans ((congrArg (fun b => b.get .r8) k14).trans r4)),
        ((congrArg (fun b => b.get .rbx) k17).trans ((congrArg (fun b => b.get .rbx) k14).trans r9)),
        ((congrArg (fun b => b.get .rbp) k17).trans ((congrArg (fun b => b.get .rbp) k14).trans r10)),
        ((congrArg (fun b => b.get .r12) k17).trans ((congrArg (fun b => b.get .r12) k14).trans r11)),
        ((congrArg (fun b => b.get .r13) k17).trans ((congrArg (fun b => b.get .r13) k14).trans r12)),
        ((congrArg (fun b => b.get .r14) k17).trans ((congrArg (fun b => b.get .r14) k14).trans r13)),
        ((congrArg (fun b => b.get .r15) k17).trans ((congrArg (fun b => b.get .r15) k14).trans r14)),((congrArg Mem.read m17).trans ((congrArg Mem.read m14).trans mem))⟩,fun _ _ => rfl,
      fun ok => (fits ok).elim,p0.join (p14.join p17)⟩

end Lantern.X86_64.BeaconStateCopy
