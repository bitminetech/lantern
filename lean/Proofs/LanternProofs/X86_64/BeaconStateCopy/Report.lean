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


theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos}, Stable m a b → Cursor m a.plan h [] → pos < cap →
      (backend e m a).row b h pos s → ∃ t, (backend e m a).done (status pos a.capacity) t ∧
      (backend e m a).mem t = b ∧ (backend e m a).segment s t
        (Lantern.Proofs.BeaconStateCopy.fetch a h .x86_64 ++ Lantern.Proofs.BeaconStateCopy.report a pos .x86_64) := by
  intro b s60 h pos _stable cur hp hs
  obtain ⟨h60,r0,r1,r2,r3,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s63,E60⟩ : ∃ t, t = step i3 s60 := ⟨_,rfl⟩
  have L60 : s60.regs.get .rcx = addr (a.table+h) := by rw [r3]
  have A60 : accessOf i3 s60 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L60
  have p60 := atom ha h60 (op:=i3) rfl (by change 63 ≤ 278;decide) E60 rfl rfl rfl (.read (a.table+h)) A60
  obtain ⟨T60,U60,k60⟩ := i3Write h60.atPc E60
  obtain ⟨h63,m60⟩ := h60.same T60
  have v60 : s63.regs.get .rax = addr (0) := by rw [U60,L60,h60.read ha he (cur.firstWord he.layout) cur.stop] <;> rfl
  obtain ⟨s66,E63⟩ : ∃ t, t = step i4 s63 := ⟨_,rfl⟩
  have p63 := atom ha h63 (op:=i4) rfl (by change 66 ≤ 278;decide) E63 rfl rfl rfl .none rfl
  obtain ⟨T63,F63,k63⟩ := i4Write h63.atPc E63
  obtain ⟨h66,m63⟩ := h63.same T63
  obtain ⟨s258,E66⟩ : ∃ t, t = step i5 s66 := ⟨_,rfl⟩
  have p66 := atom ha h66 (op:=i5) rfl (by change 72 ≤ 278;decide) E66 rfl rfl rfl .none rfl
  have flag66 : Cc.eval .e s66.flags = true := by
    rw [F63,testZero,v60,decide_eq_true (show addr 0 = 0 from rfl)]
  obtain ⟨T66,k66,_⟩ := jump5 ha h66.atPc h66.guard E66 true flag66
  obtain ⟨h258,m66⟩ := h66.same T66
  by_cases fits : pos ≤ a.capacity
  · rw [status,ite_eq_right (Nat.not_le.mpr hp),ite_eq_right (Nat.not_lt.mpr fits),Lantern.Proofs.BeaconStateCopy.report,ite_eq_left fits]
    obtain ⟨s261,E258⟩ : ∃ t, t = step i758 s258 := ⟨_,rfl⟩
    have L258 : s258.regs.get .rdx = addr (a.out) := by rw [((congrArg (fun b => b.get .rdx) k66).trans ((congrArg (fun b => b.get .rdx) k63).trans ((k60 .rdx (by decide)).trans r2)))]
    have A258 : accessOf i758 s258 = [⟨false,addr (a.out),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i758,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
      simpa [addr,BitVec.add_assoc] using L258
    have p258 := atom ha h258 (op:=i758) rfl (by change 261 ≤ 278;decide) E258 rfl rfl rfl (.read (a.out)) A258
    obtain ⟨T258,F258,k258⟩ := i758Write h258.atPc E258
    obtain ⟨h261,m258⟩ := h258.same T258
    obtain ⟨s263,E261⟩ : ∃ t, t = step i761 s261 := ⟨_,rfl⟩
    have p261 := atom ha h261 (op:=i761) rfl (by change 263 ≤ 278;decide) E261 rfl rfl rfl .none rfl
    have flag261 : Cc.eval .b s261.flags = false := by
      rw [F258,ccBelow,L258,h258.readSpan ha he (header he) he.capacity,((congrArg (fun b => b.get .r8) k66).trans ((congrArg (fun b => b.get .r8) k63).trans ((k60 .r8 (by decide)).trans r4)))]
      exact decide_eq_false (by rw [BitVec.lt_def,addrNat (capLt he),addrNat hp];exact Nat.not_lt.mpr fits)
    obtain ⟨T261,k261,_⟩ := jump761 ha h261.atPc h261.guard E261 false flag261
    obtain ⟨h263,m261⟩ := h261.same T261
    obtain ⟨s265,E263⟩ : ∃ t, t = step i46 s263 := ⟨_,rfl⟩
    have p263 := atom ha h263 (op:=i46) rfl (by change 265 ≤ 278;decide) E263 rfl rfl rfl .none rfl
    obtain ⟨T263,U263,k263⟩ := i46Write h263.atPc E263
    obtain ⟨h265,m263⟩ := h263.same T263
    have v263 : s265.regs.get .rax = addr (0) := by rw [U263] <;> rfl
    exact ⟨s265,⟨h265,v263,((k263 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k261).trans ((congrArg (fun b => b.get .rbx) k258).trans ((congrArg (fun b => b.get .rbx) k66).trans ((congrArg (fun b => b.get .rbx) k63).trans ((k60 .rbx (by decide)).trans r9)))))),
        ((k263 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k261).trans ((congrArg (fun b => b.get .rbp) k258).trans ((congrArg (fun b => b.get .rbp) k66).trans ((congrArg (fun b => b.get .rbp) k63).trans ((k60 .rbp (by decide)).trans r10)))))),
        ((k263 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k261).trans ((congrArg (fun b => b.get .r12) k258).trans ((congrArg (fun b => b.get .r12) k66).trans ((congrArg (fun b => b.get .r12) k63).trans ((k60 .r12 (by decide)).trans r11)))))),
        ((k263 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k261).trans ((congrArg (fun b => b.get .r13) k258).trans ((congrArg (fun b => b.get .r13) k66).trans ((congrArg (fun b => b.get .r13) k63).trans ((k60 .r13 (by decide)).trans r12)))))),
        ((k263 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k261).trans ((congrArg (fun b => b.get .r14) k258).trans ((congrArg (fun b => b.get .r14) k66).trans ((congrArg (fun b => b.get .r14) k63).trans ((k60 .r14 (by decide)).trans r13)))))),
        ((k263 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k261).trans ((congrArg (fun b => b.get .r15) k258).trans ((congrArg (fun b => b.get .r15) k66).trans ((congrArg (fun b => b.get .r15) k63).trans ((k60 .r15 (by decide)).trans r14))))))⟩,((congrArg Mem.read m263).trans ((congrArg Mem.read m261).trans ((congrArg Mem.read m258).trans ((congrArg Mem.read m66).trans ((congrArg Mem.read m63).trans ((congrArg Mem.read m60).trans mem)))))),(p60.join (p63.join (p66.join (p258.join (p261.join p263)))))⟩
  · rw [status,ite_eq_right (Nat.not_le.mpr hp),ite_eq_left (Nat.lt_of_not_ge fits),Lantern.Proofs.BeaconStateCopy.report,ite_eq_right fits]
    obtain ⟨s261,E258⟩ : ∃ t, t = step i758 s258 := ⟨_,rfl⟩
    have L258 : s258.regs.get .rdx = addr (a.out) := by rw [((congrArg (fun b => b.get .rdx) k66).trans ((congrArg (fun b => b.get .rdx) k63).trans ((k60 .rdx (by decide)).trans r2)))]
    have A258 : accessOf i758 s258 = [⟨false,addr (a.out),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i758,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
      simpa [addr,BitVec.add_assoc] using L258
    have p258 := atom ha h258 (op:=i758) rfl (by change 261 ≤ 278;decide) E258 rfl rfl rfl (.read (a.out)) A258
    obtain ⟨T258,F258,k258⟩ := i758Write h258.atPc E258
    obtain ⟨h261,m258⟩ := h258.same T258
    obtain ⟨s266,E261⟩ : ∃ t, t = step i761 s261 := ⟨_,rfl⟩
    have p261 := atom ha h261 (op:=i761) rfl (by change 263 ≤ 278;decide) E261 rfl rfl rfl .none rfl
    have flag261 : Cc.eval .b s261.flags = true := by
      rw [F258,ccBelow,L258,h258.readSpan ha he (header he) he.capacity,((congrArg (fun b => b.get .r8) k66).trans ((congrArg (fun b => b.get .r8) k63).trans ((k60 .r8 (by decide)).trans r4)))]
      exact decide_eq_true (by rw [BitVec.lt_def,addrNat (capLt he),addrNat hp];exact Nat.lt_of_not_ge fits)
    obtain ⟨T261,k261,_⟩ := jump761 ha h261.atPc h261.guard E261 true flag261
    obtain ⟨h266,m261⟩ := h261.same T261
    obtain ⟨s271,E266⟩ : ∃ t, t = step i766 s266 := ⟨_,rfl⟩
    have p266 := atom ha h266 (op:=i766) rfl (by change 271 ≤ 278;decide) E266 rfl rfl rfl .none rfl
    obtain ⟨T266,U266,k266⟩ := i766Write h266.atPc E266
    obtain ⟨h271,m266⟩ := h266.same T266
    have v266 : s271.regs.get .rax = addr (1) := by rw [U266] <;> rfl
    exact ⟨s271,⟨h271,v266,((k266 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k261).trans ((congrArg (fun b => b.get .rbx) k258).trans ((congrArg (fun b => b.get .rbx) k66).trans ((congrArg (fun b => b.get .rbx) k63).trans ((k60 .rbx (by decide)).trans r9)))))),
        ((k266 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k261).trans ((congrArg (fun b => b.get .rbp) k258).trans ((congrArg (fun b => b.get .rbp) k66).trans ((congrArg (fun b => b.get .rbp) k63).trans ((k60 .rbp (by decide)).trans r10)))))),
        ((k266 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k261).trans ((congrArg (fun b => b.get .r12) k258).trans ((congrArg (fun b => b.get .r12) k66).trans ((congrArg (fun b => b.get .r12) k63).trans ((k60 .r12 (by decide)).trans r11)))))),
        ((k266 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k261).trans ((congrArg (fun b => b.get .r13) k258).trans ((congrArg (fun b => b.get .r13) k66).trans ((congrArg (fun b => b.get .r13) k63).trans ((k60 .r13 (by decide)).trans r12)))))),
        ((k266 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k261).trans ((congrArg (fun b => b.get .r14) k258).trans ((congrArg (fun b => b.get .r14) k66).trans ((congrArg (fun b => b.get .r14) k63).trans ((k60 .r14 (by decide)).trans r13)))))),
        ((k266 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k261).trans ((congrArg (fun b => b.get .r15) k258).trans ((congrArg (fun b => b.get .r15) k66).trans ((congrArg (fun b => b.get .r15) k63).trans ((k60 .r15 (by decide)).trans r14))))))⟩,((congrArg Mem.read m266).trans ((congrArg Mem.read m261).trans ((congrArg Mem.read m258).trans ((congrArg Mem.read m66).trans ((congrArg Mem.read m63).trans ((congrArg Mem.read m60).trans mem)))))),(p60.join (p63.join (p66.join (p258.join (p261.join p266)))))⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s}, Stable m a b → (backend e m a).failed b s →
      ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = b ∧
        (backend e m a).segment s t (overflow .x86_64) := by
  intro b s272 _stable hs
  obtain ⟨h272,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s277,E272⟩ : ∃ t, t = step i48 s272 := ⟨_,rfl⟩
  have p272 := atom ha h272 (op:=i48) rfl (by change 277 ≤ 278;decide) E272 rfl rfl rfl .none rfl
  obtain ⟨T272,U272,k272⟩ := i48Write h272.atPc E272
  obtain ⟨h277,m272⟩ := h272.same T272
  have v272 : s277.regs.get .rax = addr (4) := by rw [U272] <;> rfl
  exact ⟨s277,⟨h277,v272,((k272 .rbx (by decide)).trans r9),
      ((k272 .rbp (by decide)).trans r10),
      ((k272 .r12 (by decide)).trans r11),
      ((k272 .r13 (by decide)).trans r12),
      ((k272 .r14 (by decide)).trans r13),
      ((k272 .r15 (by decide)).trans r14)⟩,((congrArg Mem.read m272).trans mem),p272⟩

end Lantern.X86_64.BeaconStateCopy
