import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (if a.floor ≤ a.available then (backend e m a).floorOk t else (backend e m a).failed t) ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.first a .x86_64) := by
  intro s0  hs
  obtain ⟨h0,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s7,E0⟩ : ∃ t, t = step (i0 (displacement e a)) s0 := ⟨_,rfl⟩
  have p0 := atom ha h0 (op:=i0 (displacement e a)) rfl (by change 7 ≤ 265;decide) E0 rfl rfl rfl .none rfl
  obtain ⟨T0,U0,k0⟩ := addressWrite _ h0.atPc E0
  obtain ⟨h7,m0⟩ := h0.same T0
  have v0 : s7.regs.get .r10 = addr a.table := by
    rw [U0,h0.atPc.pc,show addr 0 = 0#64 from rfl,BitVec.add_zero,displacement];bv_omega
  obtain ⟨s10,E7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have L7 : s7.regs.get .rdx = addr (a.scratch) := by rw [((k0 .rdx (by decide)).trans arg2)]
  have A7 : accessOf i7 s7 = [⟨false,addr (a.scratch),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L7
  have p7 := atom ha h7 (op:=i7) rfl (by change 10 ≤ 265;decide) E7 rfl rfl rfl (.read (a.scratch)) A7
  obtain ⟨T7,U7,k7⟩ := i7Write h7.atPc E7
  obtain ⟨h10,m7⟩ := h7.same T7
  have v7 : s10.regs.get .r9 = addr (a.available) := by rw [U7,L7,h7.read ha he (he.scratchWord) (he.scratchSize)] <;> rfl
  obtain ⟨s13,E10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
  have L10 : s10.regs.get .rcx = addr (a.extra) := by rw [((k7 .rcx (by decide)).trans ((k0 .rcx (by decide)).trans arg3))]
  have A10 : accessOf i10 s10 = [⟨false,addr (a.extra),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L10
  have p10 := atom ha h10 (op:=i10) rfl (by change 13 ≤ 265;decide) E10 rfl rfl rfl (.read (a.extra)) A10
  obtain ⟨T10,U10,k10⟩ := i10Write h10.atPc E10
  obtain ⟨h13,m10⟩ := h10.same T10
  have v10 : s13.regs.get .rax = addr (a.floor) := by rw [U10,L10,h10.read ha he (he.extraWord) (he.floorEq)] <;> rfl
  obtain ⟨s16,E13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have p13 := atom ha h13 (op:=i13) rfl (by change 16 ≤ 265;decide) E13 rfl rfl rfl .none rfl
  obtain ⟨T13,F13,k13⟩ := i13Write h13.atPc E13
  obtain ⟨h16,m13⟩ := h13.same T13
  by_cases ok : a.floor ≤ a.available
  · simp only [ite_eq_left ok]
    obtain ⟨s22,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
    have p16 := atom ha h16 (op:=i16) rfl (by change 22 ≤ 265;decide) E16 rfl rfl rfl .none rfl
    have flag16 : Cc.eval .b s16.flags = false := by
      rw [F13,((k10 .r9 (by decide)).trans v7),v10,below _ _ (he.availableLt) (he.floorLt)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T16,k16,_⟩ := jump16 ha h16.atPc h16.guard E16 false flag16
    obtain ⟨h22,m16⟩ := h16.same T16
    exact ⟨s22,⟨h22,
        ((congrArg (fun b => b.get .rdi) k16).trans ((congrArg (fun b => b.get .rdi) k13).trans ((k10 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans ((k0 .rdi (by decide)).trans arg0))))),
        ((congrArg (fun b => b.get .r8) k16).trans ((congrArg (fun b => b.get .r8) k13).trans ((k10 .r8 (by decide)).trans ((k7 .r8 (by decide)).trans ((k0 .r8 (by decide)).trans arg4))))),
        ((congrArg (fun b => b.get .r10) k16).trans ((congrArg (fun b => b.get .r10) k13).trans ((k10 .r10 (by decide)).trans ((k7 .r10 (by decide)).trans v0)))),
        ((congrArg (fun b => b.get .r9) k16).trans ((congrArg (fun b => b.get .r9) k13).trans ((k10 .r9 (by decide)).trans v7))),
        ((congrArg (fun b => b.get .rsi) k16).trans ((congrArg (fun b => b.get .rsi) k13).trans ((k10 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans ((k0 .rsi (by decide)).trans arg1))))),
        ((congrArg (fun b => b.get .rbx) k16).trans ((congrArg (fun b => b.get .rbx) k13).trans ((k10 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans ((k0 .rbx (by decide)).trans arg5))))),
        ((congrArg (fun b => b.get .rbp) k16).trans ((congrArg (fun b => b.get .rbp) k13).trans ((k10 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans ((k0 .rbp (by decide)).trans arg6))))),
        ((congrArg (fun b => b.get .r12) k16).trans ((congrArg (fun b => b.get .r12) k13).trans ((k10 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans ((k0 .r12 (by decide)).trans arg7))))),
        ((congrArg (fun b => b.get .r13) k16).trans ((congrArg (fun b => b.get .r13) k13).trans ((k10 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans ((k0 .r13 (by decide)).trans arg8))))),
        ((congrArg (fun b => b.get .r14) k16).trans ((congrArg (fun b => b.get .r14) k13).trans ((k10 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans ((k0 .r14 (by decide)).trans arg9))))),
        ((congrArg (fun b => b.get .r15) k16).trans ((congrArg (fun b => b.get .r15) k13).trans ((k10 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans ((k0 .r15 (by decide)).trans arg10))))),
        ((congrArg Mem.read m16).trans ((congrArg Mem.read m13).trans ((congrArg Mem.read m10).trans ((congrArg Mem.read m7).trans ((congrArg Mem.read m0).trans mem)))))⟩,
      (p0.join (p7.join (p10.join (p13.join p16))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s259,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
    have p16 := atom ha h16 (op:=i16) rfl (by change 22 ≤ 265;decide) E16 rfl rfl rfl .none rfl
    have flag16 : Cc.eval .b s16.flags = true := by
      rw [F13,((k10 .r9 (by decide)).trans v7),v10,below _ _ (he.availableLt) (he.floorLt)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T16,k16,_⟩ := jump16 ha h16.atPc h16.guard E16 true flag16
    obtain ⟨h259,m16⟩ := h16.same T16
    exact ⟨s259,⟨h259,
        ((congrArg (fun b => b.get .rbx) k16).trans ((congrArg (fun b => b.get .rbx) k13).trans ((k10 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans ((k0 .rbx (by decide)).trans arg5))))),
        ((congrArg (fun b => b.get .rbp) k16).trans ((congrArg (fun b => b.get .rbp) k13).trans ((k10 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans ((k0 .rbp (by decide)).trans arg6))))),
        ((congrArg (fun b => b.get .r12) k16).trans ((congrArg (fun b => b.get .r12) k13).trans ((k10 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans ((k0 .r12 (by decide)).trans arg7))))),
        ((congrArg (fun b => b.get .r13) k16).trans ((congrArg (fun b => b.get .r13) k13).trans ((k10 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans ((k0 .r13 (by decide)).trans arg8))))),
        ((congrArg (fun b => b.get .r14) k16).trans ((congrArg (fun b => b.get .r14) k13).trans ((k10 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans ((k0 .r14 (by decide)).trans arg9))))),
        ((congrArg (fun b => b.get .r15) k16).trans ((congrArg (fun b => b.get .r15) k13).trans ((k10 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans ((k0 .r15 (by decide)).trans arg10))))),
        ((congrArg Mem.read m16).trans ((congrArg Mem.read m13).trans ((congrArg Mem.read m10).trans ((congrArg Mem.read m7).trans ((congrArg Mem.read m0).trans mem)))))⟩,
      (p0.join (p7.join (p10.join (p13.join p16))))⟩

end Lantern.X86_64.SlotsRoom
