import LanternProofs.AttestationScore.Backend
import LanternProofs.X86_64.AttestationScore.Frame
namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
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

theorem blockParentTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).parentTest i n w j s →
    ∃ t, (if payloadParent m a j = missing then (backend e m a).slotTest i n w j t else (backend e m a).parentStatus i n w j (payloadParent m a j) t) ∧ (backend e m a).segment s t (ticksParentTest a j .x86_64) := by
  intro s108 i n w j hi hj hs
  obtain ⟨h108,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s115,E108⟩ : ∃ t, t = step i108 s108 := ⟨_,rfl⟩
  have L108 : s108.regs.get .rax + 264 = addr (node a j+264) := by rw [arg7] <;> exact addrPlus _ 264
  have A108 : accessOf i108 s108 = [⟨false,addr (node a j+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L108
  have p108 := atom ha h108 (op:=i108) rfl (by change 115 ≤ 306;decide) E108 rfl rfl rfl (.read (node a j+264)) A108
  obtain ⟨T108,U108,k108⟩ := i108Write h108.atPc E108
  obtain ⟨h115,m108⟩ := h108.same T108
  have v108 : s115.regs.get .rdi = addr (payloadParent m a j) := by rw [U108,L108,h108.read ha he (he.nodeWord hj (by simp)) (rfl)] <;> rfl
  obtain ⟨s119,E115⟩ : ∃ t, t = step i115 s115 := ⟨_,rfl⟩
  have p115 := atom ha h115 (op:=i115) rfl (by change 119 ≤ 306;decide) E115 rfl rfl rfl .none rfl
  obtain ⟨T115,F115,k115⟩ := i115Write h115.atPc E115
  obtain ⟨h119,m115⟩ := h115.same T115
  have hx : payloadParent m a j < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (payloadParent m a j) = addr (missing) ↔ payloadParent m a j = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : payloadParent m a j = missing
  · simp only [ite_eq_left ok]
    have same : addr (payloadParent m a j) = addr (missing) := hh.mpr ok
    obtain ⟨s144,E119⟩ : ∃ t, t = step i119 s119 := ⟨_,rfl⟩
    have p119 := atom ha h119 (op:=i119) rfl (by change 121 ≤ 306;decide) E119 rfl rfl rfl .none rfl
    have flag119 : Cc.eval .e s119.flags = true := by
      rw [F115,v108,show (18446744073709551615 : Val) = addr missing from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T119,k119,_⟩ := jump119 ha h119.atPc h119.guard E119 true flag119
    obtain ⟨h144,m119⟩ := h119.same T119
    exact ⟨s144,⟨h144,
        ((congrArg (fun b => b.get .rsi) k119).trans ((congrArg (fun b => b.get .rsi) k115).trans ((k108 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k119).trans ((congrArg (fun b => b.get .rdx) k115).trans ((k108 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k119).trans ((congrArg (fun b => b.get .rcx) k115).trans ((k108 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k119).trans ((congrArg (fun b => b.get .r8) k115).trans ((k108 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k119).trans ((congrArg (fun b => b.get .r9) k115).trans ((k108 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k119).trans ((congrArg (fun b => b.get .r10) k115).trans ((k108 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k119).trans ((congrArg (fun b => b.get .r11) k115).trans ((k108 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k119).trans ((congrArg (fun b => b.get .rax) k115).trans ((k108 .rax (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbx) k119).trans ((congrArg (fun b => b.get .rbx) k115).trans ((k108 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k119).trans ((congrArg (fun b => b.get .rbp) k115).trans ((k108 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k119).trans ((congrArg (fun b => b.get .r12) k115).trans ((k108 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k119).trans ((congrArg (fun b => b.get .r13) k115).trans ((k108 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k119).trans ((congrArg (fun b => b.get .r14) k115).trans ((k108 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k119).trans ((congrArg (fun b => b.get .r15) k115).trans ((k108 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m119).trans ((congrArg Mem.read m115).trans ((congrArg Mem.read m108).trans mem)))⟩,
      (p108.join (p115.join p119))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (payloadParent m a j) = addr (missing) := fun eq => ok (hh.mp eq)
    obtain ⟨s121,E119⟩ : ∃ t, t = step i119 s119 := ⟨_,rfl⟩
    have p119 := atom ha h119 (op:=i119) rfl (by change 121 ≤ 306;decide) E119 rfl rfl rfl .none rfl
    have flag119 : Cc.eval .e s119.flags = false := by
      rw [F115,v108,show (18446744073709551615 : Val) = addr missing from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T119,k119,_⟩ := jump119 ha h119.atPc h119.guard E119 false flag119
    obtain ⟨h121,m119⟩ := h119.same T119
    exact ⟨s121,⟨h121,
        ((congrArg (fun b => b.get .rsi) k119).trans ((congrArg (fun b => b.get .rsi) k115).trans ((k108 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k119).trans ((congrArg (fun b => b.get .rdx) k115).trans ((k108 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k119).trans ((congrArg (fun b => b.get .rcx) k115).trans ((k108 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k119).trans ((congrArg (fun b => b.get .r8) k115).trans ((k108 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k119).trans ((congrArg (fun b => b.get .r9) k115).trans ((k108 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k119).trans ((congrArg (fun b => b.get .r10) k115).trans ((k108 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k119).trans ((congrArg (fun b => b.get .r11) k115).trans ((k108 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k119).trans ((congrArg (fun b => b.get .rax) k115).trans ((k108 .rax (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rdi) k119).trans ((congrArg (fun b => b.get .rdi) k115).trans v108)),
        ((congrArg (fun b => b.get .rbx) k119).trans ((congrArg (fun b => b.get .rbx) k115).trans ((k108 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k119).trans ((congrArg (fun b => b.get .rbp) k115).trans ((k108 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k119).trans ((congrArg (fun b => b.get .r12) k115).trans ((k108 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k119).trans ((congrArg (fun b => b.get .r13) k115).trans ((k108 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k119).trans ((congrArg (fun b => b.get .r14) k115).trans ((k108 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k119).trans ((congrArg (fun b => b.get .r15) k115).trans ((k108 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m119).trans ((congrArg Mem.read m115).trans ((congrArg Mem.read m108).trans mem)))⟩,
      (p108.join (p115.join p119))⟩

end Lantern.X86_64.AttestationScore
