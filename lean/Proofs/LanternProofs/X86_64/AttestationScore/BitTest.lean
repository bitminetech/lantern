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

theorem blockBitTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).bitTest i n w j s →
    ∃ t, (if present m a i = 0 then (backend e m a).setEmpty i n w j t else (backend e m a).fullTest i n w j t) ∧ (backend e m a).segment s t (ticksBitTest a i .x86_64) := by
  intro s153 i n w j hi hj hs
  obtain ⟨h153,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 8 = addr (present m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s157,E153⟩ : ∃ t, t = step i153 s153 := ⟨_,rfl⟩
  have L153 : s153.regs.get .rcx + 24 = addr (member a i+24) := by rw [arg2] <;> exact addrPlus _ 24
  have A153 : accessOf i153 s153 = [⟨false,addr (member a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i153,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L153
  have p153 := atom ha h153 (op:=i153) rfl (by change 157 ≤ 306;decide) E153 rfl rfl rfl (.read (member a i+24)) A153
  obtain ⟨T153,U153,k153⟩ := i153Write h153.atPc E153
  obtain ⟨h157,m153⟩ := h153.same T153
  have v153 : s157.regs.get .rdi = addr (u64At m (member a i+24)) := by rw [U153,L153,h153.read ha he (he.memberWord (k:=24) (by omega) (by simp)) (rfl)] <;> rfl
  obtain ⟨s161,E157⟩ : ∃ t, t = step i157 s157 := ⟨_,rfl⟩
  have p157 := atom ha h157 (op:=i157) rfl (by change 161 ≤ 306;decide) E157 rfl rfl rfl .none rfl
  obtain ⟨T157,U157,k157⟩ := i157Write h157.atPc E157
  obtain ⟨h161,m157⟩ := h157.same T157
  have v157 : s161.regs.get .rdi = addr (present m a i) := by rw [U157,v153,show (8 : Val) = addr 8 from rfl,bits] <;> rfl
  obtain ⟨s165,E161⟩ : ∃ t, t = step i161 s161 := ⟨_,rfl⟩
  have p161 := atom ha h161 (op:=i161) rfl (by change 165 ≤ 306;decide) E161 rfl rfl rfl .none rfl
  obtain ⟨T161,F161,k161⟩ := i161Write h161.atPc E161
  obtain ⟨h165,m161⟩ := h161.same T161
  have hx : present m a i < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 0 < cap := by decide
  have hh : addr (present m a i) = addr (0) ↔ present m a i = 0 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : present m a i = 0
  · simp only [ite_eq_left ok]
    have same : addr (present m a i) = addr (0) := hh.mpr ok
    obtain ⟨s187,E165⟩ : ∃ t, t = step i165 s165 := ⟨_,rfl⟩
    have p165 := atom ha h165 (op:=i165) rfl (by change 167 ≤ 306;decide) E165 rfl rfl rfl .none rfl
    have flag165 : Cc.eval .e s165.flags = true := by
      rw [F161,v157,show (0 : Val) = addr 0 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T165,k165,_⟩ := jump165 ha h165.atPc h165.guard E165 true flag165
    obtain ⟨h187,m165⟩ := h165.same T165
    exact ⟨s187,⟨h187,
        ((congrArg (fun b => b.get .rsi) k165).trans ((congrArg (fun b => b.get .rsi) k161).trans ((k157 .rsi (by decide)).trans ((k153 .rsi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rdx) k165).trans ((congrArg (fun b => b.get .rdx) k161).trans ((k157 .rdx (by decide)).trans ((k153 .rdx (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rcx) k165).trans ((congrArg (fun b => b.get .rcx) k161).trans ((k157 .rcx (by decide)).trans ((k153 .rcx (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r8) k165).trans ((congrArg (fun b => b.get .r8) k161).trans ((k157 .r8 (by decide)).trans ((k153 .r8 (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r9) k165).trans ((congrArg (fun b => b.get .r9) k161).trans ((k157 .r9 (by decide)).trans ((k153 .r9 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r10) k165).trans ((congrArg (fun b => b.get .r10) k161).trans ((k157 .r10 (by decide)).trans ((k153 .r10 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r11) k165).trans ((congrArg (fun b => b.get .r11) k161).trans ((k157 .r11 (by decide)).trans ((k153 .r11 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rax) k165).trans ((congrArg (fun b => b.get .rax) k161).trans ((k157 .rax (by decide)).trans ((k153 .rax (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbx) k165).trans ((congrArg (fun b => b.get .rbx) k161).trans ((k157 .rbx (by decide)).trans ((k153 .rbx (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .rbp) k165).trans ((congrArg (fun b => b.get .rbp) k161).trans ((k157 .rbp (by decide)).trans ((k153 .rbp (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r12) k165).trans ((congrArg (fun b => b.get .r12) k161).trans ((k157 .r12 (by decide)).trans ((k153 .r12 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r13) k165).trans ((congrArg (fun b => b.get .r13) k161).trans ((k157 .r13 (by decide)).trans ((k153 .r13 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r14) k165).trans ((congrArg (fun b => b.get .r14) k161).trans ((k157 .r14 (by decide)).trans ((k153 .r14 (by decide)).trans arg12)))),
        ((congrArg (fun b => b.get .r15) k165).trans ((congrArg (fun b => b.get .r15) k161).trans ((k157 .r15 (by decide)).trans ((k153 .r15 (by decide)).trans arg13)))),
        ((congrArg Mem.read m165).trans ((congrArg Mem.read m161).trans ((congrArg Mem.read m157).trans ((congrArg Mem.read m153).trans mem))))⟩,
      (p153.join (p157.join (p161.join p165)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (present m a i) = addr (0) := fun eq => ok (hh.mp eq)
    obtain ⟨s167,E165⟩ : ∃ t, t = step i165 s165 := ⟨_,rfl⟩
    have p165 := atom ha h165 (op:=i165) rfl (by change 167 ≤ 306;decide) E165 rfl rfl rfl .none rfl
    have flag165 : Cc.eval .e s165.flags = false := by
      rw [F161,v157,show (0 : Val) = addr 0 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T165,k165,_⟩ := jump165 ha h165.atPc h165.guard E165 false flag165
    obtain ⟨h167,m165⟩ := h165.same T165
    exact ⟨s167,⟨h167,
        ((congrArg (fun b => b.get .rsi) k165).trans ((congrArg (fun b => b.get .rsi) k161).trans ((k157 .rsi (by decide)).trans ((k153 .rsi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rdx) k165).trans ((congrArg (fun b => b.get .rdx) k161).trans ((k157 .rdx (by decide)).trans ((k153 .rdx (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rcx) k165).trans ((congrArg (fun b => b.get .rcx) k161).trans ((k157 .rcx (by decide)).trans ((k153 .rcx (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r8) k165).trans ((congrArg (fun b => b.get .r8) k161).trans ((k157 .r8 (by decide)).trans ((k153 .r8 (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r9) k165).trans ((congrArg (fun b => b.get .r9) k161).trans ((k157 .r9 (by decide)).trans ((k153 .r9 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r10) k165).trans ((congrArg (fun b => b.get .r10) k161).trans ((k157 .r10 (by decide)).trans ((k153 .r10 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r11) k165).trans ((congrArg (fun b => b.get .r11) k161).trans ((k157 .r11 (by decide)).trans ((k153 .r11 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rax) k165).trans ((congrArg (fun b => b.get .rax) k161).trans ((k157 .rax (by decide)).trans ((k153 .rax (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbx) k165).trans ((congrArg (fun b => b.get .rbx) k161).trans ((k157 .rbx (by decide)).trans ((k153 .rbx (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .rbp) k165).trans ((congrArg (fun b => b.get .rbp) k161).trans ((k157 .rbp (by decide)).trans ((k153 .rbp (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r12) k165).trans ((congrArg (fun b => b.get .r12) k161).trans ((k157 .r12 (by decide)).trans ((k153 .r12 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r13) k165).trans ((congrArg (fun b => b.get .r13) k161).trans ((k157 .r13 (by decide)).trans ((k153 .r13 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r14) k165).trans ((congrArg (fun b => b.get .r14) k161).trans ((k157 .r14 (by decide)).trans ((k153 .r14 (by decide)).trans arg12)))),
        ((congrArg (fun b => b.get .r15) k165).trans ((congrArg (fun b => b.get .r15) k161).trans ((k157 .r15 (by decide)).trans ((k153 .r15 (by decide)).trans arg13)))),
        ((congrArg Mem.read m165).trans ((congrArg Mem.read m161).trans ((congrArg Mem.read m157).trans ((congrArg Mem.read m153).trans mem))))⟩,
      (p153.join (p157.join (p161.join p165)))⟩

end Lantern.X86_64.AttestationScore
