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

theorem blockSelect (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).select i n w s →
    ∃ t, (if active m a i = 1 then (backend e m a).latestTest i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksSelect a i .x86_64) := by
  intro s56 i n w hi hs
  obtain ⟨h56,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 3 = addr (active m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s60,E56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  have L56 : s56.regs.get .rcx + 24 = addr (member a i+24) := by rw [arg2] <;> exact addrPlus _ 24
  have A56 : accessOf i56 s56 = [⟨false,addr (member a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L56
  have p56 := atom ha h56 (op:=i56) rfl (by change 60 ≤ 306;decide) E56 rfl rfl rfl (.read (member a i+24)) A56
  obtain ⟨T56,U56,k56⟩ := i56Write h56.atPc E56
  obtain ⟨h60,m56⟩ := h56.same T56
  have v56 : s60.regs.get .rax = addr (u64At m (member a i+24)) := by rw [U56,L56,h56.read ha he (he.memberWord (k:=24) (by omega) (by simp)) (rfl)] <;> rfl
  obtain ⟨s64,E60⟩ : ∃ t, t = step i60 s60 := ⟨_,rfl⟩
  have p60 := atom ha h60 (op:=i60) rfl (by change 64 ≤ 306;decide) E60 rfl rfl rfl .none rfl
  obtain ⟨T60,U60,k60⟩ := i60Write h60.atPc E60
  obtain ⟨h64,m60⟩ := h60.same T60
  have v60 : s64.regs.get .rax = addr (active m a i) := by rw [U60,v56,show (3 : Val) = addr 3 from rfl,bits] <;> rfl
  obtain ⟨s68,E64⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  have p64 := atom ha h64 (op:=i64) rfl (by change 68 ≤ 306;decide) E64 rfl rfl rfl .none rfl
  obtain ⟨T64,F64,k64⟩ := i64Write h64.atPc E64
  obtain ⟨h68,m64⟩ := h64.same T64
  have hx : active m a i < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 1 < cap := by decide
  have hh : addr (active m a i) = addr (1) ↔ active m a i = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : active m a i = 1
  · simp only [ite_eq_left ok]
    have same : addr (active m a i) = addr (1) := hh.mpr ok
    obtain ⟨s74,E68⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
    have p68 := atom ha h68 (op:=i68) rfl (by change 74 ≤ 306;decide) E68 rfl rfl rfl .none rfl
    have flag68 : Cc.eval .ne s68.flags = false := by
      rw [F64,v60,show (1 : Val) = addr 1 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T68,k68,_⟩ := jump68 ha h68.atPc h68.guard E68 false flag68
    obtain ⟨h74,m68⟩ := h68.same T68
    exact ⟨s74,⟨h74,
        ((congrArg (fun b => b.get .rsi) k68).trans ((congrArg (fun b => b.get .rsi) k64).trans ((k60 .rsi (by decide)).trans ((k56 .rsi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rdx) k68).trans ((congrArg (fun b => b.get .rdx) k64).trans ((k60 .rdx (by decide)).trans ((k56 .rdx (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rcx) k68).trans ((congrArg (fun b => b.get .rcx) k64).trans ((k60 .rcx (by decide)).trans ((k56 .rcx (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r8) k68).trans ((congrArg (fun b => b.get .r8) k64).trans ((k60 .r8 (by decide)).trans ((k56 .r8 (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r9) k68).trans ((congrArg (fun b => b.get .r9) k64).trans ((k60 .r9 (by decide)).trans ((k56 .r9 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r10) k68).trans ((congrArg (fun b => b.get .r10) k64).trans ((k60 .r10 (by decide)).trans ((k56 .r10 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r11) k68).trans ((congrArg (fun b => b.get .r11) k64).trans ((k60 .r11 (by decide)).trans ((k56 .r11 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rbx) k68).trans ((congrArg (fun b => b.get .rbx) k64).trans ((k60 .rbx (by decide)).trans ((k56 .rbx (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbp) k68).trans ((congrArg (fun b => b.get .rbp) k64).trans ((k60 .rbp (by decide)).trans ((k56 .rbp (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r12) k68).trans ((congrArg (fun b => b.get .r12) k64).trans ((k60 .r12 (by decide)).trans ((k56 .r12 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r13) k68).trans ((congrArg (fun b => b.get .r13) k64).trans ((k60 .r13 (by decide)).trans ((k56 .r13 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r14) k68).trans ((congrArg (fun b => b.get .r14) k64).trans ((k60 .r14 (by decide)).trans ((k56 .r14 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r15) k68).trans ((congrArg (fun b => b.get .r15) k64).trans ((k60 .r15 (by decide)).trans ((k56 .r15 (by decide)).trans arg12)))),
        ((congrArg Mem.read m68).trans ((congrArg Mem.read m64).trans ((congrArg Mem.read m60).trans ((congrArg Mem.read m56).trans mem))))⟩,
      (p56.join (p60.join (p64.join p68)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (active m a i) = addr (1) := fun eq => ok (hh.mp eq)
    obtain ⟨s270,E68⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
    have p68 := atom ha h68 (op:=i68) rfl (by change 74 ≤ 306;decide) E68 rfl rfl rfl .none rfl
    have flag68 : Cc.eval .ne s68.flags = true := by
      rw [F64,v60,show (1 : Val) = addr 1 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T68,k68,_⟩ := jump68 ha h68.atPc h68.guard E68 true flag68
    obtain ⟨h270,m68⟩ := h68.same T68
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k68).trans ((congrArg (fun b => b.get .rsi) k64).trans ((k60 .rsi (by decide)).trans ((k56 .rsi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rdx) k68).trans ((congrArg (fun b => b.get .rdx) k64).trans ((k60 .rdx (by decide)).trans ((k56 .rdx (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rcx) k68).trans ((congrArg (fun b => b.get .rcx) k64).trans ((k60 .rcx (by decide)).trans ((k56 .rcx (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r8) k68).trans ((congrArg (fun b => b.get .r8) k64).trans ((k60 .r8 (by decide)).trans ((k56 .r8 (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r9) k68).trans ((congrArg (fun b => b.get .r9) k64).trans ((k60 .r9 (by decide)).trans ((k56 .r9 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r10) k68).trans ((congrArg (fun b => b.get .r10) k64).trans ((k60 .r10 (by decide)).trans ((k56 .r10 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r11) k68).trans ((congrArg (fun b => b.get .r11) k64).trans ((k60 .r11 (by decide)).trans ((k56 .r11 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rbx) k68).trans ((congrArg (fun b => b.get .rbx) k64).trans ((k60 .rbx (by decide)).trans ((k56 .rbx (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbp) k68).trans ((congrArg (fun b => b.get .rbp) k64).trans ((k60 .rbp (by decide)).trans ((k56 .rbp (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r12) k68).trans ((congrArg (fun b => b.get .r12) k64).trans ((k60 .r12 (by decide)).trans ((k56 .r12 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r13) k68).trans ((congrArg (fun b => b.get .r13) k64).trans ((k60 .r13 (by decide)).trans ((k56 .r13 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r14) k68).trans ((congrArg (fun b => b.get .r14) k64).trans ((k60 .r14 (by decide)).trans ((k56 .r14 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r15) k68).trans ((congrArg (fun b => b.get .r15) k64).trans ((k60 .r15 (by decide)).trans ((k56 .r15 (by decide)).trans arg12)))),
        ((congrArg Mem.read m68).trans ((congrArg Mem.read m64).trans ((congrArg Mem.read m60).trans ((congrArg Mem.read m56).trans mem))))⟩,
      (p56.join (p60.join (p64.join p68)))⟩

end Lantern.X86_64.AttestationScore
