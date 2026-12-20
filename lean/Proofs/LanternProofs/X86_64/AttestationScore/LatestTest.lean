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

theorem blockLatestTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).latestTest i n w s →
    ∃ t, (if latest m a i = missing then (backend e m a).nextV i n w t else (backend e m a).modeTest i n w (latest m a i) t) ∧ (backend e m a).segment s t (ticksLatestTest a i .x86_64) := by
  intro s74 i n w hi hs
  obtain ⟨h74,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s78,E74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  have L74 : s74.regs.get .rcx + 8 = addr (member a i+8) := by rw [arg2] <;> exact addrPlus _ 8
  have A74 : accessOf i74 s74 = [⟨false,addr (member a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i74,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L74
  have p74 := atom ha h74 (op:=i74) rfl (by change 78 ≤ 306;decide) E74 rfl rfl rfl (.read (member a i+8)) A74
  obtain ⟨T74,U74,k74⟩ := i74Write h74.atPc E74
  obtain ⟨h78,m74⟩ := h74.same T74
  have v74 : s78.regs.get .rax = addr (latest m a i) := by rw [U74,L74,h74.read ha he (he.memberWord (k:=8) (by omega) (by simp)) (rfl)] <;> rfl
  obtain ⟨s82,E78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  have p78 := atom ha h78 (op:=i78) rfl (by change 82 ≤ 306;decide) E78 rfl rfl rfl .none rfl
  obtain ⟨T78,F78,k78⟩ := i78Write h78.atPc E78
  obtain ⟨h82,m78⟩ := h78.same T78
  have hx : latest m a i < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (latest m a i) = addr (missing) ↔ latest m a i = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : latest m a i = missing
  · simp only [ite_eq_left ok]
    have same : addr (latest m a i) = addr (missing) := hh.mpr ok
    obtain ⟨s270,E82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
    have p82 := atom ha h82 (op:=i82) rfl (by change 88 ≤ 306;decide) E82 rfl rfl rfl .none rfl
    have flag82 : Cc.eval .e s82.flags = true := by
      rw [F78,v74,show (18446744073709551615 : Val) = addr missing from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T82,k82,_⟩ := jump82 ha h82.atPc h82.guard E82 true flag82
    obtain ⟨h270,m82⟩ := h82.same T82
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k82).trans ((congrArg (fun b => b.get .rsi) k78).trans ((k74 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k82).trans ((congrArg (fun b => b.get .rdx) k78).trans ((k74 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k82).trans ((congrArg (fun b => b.get .rcx) k78).trans ((k74 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k82).trans ((congrArg (fun b => b.get .r8) k78).trans ((k74 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k82).trans ((congrArg (fun b => b.get .r9) k78).trans ((k74 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k82).trans ((congrArg (fun b => b.get .r10) k78).trans ((k74 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k82).trans ((congrArg (fun b => b.get .r11) k78).trans ((k74 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbx) k82).trans ((congrArg (fun b => b.get .rbx) k78).trans ((k74 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k82).trans ((congrArg (fun b => b.get .rbp) k78).trans ((k74 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k82).trans ((congrArg (fun b => b.get .r12) k78).trans ((k74 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k82).trans ((congrArg (fun b => b.get .r13) k78).trans ((k74 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k82).trans ((congrArg (fun b => b.get .r14) k78).trans ((k74 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k82).trans ((congrArg (fun b => b.get .r15) k78).trans ((k74 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m82).trans ((congrArg Mem.read m78).trans ((congrArg Mem.read m74).trans mem)))⟩,
      (p74.join (p78.join p82))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (latest m a i) = addr (missing) := fun eq => ok (hh.mp eq)
    obtain ⟨s88,E82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
    have p82 := atom ha h82 (op:=i82) rfl (by change 88 ≤ 306;decide) E82 rfl rfl rfl .none rfl
    have flag82 : Cc.eval .e s82.flags = false := by
      rw [F78,v74,show (18446744073709551615 : Val) = addr missing from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T82,k82,_⟩ := jump82 ha h82.atPc h82.guard E82 false flag82
    obtain ⟨h88,m82⟩ := h82.same T82
    exact ⟨s88,⟨h88,
        ((congrArg (fun b => b.get .rsi) k82).trans ((congrArg (fun b => b.get .rsi) k78).trans ((k74 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k82).trans ((congrArg (fun b => b.get .rdx) k78).trans ((k74 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k82).trans ((congrArg (fun b => b.get .rcx) k78).trans ((k74 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k82).trans ((congrArg (fun b => b.get .r8) k78).trans ((k74 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k82).trans ((congrArg (fun b => b.get .r9) k78).trans ((k74 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k82).trans ((congrArg (fun b => b.get .r10) k78).trans ((k74 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k82).trans ((congrArg (fun b => b.get .r11) k78).trans ((k74 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k82).trans ((congrArg (fun b => b.get .rax) k78).trans v74)),
        ((congrArg (fun b => b.get .rbx) k82).trans ((congrArg (fun b => b.get .rbx) k78).trans ((k74 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k82).trans ((congrArg (fun b => b.get .rbp) k78).trans ((k74 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k82).trans ((congrArg (fun b => b.get .r12) k78).trans ((k74 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k82).trans ((congrArg (fun b => b.get .r13) k78).trans ((k74 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k82).trans ((congrArg (fun b => b.get .r14) k78).trans ((k74 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k82).trans ((congrArg (fun b => b.get .r15) k78).trans ((k74 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m82).trans ((congrArg Mem.read m78).trans ((congrArg Mem.read m74).trans mem)))⟩,
      (p74.join (p78.join p82))⟩

end Lantern.X86_64.AttestationScore
