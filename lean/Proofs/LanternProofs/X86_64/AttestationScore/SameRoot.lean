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

theorem blockSameRoot (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).sameRoot i n w j p s →
    ∃ t, (if j = a.target then (backend e m a).pendingTest i n w p t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksSameRoot a .x86_64) := by
  intro s234 i n w j p hi hj hp hs
  obtain ⟨h234,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,arg14,mem⟩ := hs
  obtain ⟨s237,E234⟩ : ∃ t, t = step i234 s234 := ⟨_,rfl⟩
  have p234 := atom ha h234 (op:=i234) rfl (by change 237 ≤ 306;decide) E234 rfl rfl rfl .none rfl
  obtain ⟨T234,U234,k234⟩ := i234Write h234.atPc E234
  obtain ⟨h237,m234⟩ := h234.same T234
  have v234 : s237.regs.get .rax = addr (offset a j) := by rw [U234,arg7,arg3,show node a j = base a + offset a j from rfl,← addrPlus,show ∀ a b : BitVec 64, a+b-a=b from by intros;bv_omega] <;> rfl
  obtain ⟨s240,E237⟩ : ∃ t, t = step i237 s237 := ⟨_,rfl⟩
  have L237 : s237.regs.get .rsi = addr (a.query+0) := by rw [((k234 .rsi (by decide)).trans arg0)] <;> rfl
  have A237 : accessOf i237 s237 = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i237,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L237
  have p237 := atom ha h237 (op:=i237) rfl (by change 240 ≤ 306;decide) E237 rfl rfl rfl (.read (a.query+0)) A237
  obtain ⟨T237,F237,k237⟩ := i237Write h237.atPc E237
  obtain ⟨h240,m237⟩ := h237.same T237
  have hx : offset a j < cap := he.offsetFit hj
  have hy : offset a a.target < cap := he.offsetFit he.live
  have hh : addr (offset a j) = addr (offset a a.target) ↔ offset a j = offset a a.target := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  rw [offsetEq] at hh
  by_cases ok : j = a.target
  · simp only [ite_eq_left ok]
    have same : addr (offset a j) = addr (offset a a.target) := hh.mpr ok
    obtain ⟨s242,E240⟩ : ∃ t, t = step i240 s240 := ⟨_,rfl⟩
    have p240 := atom ha h240 (op:=i240) rfl (by change 242 ≤ 306;decide) E240 rfl rfl rfl .none rfl
    have flag240 : Cc.eval .ne s240.flags = false := by
      rw [F237,v234,L237,h237.read ha he (he.queryWord (i:=0) (by simp)) (he.requested)];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T240,k240,_⟩ := jump240 ha h240.atPc h240.guard E240 false flag240
    obtain ⟨h242,m240⟩ := h240.same T240
    exact ⟨s242,⟨h242,
        ((congrArg (fun b => b.get .rsi) k240).trans ((congrArg (fun b => b.get .rsi) k237).trans ((k234 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k240).trans ((congrArg (fun b => b.get .rdx) k237).trans ((k234 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k240).trans ((congrArg (fun b => b.get .rcx) k237).trans ((k234 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k240).trans ((congrArg (fun b => b.get .r8) k237).trans ((k234 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k240).trans ((congrArg (fun b => b.get .r9) k237).trans ((k234 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k240).trans ((congrArg (fun b => b.get .r10) k237).trans ((k234 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k240).trans ((congrArg (fun b => b.get .r11) k237).trans ((k234 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rdi) k240).trans ((congrArg (fun b => b.get .rdi) k237).trans ((k234 .rdi (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbx) k240).trans ((congrArg (fun b => b.get .rbx) k237).trans ((k234 .rbx (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .rbp) k240).trans ((congrArg (fun b => b.get .rbp) k237).trans ((k234 .rbp (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r12) k240).trans ((congrArg (fun b => b.get .r12) k237).trans ((k234 .r12 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r13) k240).trans ((congrArg (fun b => b.get .r13) k237).trans ((k234 .r13 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r14) k240).trans ((congrArg (fun b => b.get .r14) k237).trans ((k234 .r14 (by decide)).trans arg13))),
        ((congrArg (fun b => b.get .r15) k240).trans ((congrArg (fun b => b.get .r15) k237).trans ((k234 .r15 (by decide)).trans arg14))),
        ((congrArg Mem.read m240).trans ((congrArg Mem.read m237).trans ((congrArg Mem.read m234).trans mem)))⟩,
      (p234.join (p237.join p240))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (offset a j) = addr (offset a a.target) := fun eq => ok (hh.mp eq)
    obtain ⟨s270,E240⟩ : ∃ t, t = step i240 s240 := ⟨_,rfl⟩
    have p240 := atom ha h240 (op:=i240) rfl (by change 242 ≤ 306;decide) E240 rfl rfl rfl .none rfl
    have flag240 : Cc.eval .ne s240.flags = true := by
      rw [F237,v234,L237,h237.read ha he (he.queryWord (i:=0) (by simp)) (he.requested)];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T240,k240,_⟩ := jump240 ha h240.atPc h240.guard E240 true flag240
    obtain ⟨h270,m240⟩ := h240.same T240
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k240).trans ((congrArg (fun b => b.get .rsi) k237).trans ((k234 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k240).trans ((congrArg (fun b => b.get .rdx) k237).trans ((k234 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k240).trans ((congrArg (fun b => b.get .rcx) k237).trans ((k234 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k240).trans ((congrArg (fun b => b.get .r8) k237).trans ((k234 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k240).trans ((congrArg (fun b => b.get .r9) k237).trans ((k234 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k240).trans ((congrArg (fun b => b.get .r10) k237).trans ((k234 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k240).trans ((congrArg (fun b => b.get .r11) k237).trans ((k234 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbx) k240).trans ((congrArg (fun b => b.get .rbx) k237).trans ((k234 .rbx (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .rbp) k240).trans ((congrArg (fun b => b.get .rbp) k237).trans ((k234 .rbp (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r12) k240).trans ((congrArg (fun b => b.get .r12) k237).trans ((k234 .r12 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r13) k240).trans ((congrArg (fun b => b.get .r13) k237).trans ((k234 .r13 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r14) k240).trans ((congrArg (fun b => b.get .r14) k237).trans ((k234 .r14 (by decide)).trans arg13))),
        ((congrArg (fun b => b.get .r15) k240).trans ((congrArg (fun b => b.get .r15) k237).trans ((k234 .r15 (by decide)).trans arg14))),
        ((congrArg Mem.read m240).trans ((congrArg Mem.read m237).trans ((congrArg Mem.read m234).trans mem)))⟩,
      (p234.join (p237.join p240))⟩

end Lantern.X86_64.AttestationScore
