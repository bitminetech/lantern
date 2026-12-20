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

theorem blockStepUp (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).stepUp i n w j s →
    ∃ t, (if parent m a j = missing then (backend e m a).unknown t else (backend e m a).follow i n w (parent m a j) (inherited m a j) t) ∧ (backend e m a).segment s t (ticksStepUp a j .x86_64) := by
  intro s205 i n w j hi hj hs
  obtain ⟨h205,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s212,E205⟩ : ∃ t, t = step i205 s205 := ⟨_,rfl⟩
  have L205 : s205.regs.get .rax + 256 = addr (node a j+256) := by rw [arg7] <;> exact addrPlus _ 256
  have A205 : accessOf i205 s205 = [⟨false,addr (node a j+256),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i205,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L205
  have p205 := atom ha h205 (op:=i205) rfl (by change 212 ≤ 306;decide) E205 rfl rfl rfl (.read (node a j+256)) A205
  obtain ⟨T205,U205,k205⟩ := i205Write h205.atPc E205
  obtain ⟨h212,m205⟩ := h205.same T205
  have v205 : s212.regs.get .rdi = addr (inherited m a j) := by rw [U205,L205,h205.read ha he (he.nodeWord hj (by simp)) (rfl)] <;> rfl
  obtain ⟨s216,E212⟩ : ∃ t, t = step i212 s212 := ⟨_,rfl⟩
  have L212 : s212.regs.get .rax + 80 = addr (node a j+80) := by rw [((k205 .rax (by decide)).trans arg7)] <;> exact addrPlus _ 80
  have A212 : accessOf i212 s212 = [⟨false,addr (node a j+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i212,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L212
  have p212 := atom ha h212 (op:=i212) rfl (by change 216 ≤ 306;decide) E212 rfl rfl rfl (.read (node a j+80)) A212
  obtain ⟨T212,U212,k212⟩ := i212Write h212.atPc E212
  obtain ⟨h216,m212⟩ := h212.same T212
  have v212 : s216.regs.get .rax = addr (parent m a j) := by rw [U212,L212,h212.read ha he (he.nodeWord hj (by simp)) (rfl)] <;> rfl
  obtain ⟨s220,E216⟩ : ∃ t, t = step i216 s216 := ⟨_,rfl⟩
  have p216 := atom ha h216 (op:=i216) rfl (by change 220 ≤ 306;decide) E216 rfl rfl rfl .none rfl
  obtain ⟨T216,F216,k216⟩ := i216Write h216.atPc E216
  obtain ⟨h220,m216⟩ := h216.same T216
  have hx : parent m a j < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (parent m a j) = addr (missing) ↔ parent m a j = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : parent m a j = missing
  · simp only [ite_eq_left ok]
    have same : addr (parent m a j) = addr (missing) := hh.mpr ok
    obtain ⟨s300,E220⟩ : ∃ t, t = step i220 s220 := ⟨_,rfl⟩
    have p220 := atom ha h220 (op:=i220) rfl (by change 222 ≤ 306;decide) E220 rfl rfl rfl .none rfl
    have flag220 : Cc.eval .e s220.flags = true := by
      rw [F216,v212,show (18446744073709551615 : Val) = addr missing from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T220,k220,_⟩ := jump220 ha h220.atPc h220.guard E220 true flag220
    obtain ⟨h300,m220⟩ := h220.same T220
    exact ⟨s300,⟨h300,
        ((congrArg (fun b => b.get .rbx) k220).trans ((congrArg (fun b => b.get .rbx) k216).trans ((k212 .rbx (by decide)).trans ((k205 .rbx (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .rbp) k220).trans ((congrArg (fun b => b.get .rbp) k216).trans ((k212 .rbp (by decide)).trans ((k205 .rbp (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r12) k220).trans ((congrArg (fun b => b.get .r12) k216).trans ((k212 .r12 (by decide)).trans ((k205 .r12 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r13) k220).trans ((congrArg (fun b => b.get .r13) k216).trans ((k212 .r13 (by decide)).trans ((k205 .r13 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r14) k220).trans ((congrArg (fun b => b.get .r14) k216).trans ((k212 .r14 (by decide)).trans ((k205 .r14 (by decide)).trans arg12)))),
        ((congrArg (fun b => b.get .r15) k220).trans ((congrArg (fun b => b.get .r15) k216).trans ((k212 .r15 (by decide)).trans ((k205 .r15 (by decide)).trans arg13)))),
        ((congrArg Mem.read m220).trans ((congrArg Mem.read m216).trans ((congrArg Mem.read m212).trans ((congrArg Mem.read m205).trans mem))))⟩,
      (p205.join (p212.join (p216.join p220)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (parent m a j) = addr (missing) := fun eq => ok (hh.mp eq)
    obtain ⟨s222,E220⟩ : ∃ t, t = step i220 s220 := ⟨_,rfl⟩
    have p220 := atom ha h220 (op:=i220) rfl (by change 222 ≤ 306;decide) E220 rfl rfl rfl .none rfl
    have flag220 : Cc.eval .e s220.flags = false := by
      rw [F216,v212,show (18446744073709551615 : Val) = addr missing from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T220,k220,_⟩ := jump220 ha h220.atPc h220.guard E220 false flag220
    obtain ⟨h222,m220⟩ := h220.same T220
    exact ⟨s222,⟨h222,
        ((congrArg (fun b => b.get .rsi) k220).trans ((congrArg (fun b => b.get .rsi) k216).trans ((k212 .rsi (by decide)).trans ((k205 .rsi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rdx) k220).trans ((congrArg (fun b => b.get .rdx) k216).trans ((k212 .rdx (by decide)).trans ((k205 .rdx (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rcx) k220).trans ((congrArg (fun b => b.get .rcx) k216).trans ((k212 .rcx (by decide)).trans ((k205 .rcx (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r8) k220).trans ((congrArg (fun b => b.get .r8) k216).trans ((k212 .r8 (by decide)).trans ((k205 .r8 (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r9) k220).trans ((congrArg (fun b => b.get .r9) k216).trans ((k212 .r9 (by decide)).trans ((k205 .r9 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r10) k220).trans ((congrArg (fun b => b.get .r10) k216).trans ((k212 .r10 (by decide)).trans ((k205 .r10 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r11) k220).trans ((congrArg (fun b => b.get .r11) k216).trans ((k212 .r11 (by decide)).trans ((k205 .r11 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rax) k220).trans ((congrArg (fun b => b.get .rax) k216).trans v212)),
        ((congrArg (fun b => b.get .rdi) k220).trans ((congrArg (fun b => b.get .rdi) k216).trans ((k212 .rdi (by decide)).trans v205))),
        ((congrArg (fun b => b.get .rbx) k220).trans ((congrArg (fun b => b.get .rbx) k216).trans ((k212 .rbx (by decide)).trans ((k205 .rbx (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .rbp) k220).trans ((congrArg (fun b => b.get .rbp) k216).trans ((k212 .rbp (by decide)).trans ((k205 .rbp (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r12) k220).trans ((congrArg (fun b => b.get .r12) k216).trans ((k212 .r12 (by decide)).trans ((k205 .r12 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r13) k220).trans ((congrArg (fun b => b.get .r13) k216).trans ((k212 .r13 (by decide)).trans ((k205 .r13 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r14) k220).trans ((congrArg (fun b => b.get .r14) k216).trans ((k212 .r14 (by decide)).trans ((k205 .r14 (by decide)).trans arg12)))),
        ((congrArg (fun b => b.get .r15) k220).trans ((congrArg (fun b => b.get .r15) k216).trans ((k212 .r15 (by decide)).trans ((k205 .r15 (by decide)).trans arg13)))),
        ((congrArg Mem.read m220).trans ((congrArg Mem.read m216).trans ((congrArg Mem.read m212).trans ((congrArg Mem.read m205).trans mem))))⟩,
      (p205.join (p212.join (p216.join p220)))⟩

end Lantern.X86_64.AttestationScore
