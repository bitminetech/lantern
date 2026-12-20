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

theorem blockPendingTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w p}, i+n+1 = a.validators → p < cap → (backend e m a).pendingTest i n w p s →
    ∃ t, (if 2 ≤ selector m a then (backend e m a).addWeight i n w t else (backend e m a).matchStatus i n w p t) ∧ (backend e m a).segment s t (ticksPendingTest a .x86_64) := by
  intro s242 i n w p hi hp hs
  obtain ⟨h242,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s246,E242⟩ : ∃ t, t = step i242 s242 := ⟨_,rfl⟩
  have L242 : s242.regs.get .rsi + 8 = addr (a.query+8) := by rw [arg0] <;> exact addrPlus _ 8
  have A242 : accessOf i242 s242 = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i242,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L242
  have p242 := atom ha h242 (op:=i242) rfl (by change 246 ≤ 306;decide) E242 rfl rfl rfl (.read (a.query+8)) A242
  obtain ⟨T242,U242,k242⟩ := i242Write h242.atPc E242
  obtain ⟨h246,m242⟩ := h242.same T242
  have v242 : s246.regs.get .rax = addr (selector m a) := by rw [U242,L242,h242.read ha he (he.queryWord (i:=8) (by simp)) (rfl)] <;> rfl
  obtain ⟨s250,E246⟩ : ∃ t, t = step i246 s246 := ⟨_,rfl⟩
  have p246 := atom ha h246 (op:=i246) rfl (by change 250 ≤ 306;decide) E246 rfl rfl rfl .none rfl
  obtain ⟨T246,F246,k246⟩ := i246Write h246.atPc E246
  obtain ⟨h250,m246⟩ := h246.same T246
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : 2 < cap := by decide
  by_cases ok : 2 ≤ selector m a
  · simp only [ite_eq_left ok]
    obtain ⟨s257,E250⟩ : ∃ t, t = step i250 s250 := ⟨_,rfl⟩
    have p250 := atom ha h250 (op:=i250) rfl (by change 252 ≤ 306;decide) E250 rfl rfl rfl .none rfl
    have flag250 : Cc.eval .ae s250.flags = true := by
      rw [F246,v242,show (2 : Val) = addr 2 from rfl];change (!Cc.eval .b (Flags.sub .q (addr (selector m a)) (addr (2)) _)) = _; rw [below _ _ hx hy];simp;omega
    obtain ⟨T250,k250,_⟩ := jump250 ha h250.atPc h250.guard E250 true flag250
    obtain ⟨h257,m250⟩ := h250.same T250
    exact ⟨s257,⟨h257,
        ((congrArg (fun b => b.get .rsi) k250).trans ((congrArg (fun b => b.get .rsi) k246).trans ((k242 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k250).trans ((congrArg (fun b => b.get .rdx) k246).trans ((k242 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k250).trans ((congrArg (fun b => b.get .rcx) k246).trans ((k242 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k250).trans ((congrArg (fun b => b.get .r8) k246).trans ((k242 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k250).trans ((congrArg (fun b => b.get .r9) k246).trans ((k242 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k250).trans ((congrArg (fun b => b.get .r10) k246).trans ((k242 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k250).trans ((congrArg (fun b => b.get .r11) k246).trans ((k242 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbx) k250).trans ((congrArg (fun b => b.get .rbx) k246).trans ((k242 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k250).trans ((congrArg (fun b => b.get .rbp) k246).trans ((k242 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k250).trans ((congrArg (fun b => b.get .r12) k246).trans ((k242 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k250).trans ((congrArg (fun b => b.get .r13) k246).trans ((k242 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k250).trans ((congrArg (fun b => b.get .r14) k246).trans ((k242 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k250).trans ((congrArg (fun b => b.get .r15) k246).trans ((k242 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m250).trans ((congrArg Mem.read m246).trans ((congrArg Mem.read m242).trans mem)))⟩,
      (p242.join (p246.join p250))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s252,E250⟩ : ∃ t, t = step i250 s250 := ⟨_,rfl⟩
    have p250 := atom ha h250 (op:=i250) rfl (by change 252 ≤ 306;decide) E250 rfl rfl rfl .none rfl
    have flag250 : Cc.eval .ae s250.flags = false := by
      rw [F246,v242,show (2 : Val) = addr 2 from rfl];change (!Cc.eval .b (Flags.sub .q (addr (selector m a)) (addr (2)) _)) = _; rw [below _ _ hx hy];simp;omega
    obtain ⟨T250,k250,_⟩ := jump250 ha h250.atPc h250.guard E250 false flag250
    obtain ⟨h252,m250⟩ := h250.same T250
    exact ⟨s252,⟨h252,
        ((congrArg (fun b => b.get .rsi) k250).trans ((congrArg (fun b => b.get .rsi) k246).trans ((k242 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k250).trans ((congrArg (fun b => b.get .rdx) k246).trans ((k242 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k250).trans ((congrArg (fun b => b.get .rcx) k246).trans ((k242 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k250).trans ((congrArg (fun b => b.get .r8) k246).trans ((k242 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k250).trans ((congrArg (fun b => b.get .r9) k246).trans ((k242 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k250).trans ((congrArg (fun b => b.get .r10) k246).trans ((k242 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k250).trans ((congrArg (fun b => b.get .r11) k246).trans ((k242 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k250).trans ((congrArg (fun b => b.get .rax) k246).trans v242)),
        ((congrArg (fun b => b.get .rdi) k250).trans ((congrArg (fun b => b.get .rdi) k246).trans ((k242 .rdi (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbx) k250).trans ((congrArg (fun b => b.get .rbx) k246).trans ((k242 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k250).trans ((congrArg (fun b => b.get .rbp) k246).trans ((k242 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k250).trans ((congrArg (fun b => b.get .r12) k246).trans ((k242 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k250).trans ((congrArg (fun b => b.get .r13) k246).trans ((k242 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k250).trans ((congrArg (fun b => b.get .r14) k246).trans ((k242 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k250).trans ((congrArg (fun b => b.get .r15) k246).trans ((k242 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m250).trans ((congrArg Mem.read m246).trans ((congrArg Mem.read m242).trans mem)))⟩,
      (p242.join (p246.join p250))⟩

end Lantern.X86_64.AttestationScore
