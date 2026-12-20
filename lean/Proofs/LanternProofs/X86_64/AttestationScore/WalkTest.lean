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

theorem blockWalkTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).walkTest i n w j p s →
    ∃ t, (if height m a j ≤ targetSlot m a then (backend e m a).sameRoot i n w j p t else (backend e m a).stepUp i n w j t) ∧ (backend e m a).segment s t (ticksWalkTest a j .x86_64) := by
  intro s199 i n w j p hi hj hp hs
  obtain ⟨h199,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,arg14,mem⟩ := hs
  obtain ⟨s203,E199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  have L199 : s199.regs.get .rax + 64 = addr (node a j+64) := by rw [arg7] <;> exact addrPlus _ 64
  have A199 : accessOf i199 s199 = [⟨false,addr (node a j+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i199,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L199
  have p199 := atom ha h199 (op:=i199) rfl (by change 203 ≤ 306;decide) E199 rfl rfl rfl (.read (node a j+64)) A199
  obtain ⟨T199,F199,k199⟩ := i199Write h199.atPc E199
  obtain ⟨h203,m199⟩ := h199.same T199
  have hx : targetSlot m a < cap := SeenSize.u64At_lt ..
  have hy : height m a j < cap := SeenSize.u64At_lt ..
  by_cases ok : height m a j ≤ targetSlot m a
  · simp only [ite_eq_left ok]
    obtain ⟨s234,E203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
    have p203 := atom ha h203 (op:=i203) rfl (by change 205 ≤ 306;decide) E203 rfl rfl rfl .none rfl
    have flag203 : Cc.eval .ae s203.flags = true := by
      rw [F199,arg4,L199,h199.read ha he (he.nodeWord hj (k:=64) (by simp)) (rfl)];change (!Cc.eval .b (Flags.sub .q (addr (targetSlot m a)) (addr (height m a j)) _)) = _; rw [below _ _ hx hy];simp;omega
    obtain ⟨T203,k203,_⟩ := jump203 ha h203.atPc h203.guard E203 true flag203
    obtain ⟨h234,m203⟩ := h203.same T203
    exact ⟨s234,⟨h234,
        ((congrArg (fun b => b.get .rsi) k203).trans ((congrArg (fun b => b.get .rsi) k199).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k203).trans ((congrArg (fun b => b.get .rdx) k199).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k203).trans ((congrArg (fun b => b.get .rcx) k199).trans arg2)),
        ((congrArg (fun b => b.get .r8) k203).trans ((congrArg (fun b => b.get .r8) k199).trans arg3)),
        ((congrArg (fun b => b.get .r9) k203).trans ((congrArg (fun b => b.get .r9) k199).trans arg4)),
        ((congrArg (fun b => b.get .r10) k203).trans ((congrArg (fun b => b.get .r10) k199).trans arg5)),
        ((congrArg (fun b => b.get .r11) k203).trans ((congrArg (fun b => b.get .r11) k199).trans arg6)),
        ((congrArg (fun b => b.get .rax) k203).trans ((congrArg (fun b => b.get .rax) k199).trans arg7)),
        ((congrArg (fun b => b.get .rdi) k203).trans ((congrArg (fun b => b.get .rdi) k199).trans arg8)),
        ((congrArg (fun b => b.get .rbx) k203).trans ((congrArg (fun b => b.get .rbx) k199).trans arg9)),
        ((congrArg (fun b => b.get .rbp) k203).trans ((congrArg (fun b => b.get .rbp) k199).trans arg10)),
        ((congrArg (fun b => b.get .r12) k203).trans ((congrArg (fun b => b.get .r12) k199).trans arg11)),
        ((congrArg (fun b => b.get .r13) k203).trans ((congrArg (fun b => b.get .r13) k199).trans arg12)),
        ((congrArg (fun b => b.get .r14) k203).trans ((congrArg (fun b => b.get .r14) k199).trans arg13)),
        ((congrArg (fun b => b.get .r15) k203).trans ((congrArg (fun b => b.get .r15) k199).trans arg14)),
        ((congrArg Mem.read m203).trans ((congrArg Mem.read m199).trans mem))⟩,
      (p199.join p203)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s205,E203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
    have p203 := atom ha h203 (op:=i203) rfl (by change 205 ≤ 306;decide) E203 rfl rfl rfl .none rfl
    have flag203 : Cc.eval .ae s203.flags = false := by
      rw [F199,arg4,L199,h199.read ha he (he.nodeWord hj (k:=64) (by simp)) (rfl)];change (!Cc.eval .b (Flags.sub .q (addr (targetSlot m a)) (addr (height m a j)) _)) = _; rw [below _ _ hx hy];simp;omega
    obtain ⟨T203,k203,_⟩ := jump203 ha h203.atPc h203.guard E203 false flag203
    obtain ⟨h205,m203⟩ := h203.same T203
    exact ⟨s205,⟨h205,
        ((congrArg (fun b => b.get .rsi) k203).trans ((congrArg (fun b => b.get .rsi) k199).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k203).trans ((congrArg (fun b => b.get .rdx) k199).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k203).trans ((congrArg (fun b => b.get .rcx) k199).trans arg2)),
        ((congrArg (fun b => b.get .r8) k203).trans ((congrArg (fun b => b.get .r8) k199).trans arg3)),
        ((congrArg (fun b => b.get .r9) k203).trans ((congrArg (fun b => b.get .r9) k199).trans arg4)),
        ((congrArg (fun b => b.get .r10) k203).trans ((congrArg (fun b => b.get .r10) k199).trans arg5)),
        ((congrArg (fun b => b.get .r11) k203).trans ((congrArg (fun b => b.get .r11) k199).trans arg6)),
        ((congrArg (fun b => b.get .rax) k203).trans ((congrArg (fun b => b.get .rax) k199).trans arg7)),
        ((congrArg (fun b => b.get .rbx) k203).trans ((congrArg (fun b => b.get .rbx) k199).trans arg9)),
        ((congrArg (fun b => b.get .rbp) k203).trans ((congrArg (fun b => b.get .rbp) k199).trans arg10)),
        ((congrArg (fun b => b.get .r12) k203).trans ((congrArg (fun b => b.get .r12) k199).trans arg11)),
        ((congrArg (fun b => b.get .r13) k203).trans ((congrArg (fun b => b.get .r13) k199).trans arg12)),
        ((congrArg (fun b => b.get .r14) k203).trans ((congrArg (fun b => b.get .r14) k199).trans arg13)),
        ((congrArg (fun b => b.get .r15) k203).trans ((congrArg (fun b => b.get .r15) k199).trans arg14)),
        ((congrArg Mem.read m203).trans ((congrArg Mem.read m199).trans mem))⟩,
      (p199.join p203)⟩

end Lantern.X86_64.AttestationScore
