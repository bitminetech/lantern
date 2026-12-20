import LanternProofs.BoostApplies.Backend
import LanternProofs.X86_64.BoostApplies.Frame
namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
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

theorem blockAddWeight (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).addWeight i n w s →
    ∃ t, (if w + balance m a i < cap then (backend e m a).nextV i n (w+balance m a i) t else (backend e m a).overflow t) ∧ (backend e m a).segment s t (ticksAddWeight a i .x86_64) := by
  intro s50 i n w hi hw hs
  obtain ⟨h50,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  have hy : balance m a i < cap := SeenSize.u64At_lt ..
  obtain ⟨s54,E50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have L50 : s50.regs.get .r9 + 16 = addr (member a i+16) := by rw [arg5] <;> exact addrPlus _ 16
  have A50 : accessOf i50 s50 = [⟨false,addr (member a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L50
  have p50 := atom ha h50 (op:=i50) rfl (by change 54 ≤ 185;decide) E50 rfl rfl rfl (.read (member a i+16)) A50
  obtain ⟨T50,U50,k50⟩ := i50Write h50.atPc E50
  obtain ⟨h54,m50⟩ := h50.same T50
  have v50 : s54.regs.get .r11 = addr (balance m a i) := by rw [U50,L50,h50.read ha he (he.memberWord (by omega) (Or.inl rfl)) (rfl)] <;> rfl
  obtain ⟨s57,E54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  have p54 := atom ha h54 (op:=i54) rfl (by change 57 ≤ 185;decide) E54 rfl rfl rfl .none rfl
  obtain ⟨T54,U54,F54,k54⟩ := i54Write h54.atPc E54
  obtain ⟨h57,m54⟩ := h54.same T54
  have v54 : s57.regs.get .r8 = addr (w+balance m a i) := by rw [U54,((k50 .r8 (by decide)).trans arg4),v50,addrPlus] <;> rfl
  by_cases ok : w + balance m a i < cap
  · simp only [ite_eq_left ok]
    obtain ⟨s59,E57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
    have p57 := atom ha h57 (op:=i57) rfl (by change 59 ≤ 185;decide) E57 rfl rfl rfl .none rfl
    have flag57 : Cc.eval .b s57.flags = false := by
      rw [F54,((k50 .r8 (by decide)).trans arg4),v50,carry,addrNat hw,addrNat hy];simp [cap] at * <;> omega
    obtain ⟨T57,k57,_⟩ := jump57 ha h57.atPc h57.guard E57 false flag57
    obtain ⟨h59,m57⟩ := h57.same T57
    exact ⟨s59,⟨h59,
        ((congrArg (fun b => b.get .rdi) k57).trans ((k54 .rdi (by decide)).trans ((k50 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rsi) k57).trans ((k54 .rsi (by decide)).trans ((k50 .rsi (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rdx) k57).trans ((k54 .rdx (by decide)).trans ((k50 .rdx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .rcx) k57).trans ((k54 .rcx (by decide)).trans ((k50 .rcx (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r8) k57).trans v54),
        ((congrArg (fun b => b.get .r9) k57).trans ((k54 .r9 (by decide)).trans ((k50 .r9 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r10) k57).trans ((k54 .r10 (by decide)).trans ((k50 .r10 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbx) k57).trans ((k54 .rbx (by decide)).trans ((k50 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k57).trans ((k54 .rbp (by decide)).trans ((k50 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k57).trans ((k54 .r12 (by decide)).trans ((k50 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k57).trans ((k54 .r13 (by decide)).trans ((k50 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k57).trans ((k54 .r14 (by decide)).trans ((k50 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k57).trans ((k54 .r15 (by decide)).trans ((k50 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m57).trans ((congrArg Mem.read m54).trans ((congrArg Mem.read m50).trans mem)))⟩,
      (p50.join (p54.join p57))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s173,E57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
    have p57 := atom ha h57 (op:=i57) rfl (by change 59 ≤ 185;decide) E57 rfl rfl rfl .none rfl
    have flag57 : Cc.eval .b s57.flags = true := by
      rw [F54,((k50 .r8 (by decide)).trans arg4),v50,carry,addrNat hw,addrNat hy];simp [cap] at * <;> omega
    obtain ⟨T57,k57,_⟩ := jump57 ha h57.atPc h57.guard E57 true flag57
    obtain ⟨h173,m57⟩ := h57.same T57
    exact ⟨s173,⟨h173,
        ((congrArg (fun b => b.get .rbx) k57).trans ((k54 .rbx (by decide)).trans ((k50 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k57).trans ((k54 .rbp (by decide)).trans ((k50 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k57).trans ((k54 .r12 (by decide)).trans ((k50 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k57).trans ((k54 .r13 (by decide)).trans ((k50 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k57).trans ((k54 .r14 (by decide)).trans ((k50 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k57).trans ((k54 .r15 (by decide)).trans ((k50 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m57).trans ((congrArg Mem.read m54).trans ((congrArg Mem.read m50).trans mem)))⟩,
      (p50.join (p54.join p57))⟩

end Lantern.X86_64.BoostApplies
