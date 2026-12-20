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

theorem blockTimeTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).timeTest i n s →
    ∃ t, (if timely m (node a i) = 0 then (backend e m a).nextB i n t else (backend e m a).authorTest i n t) ∧ (backend e m a).segment s t (ticksTimeTest a i .x86_64) := by
  intro s112 i n hi hs
  obtain ⟨h112,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  have bits : addr (u64At m (node a i+168)) &&& addr 2 = addr (timely m (node a i)) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s119,E112⟩ : ∃ t, t = step i112 s112 := ⟨_,rfl⟩
  have L112 : s112.regs.get .r9 + 168 = addr (node a i+168) := by rw [arg4] <;> exact addrPlus _ 168
  have A112 : accessOf i112 s112 = [⟨false,addr (node a i+168),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i112,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L112
  have p112 := atom ha h112 (op:=i112) rfl (by change 119 ≤ 185;decide) E112 rfl rfl rfl (.read (node a i+168)) A112
  obtain ⟨T112,U112,k112⟩ := i112Write h112.atPc E112
  obtain ⟨h119,m112⟩ := h112.same T112
  have v112 : s119.regs.get .rax = addr (u64At m (node a i+168)) := by rw [U112,L112,h112.read ha he (he.nodeWord (by omega) (Or.inr (Or.inr rfl))) (rfl)] <;> rfl
  obtain ⟨s123,E119⟩ : ∃ t, t = step i119 s119 := ⟨_,rfl⟩
  have p119 := atom ha h119 (op:=i119) rfl (by change 123 ≤ 185;decide) E119 rfl rfl rfl .none rfl
  obtain ⟨T119,U119,F119,k119⟩ := i119Write h119.atPc E119
  obtain ⟨h123,m119⟩ := h119.same T119
  have v119 : s123.regs.get .rax = addr (timely m (node a i)) := by rw [U119,v112,show (2 : Val) = addr 2 from rfl,bits] <;> rfl
  have lt : timely m (node a i) < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  by_cases ok : timely m (node a i) = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s143,E123⟩ : ∃ t, t = step i123 s123 := ⟨_,rfl⟩
    have p123 := atom ha h123 (op:=i123) rfl (by change 125 ≤ 185;decide) E123 rfl rfl rfl .none rfl
    have flag123 : Cc.eval .e s123.flags = true := by
      rw [F119,testZero,v112,show (2 : Val) = addr 2 from rfl,bits];exact decide_eq_true (by rw [ok];rfl)
    obtain ⟨T123,k123,_⟩ := jump123 ha h123.atPc h123.guard E123 true flag123
    obtain ⟨h143,m123⟩ := h123.same T123
    exact ⟨s143,⟨h143,
        ((congrArg (fun b => b.get .rsi) k123).trans ((k119 .rsi (by decide)).trans ((k112 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k123).trans ((k119 .rdx (by decide)).trans ((k112 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k123).trans ((k119 .rcx (by decide)).trans ((k112 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k123).trans ((k119 .r8 (by decide)).trans ((k112 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k123).trans ((k119 .r9 (by decide)).trans ((k112 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k123).trans ((k119 .r10 (by decide)).trans ((k112 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbx) k123).trans ((k119 .rbx (by decide)).trans ((k112 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k123).trans ((k119 .rbp (by decide)).trans ((k112 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k123).trans ((k119 .r12 (by decide)).trans ((k112 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k123).trans ((k119 .r13 (by decide)).trans ((k112 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k123).trans ((k119 .r14 (by decide)).trans ((k112 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k123).trans ((k119 .r15 (by decide)).trans ((k112 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m123).trans ((congrArg Mem.read m119).trans ((congrArg Mem.read m112).trans mem)))⟩,
      (p112.join (p119.join p123))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s125,E123⟩ : ∃ t, t = step i123 s123 := ⟨_,rfl⟩
    have p123 := atom ha h123 (op:=i123) rfl (by change 125 ≤ 185;decide) E123 rfl rfl rfl .none rfl
    have flag123 : Cc.eval .e s123.flags = false := by
      rw [F119,testZero,v112,show (2 : Val) = addr 2 from rfl,bits];exact decide_eq_false (notZero (Nat.pos_of_ne_zero ok) lt)
    obtain ⟨T123,k123,_⟩ := jump123 ha h123.atPc h123.guard E123 false flag123
    obtain ⟨h125,m123⟩ := h123.same T123
    exact ⟨s125,⟨h125,
        ((congrArg (fun b => b.get .rsi) k123).trans ((k119 .rsi (by decide)).trans ((k112 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k123).trans ((k119 .rdx (by decide)).trans ((k112 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k123).trans ((k119 .rcx (by decide)).trans ((k112 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k123).trans ((k119 .r8 (by decide)).trans ((k112 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k123).trans ((k119 .r9 (by decide)).trans ((k112 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k123).trans ((k119 .r10 (by decide)).trans ((k112 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbx) k123).trans ((k119 .rbx (by decide)).trans ((k112 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k123).trans ((k119 .rbp (by decide)).trans ((k112 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k123).trans ((k119 .r12 (by decide)).trans ((k112 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k123).trans ((k119 .r13 (by decide)).trans ((k112 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k123).trans ((k119 .r14 (by decide)).trans ((k112 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k123).trans ((k119 .r15 (by decide)).trans ((k112 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m123).trans ((congrArg Mem.read m119).trans ((congrArg Mem.read m112).trans mem)))⟩,
      (p112.join (p119.join p123))⟩

end Lantern.X86_64.BoostApplies
