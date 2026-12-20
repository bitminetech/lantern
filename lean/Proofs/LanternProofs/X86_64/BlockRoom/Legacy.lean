import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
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

theorem blockLegacy (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).legacy s →
    ∃ t, (if a.legacy then (backend e m a).registry t else (backend e m a).execution t) ∧ (backend e m a).segment s t (ticksLegacy a .x86_64) := by
  intro s64  hs
  obtain ⟨h64,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨s70,E64⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  have p64 := atom ha h64 (op:=i64) rfl (by change 70 ≤ 868;decide) E64 rfl rfl rfl .none rfl
  obtain ⟨T64,U64,k64⟩ := i64Write h64.atPc E64
  obtain ⟨h70,m64⟩ := h64.same T64
  have v64 : s70.regs.get .r11 = addr (0) := by rw [U64] <;> rfl
  obtain ⟨s74,E70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  have L70 : s70.regs.get .r10 + 16 = addr (a.table+16) := by rw [((k64 .r10 (by decide)).trans arg2)] <;> exact addrPlus _ 16
  have A70 : accessOf i70 s70 = [⟨false,addr (a.table+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L70
  have p70 := atom ha h70 (op:=i70) rfl (by change 74 ≤ 868;decide) E70 rfl rfl rfl (.read (a.table+16)) A70
  obtain ⟨T70,U70,k70⟩ := i70Write h70.atPc E70
  obtain ⟨h74,m70⟩ := h70.same T70
  have v70 : s74.regs.get .rcx = addr (a.field 16) := by rw [U70,L70,h70.read ha he (he.tableWord 16 (by decide) (by decide)) (he.layout 16 (by decide) (by decide))] <;> rfl
  by_cases ok : a.legacy
  · simp only [ite_eq_left ok]
    obtain ⟨s77,E74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
    have p74 := atom ha h74 (op:=i74) rfl (by change 77 ≤ 868;decide) E74 rfl rfl rfl .none rfl
    obtain ⟨T74,F74,k74⟩ := i74Write h74.atPc E74
    obtain ⟨h77,m74⟩ := h74.same T74
    obtain ⟨s83,E77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
    have p77 := atom ha h77 (op:=i77) rfl (by change 83 ≤ 868;decide) E77 rfl rfl rfl .none rfl
    have flag77 : Cc.eval .e s77.flags = false := by
      rw [F74,testZero];exact decide_eq_false (by rw [v70];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero16 a).mp eq ok)) (show a.field 16 < cap by rw [← he.layout 16 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))
    obtain ⟨T77,k77,_⟩ := jump77 ha h77.atPc h77.guard E77 false flag77
    obtain ⟨h83,m77⟩ := h77.same T77
    exact ⟨s83,⟨h83,
        ((congrArg (fun b => b.get .rdi) k77).trans ((congrArg (fun b => b.get .rdi) k74).trans ((k70 .rdi (by decide)).trans ((k64 .rdi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rsi) k77).trans ((congrArg (fun b => b.get .rsi) k74).trans ((k70 .rsi (by decide)).trans ((k64 .rsi (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .r10) k77).trans ((congrArg (fun b => b.get .r10) k74).trans ((k70 .r10 (by decide)).trans ((k64 .r10 (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .rbx) k77).trans ((congrArg (fun b => b.get .rbx) k74).trans ((k70 .rbx (by decide)).trans ((k64 .rbx (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .rbp) k77).trans ((congrArg (fun b => b.get .rbp) k74).trans ((k70 .rbp (by decide)).trans ((k64 .rbp (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r12) k77).trans ((congrArg (fun b => b.get .r12) k74).trans ((k70 .r12 (by decide)).trans ((k64 .r12 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r13) k77).trans ((congrArg (fun b => b.get .r13) k74).trans ((k70 .r13 (by decide)).trans ((k64 .r13 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .r14) k77).trans ((congrArg (fun b => b.get .r14) k74).trans ((k70 .r14 (by decide)).trans ((k64 .r14 (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .r15) k77).trans ((congrArg (fun b => b.get .r15) k74).trans ((k70 .r15 (by decide)).trans ((k64 .r15 (by decide)).trans arg8)))),
        ((congrArg Mem.read m77).trans ((congrArg Mem.read m74).trans ((congrArg Mem.read m70).trans ((congrArg Mem.read m64).trans mem))))⟩,
      (p64.join (p70.join (p74.join p77)))⟩
  · simp only [ite_eq_right ok]
    have empty : a.extra = 0 := by simp [Args.extra,ok]
    obtain ⟨s77,E74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
    have p74 := atom ha h74 (op:=i74) rfl (by change 77 ≤ 868;decide) E74 rfl rfl rfl .none rfl
    obtain ⟨T74,F74,k74⟩ := i74Write h74.atPc E74
    obtain ⟨h77,m74⟩ := h74.same T74
    obtain ⟨s325,E77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
    have p77 := atom ha h77 (op:=i77) rfl (by change 83 ≤ 868;decide) E77 rfl rfl rfl .none rfl
    have flag77 : Cc.eval .e s77.flags = true := by
      rw [F74,testZero];exact decide_eq_true (by rw [v70,(zero16 a).mpr ok];rfl)
    obtain ⟨T77,k77,_⟩ := jump77 ha h77.atPc h77.guard E77 true flag77
    obtain ⟨h325,m77⟩ := h77.same T77
    exact ⟨s325,⟨h325,
        ((congrArg (fun b => b.get .rdi) k77).trans ((congrArg (fun b => b.get .rdi) k74).trans ((k70 .rdi (by decide)).trans ((k64 .rdi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rsi) k77).trans ((congrArg (fun b => b.get .rsi) k74).trans ((k70 .rsi (by decide)).trans ((k64 .rsi (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .r10) k77).trans ((congrArg (fun b => b.get .r10) k74).trans ((k70 .r10 (by decide)).trans ((k64 .r10 (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r11) k77).trans ((congrArg (fun b => b.get .r11) k74).trans (((k70 .r11 (by decide)).trans v64).trans (congrArg addr empty.symm)))),
        ((congrArg (fun b => b.get .rbx) k77).trans ((congrArg (fun b => b.get .rbx) k74).trans ((k70 .rbx (by decide)).trans ((k64 .rbx (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .rbp) k77).trans ((congrArg (fun b => b.get .rbp) k74).trans ((k70 .rbp (by decide)).trans ((k64 .rbp (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r12) k77).trans ((congrArg (fun b => b.get .r12) k74).trans ((k70 .r12 (by decide)).trans ((k64 .r12 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r13) k77).trans ((congrArg (fun b => b.get .r13) k74).trans ((k70 .r13 (by decide)).trans ((k64 .r13 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .r14) k77).trans ((congrArg (fun b => b.get .r14) k74).trans ((k70 .r14 (by decide)).trans ((k64 .r14 (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .r15) k77).trans ((congrArg (fun b => b.get .r15) k74).trans ((k70 .r15 (by decide)).trans ((k64 .r15 (by decide)).trans arg8)))),
        ((congrArg Mem.read m77).trans ((congrArg Mem.read m74).trans ((congrArg Mem.read m70).trans ((congrArg Mem.read m64).trans mem))))⟩,
      (p64.join (p70.join (p74.join p77)))⟩

end Lantern.X86_64.BlockRoom
