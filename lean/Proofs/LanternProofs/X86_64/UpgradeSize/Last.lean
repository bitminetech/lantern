import LanternProofs.X86_64.UpgradeSize.Select
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockLast (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i pos}, (backend e m a).scan pos i 0 s →
    ∃ t, (backend e m a).publishAt pos t ∧ (backend e m a).segment s t (if a.other = 0 then testB .x86_64 else testD .x86_64) := by
  intro s i pos hs
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s217 := s
    have h217 := cur
    obtain ⟨s220,E217⟩ : ∃ t, t = step i160 s217 := ⟨_,rfl⟩
    have p217 := atom ha h217 (op:=i160) rfl (by change 220 ≤ 259;decide) E217 rfl rfl rfl .none rfl
    obtain ⟨T217,F217,k217⟩ := i160Write h217.atPc E217
    obtain ⟨h220,m217⟩ := h217.same T217
    obtain ⟨s247,E220⟩ : ∃ t, t = step i161 s220 := ⟨_,rfl⟩
    have p220 := atom ha h220 (op:=i161) rfl (by change 222 ≤ 259;decide) E220 rfl rfl rfl .none rfl
    have flag220 : Cc.eval .e s220.flags = true := by
      rw [F217,testZero];exact decide_eq_true (by rw [arg3];rfl)
    obtain ⟨T220,k220,_⟩ := jump161 ha h220.atPc h220.guard E220 true flag220
    obtain ⟨h247,m220⟩ := h220.same T220
    exact ⟨s247,⟨h247,
        ((congrArg (fun b => b.get .rdx) k220).trans ((congrArg (fun b => b.get .rdx) k217).trans arg0)),
        ((congrArg (fun b => b.get .r8) k220).trans ((congrArg (fun b => b.get .r8) k217).trans arg1)),
        ((congrArg (fun b => b.get .rbx) k220).trans ((congrArg (fun b => b.get .rbx) k217).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k220).trans ((congrArg (fun b => b.get .rbp) k217).trans arg7)),
        ((congrArg (fun b => b.get .r12) k220).trans ((congrArg (fun b => b.get .r12) k217).trans arg8)),
        ((congrArg (fun b => b.get .r13) k220).trans ((congrArg (fun b => b.get .r13) k217).trans arg9)),
        ((congrArg (fun b => b.get .r14) k220).trans ((congrArg (fun b => b.get .r14) k217).trans arg10)),
        ((congrArg (fun b => b.get .r15) k220).trans ((congrArg (fun b => b.get .r15) k217).trans arg11)),
        ((congrArg Mem.read m220).trans ((congrArg Mem.read m217).trans mem))⟩,
      (p217.join p220)⟩
  · simp only [ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s168 := s
    have h168 := cur
    obtain ⟨s171,E168⟩ : ∃ t, t = step i146 s168 := ⟨_,rfl⟩
    have p168 := atom ha h168 (op:=i146) rfl (by change 171 ≤ 259;decide) E168 rfl rfl rfl .none rfl
    obtain ⟨T168,F168,k168⟩ := i146Write h168.atPc E168
    obtain ⟨h171,m168⟩ := h168.same T168
    obtain ⟨s247,E171⟩ : ∃ t, t = step i147 s171 := ⟨_,rfl⟩
    have p171 := atom ha h171 (op:=i147) rfl (by change 173 ≤ 259;decide) E171 rfl rfl rfl .none rfl
    have flag171 : Cc.eval .e s171.flags = true := by
      rw [F168,testZero];exact decide_eq_true (by rw [arg3];rfl)
    obtain ⟨T171,k171,_⟩ := jump147 ha h171.atPc h171.guard E171 true flag171
    obtain ⟨h247,m171⟩ := h171.same T171
    exact ⟨s247,⟨h247,
        ((congrArg (fun b => b.get .rdx) k171).trans ((congrArg (fun b => b.get .rdx) k168).trans arg0)),
        ((congrArg (fun b => b.get .r8) k171).trans ((congrArg (fun b => b.get .r8) k168).trans arg1)),
        ((congrArg (fun b => b.get .rbx) k171).trans ((congrArg (fun b => b.get .rbx) k168).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k171).trans ((congrArg (fun b => b.get .rbp) k168).trans arg7)),
        ((congrArg (fun b => b.get .r12) k171).trans ((congrArg (fun b => b.get .r12) k168).trans arg8)),
        ((congrArg (fun b => b.get .r13) k171).trans ((congrArg (fun b => b.get .r13) k168).trans arg9)),
        ((congrArg (fun b => b.get .r14) k171).trans ((congrArg (fun b => b.get .r14) k168).trans arg10)),
        ((congrArg (fun b => b.get .r15) k171).trans ((congrArg (fun b => b.get .r15) k168).trans arg11)),
        ((congrArg Mem.read m171).trans ((congrArg Mem.read m168).trans mem))⟩,
      (p168.join p171)⟩

end Lantern.X86_64.UpgradeSize
