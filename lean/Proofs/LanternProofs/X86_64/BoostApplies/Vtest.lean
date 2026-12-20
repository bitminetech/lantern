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

theorem blockVtest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n = a.validators → w < cap → (backend e m a).vtest i n w s →
    ∃ t, (if n = 0 then (backend e m a).thresholdTest w t else (backend e m a).select i (n-1) w t) ∧ (backend e m a).segment s t (ticksVtest .x86_64) := by
  intro s21 i n w hi hw hs
  obtain ⟨h21,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  have lt : n < cap := by have := SeenSize.u64At_lt m (a.store+288); rw [he.size] at this;unfold cap;omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s24,E21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
    have p21 := atom ha h21 (op:=i21) rfl (by change 24 ≤ 185;decide) E21 rfl rfl rfl .none rfl
    obtain ⟨T21,F21,k21⟩ := i21Write h21.atPc E21
    obtain ⟨h24,m21⟩ := h21.same T21
    obtain ⟨s69,E24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
    have p24 := atom ha h24 (op:=i24) rfl (by change 26 ≤ 185;decide) E24 rfl rfl rfl .none rfl
    have flag24 : Cc.eval .e s24.flags = true := by
      rw [F21,testZero];exact decide_eq_true (by rw [arg6,ok];rfl)
    obtain ⟨T24,k24,_⟩ := jump24 ha h24.atPc h24.guard E24 true flag24
    obtain ⟨h69,m24⟩ := h24.same T24
    exact ⟨s69,⟨h69,
        ((congrArg (fun b => b.get .rdi) k24).trans ((congrArg (fun b => b.get .rdi) k21).trans arg0)),
        ((congrArg (fun b => b.get .rsi) k24).trans ((congrArg (fun b => b.get .rsi) k21).trans arg1)),
        ((congrArg (fun b => b.get .rdx) k24).trans ((congrArg (fun b => b.get .rdx) k21).trans arg2)),
        ((congrArg (fun b => b.get .rcx) k24).trans ((congrArg (fun b => b.get .rcx) k21).trans arg3)),
        ((congrArg (fun b => b.get .r8) k24).trans ((congrArg (fun b => b.get .r8) k21).trans arg4)),
        ((congrArg (fun b => b.get .rbx) k24).trans ((congrArg (fun b => b.get .rbx) k21).trans arg7)),
        ((congrArg (fun b => b.get .rbp) k24).trans ((congrArg (fun b => b.get .rbp) k21).trans arg8)),
        ((congrArg (fun b => b.get .r12) k24).trans ((congrArg (fun b => b.get .r12) k21).trans arg9)),
        ((congrArg (fun b => b.get .r13) k24).trans ((congrArg (fun b => b.get .r13) k21).trans arg10)),
        ((congrArg (fun b => b.get .r14) k24).trans ((congrArg (fun b => b.get .r14) k21).trans arg11)),
        ((congrArg (fun b => b.get .r15) k24).trans ((congrArg (fun b => b.get .r15) k21).trans arg12)),
        ((congrArg Mem.read m24).trans ((congrArg Mem.read m21).trans mem))⟩,
      (p21.join p24)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s24,E21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
    have p21 := atom ha h21 (op:=i21) rfl (by change 24 ≤ 185;decide) E21 rfl rfl rfl .none rfl
    obtain ⟨T21,F21,k21⟩ := i21Write h21.atPc E21
    obtain ⟨h24,m21⟩ := h21.same T21
    obtain ⟨s26,E24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
    have p24 := atom ha h24 (op:=i24) rfl (by change 26 ≤ 185;decide) E24 rfl rfl rfl .none rfl
    have flag24 : Cc.eval .e s24.flags = false := by
      rw [F21,testZero];exact decide_eq_false (by rw [arg6];exact notZero (Nat.pos_of_ne_zero ok) lt)
    obtain ⟨T24,k24,_⟩ := jump24 ha h24.atPc h24.guard E24 false flag24
    obtain ⟨h26,m24⟩ := h24.same T24
    exact ⟨s26,⟨h26,
        ((congrArg (fun b => b.get .rdi) k24).trans ((congrArg (fun b => b.get .rdi) k21).trans arg0)),
        ((congrArg (fun b => b.get .rsi) k24).trans ((congrArg (fun b => b.get .rsi) k21).trans arg1)),
        ((congrArg (fun b => b.get .rdx) k24).trans ((congrArg (fun b => b.get .rdx) k21).trans arg2)),
        ((congrArg (fun b => b.get .rcx) k24).trans ((congrArg (fun b => b.get .rcx) k21).trans arg3)),
        ((congrArg (fun b => b.get .r8) k24).trans ((congrArg (fun b => b.get .r8) k21).trans arg4)),
        ((congrArg (fun b => b.get .r9) k24).trans ((congrArg (fun b => b.get .r9) k21).trans arg5)),
        (((congrArg (fun b => b.get .r10) k24).trans ((congrArg (fun b => b.get .r10) k21).trans arg6)).trans (congrArg addr (show n = n-1+1 by omega))),
        ((congrArg (fun b => b.get .rbx) k24).trans ((congrArg (fun b => b.get .rbx) k21).trans arg7)),
        ((congrArg (fun b => b.get .rbp) k24).trans ((congrArg (fun b => b.get .rbp) k21).trans arg8)),
        ((congrArg (fun b => b.get .r12) k24).trans ((congrArg (fun b => b.get .r12) k21).trans arg9)),
        ((congrArg (fun b => b.get .r13) k24).trans ((congrArg (fun b => b.get .r13) k21).trans arg10)),
        ((congrArg (fun b => b.get .r14) k24).trans ((congrArg (fun b => b.get .r14) k21).trans arg11)),
        ((congrArg (fun b => b.get .r15) k24).trans ((congrArg (fun b => b.get .r15) k21).trans arg12)),
        ((congrArg Mem.read m24).trans ((congrArg Mem.read m21).trans mem))⟩,
      (p21.join p24)⟩

end Lantern.X86_64.BoostApplies
