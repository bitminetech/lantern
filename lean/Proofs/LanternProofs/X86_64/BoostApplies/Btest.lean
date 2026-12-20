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

theorem blockBtest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n = a.nodes → (backend e m a).btest i n s →
    ∃ t, (if n = 0 then (backend e m a).allow t else (backend e m a).parentTest i (n-1) t) ∧ (backend e m a).segment s t (ticksBtest .x86_64) := by
  intro s102 i n hi hs
  obtain ⟨h102,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  have lt : n < cap := by have := SeenSize.u64At_lt m (a.store+272); rw [he.count] at this;unfold cap;omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s105,E102⟩ : ∃ t, t = step i102 s102 := ⟨_,rfl⟩
    have p102 := atom ha h102 (op:=i102) rfl (by change 105 ≤ 185;decide) E102 rfl rfl rfl .none rfl
    obtain ⟨T102,F102,k102⟩ := i102Write h102.atPc E102
    obtain ⟨h105,m102⟩ := h102.same T102
    obtain ⟨s156,E105⟩ : ∃ t, t = step i105 s105 := ⟨_,rfl⟩
    have p105 := atom ha h105 (op:=i105) rfl (by change 107 ≤ 185;decide) E105 rfl rfl rfl .none rfl
    have flag105 : Cc.eval .e s105.flags = true := by
      rw [F102,testZero];exact decide_eq_true (by rw [arg5,ok];rfl)
    obtain ⟨T105,k105,_⟩ := jump105 ha h105.atPc h105.guard E105 true flag105
    obtain ⟨h156,m105⟩ := h105.same T105
    exact ⟨s156,⟨h156,
        ((congrArg (fun b => b.get .rcx) k105).trans ((congrArg (fun b => b.get .rcx) k102).trans arg2)),
        ((congrArg (fun b => b.get .rbx) k105).trans ((congrArg (fun b => b.get .rbx) k102).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k105).trans ((congrArg (fun b => b.get .rbp) k102).trans arg7)),
        ((congrArg (fun b => b.get .r12) k105).trans ((congrArg (fun b => b.get .r12) k102).trans arg8)),
        ((congrArg (fun b => b.get .r13) k105).trans ((congrArg (fun b => b.get .r13) k102).trans arg9)),
        ((congrArg (fun b => b.get .r14) k105).trans ((congrArg (fun b => b.get .r14) k102).trans arg10)),
        ((congrArg (fun b => b.get .r15) k105).trans ((congrArg (fun b => b.get .r15) k102).trans arg11)),
        ((congrArg Mem.read m105).trans ((congrArg Mem.read m102).trans mem))⟩,
      (p102.join p105)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s105,E102⟩ : ∃ t, t = step i102 s102 := ⟨_,rfl⟩
    have p102 := atom ha h102 (op:=i102) rfl (by change 105 ≤ 185;decide) E102 rfl rfl rfl .none rfl
    obtain ⟨T102,F102,k102⟩ := i102Write h102.atPc E102
    obtain ⟨h105,m102⟩ := h102.same T102
    obtain ⟨s107,E105⟩ : ∃ t, t = step i105 s105 := ⟨_,rfl⟩
    have p105 := atom ha h105 (op:=i105) rfl (by change 107 ≤ 185;decide) E105 rfl rfl rfl .none rfl
    have flag105 : Cc.eval .e s105.flags = false := by
      rw [F102,testZero];exact decide_eq_false (by rw [arg5];exact notZero (Nat.pos_of_ne_zero ok) lt)
    obtain ⟨T105,k105,_⟩ := jump105 ha h105.atPc h105.guard E105 false flag105
    obtain ⟨h107,m105⟩ := h105.same T105
    exact ⟨s107,⟨h107,
        ((congrArg (fun b => b.get .rsi) k105).trans ((congrArg (fun b => b.get .rsi) k102).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k105).trans ((congrArg (fun b => b.get .rdx) k102).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k105).trans ((congrArg (fun b => b.get .rcx) k102).trans arg2)),
        ((congrArg (fun b => b.get .r8) k105).trans ((congrArg (fun b => b.get .r8) k102).trans arg3)),
        ((congrArg (fun b => b.get .r9) k105).trans ((congrArg (fun b => b.get .r9) k102).trans arg4)),
        (((congrArg (fun b => b.get .r10) k105).trans ((congrArg (fun b => b.get .r10) k102).trans arg5)).trans (congrArg addr (show n = n-1+1 by omega))),
        ((congrArg (fun b => b.get .rbx) k105).trans ((congrArg (fun b => b.get .rbx) k102).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k105).trans ((congrArg (fun b => b.get .rbp) k102).trans arg7)),
        ((congrArg (fun b => b.get .r12) k105).trans ((congrArg (fun b => b.get .r12) k102).trans arg8)),
        ((congrArg (fun b => b.get .r13) k105).trans ((congrArg (fun b => b.get .r13) k102).trans arg9)),
        ((congrArg (fun b => b.get .r14) k105).trans ((congrArg (fun b => b.get .r14) k102).trans arg10)),
        ((congrArg (fun b => b.get .r15) k105).trans ((congrArg (fun b => b.get .r15) k102).trans arg11)),
        ((congrArg Mem.read m105).trans ((congrArg Mem.read m102).trans mem))⟩,
      (p102.join p105)⟩

end Lantern.X86_64.BoostApplies
