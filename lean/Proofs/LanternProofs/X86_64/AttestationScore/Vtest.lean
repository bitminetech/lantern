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

theorem blockVtest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n = a.validators → (backend e m a).vtest i n w s →
    ∃ t, (if n = 0 then (backend e m a).finalTest w t else (backend e m a).select i (n-1) w t) ∧ (backend e m a).segment s t (ticksVtest .x86_64) := by
  intro s46 i n w hi hs
  obtain ⟨h46,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s50,E46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have p46 := atom ha h46 (op:=i46) rfl (by change 50 ≤ 306;decide) E46 rfl rfl rfl .none rfl
  obtain ⟨T46,F46,k46⟩ := i46Write h46.atPc E46
  obtain ⟨h50,m46⟩ := h46.same T46
  have hx : packed n w < cap := by have := he.countFit; unfold packed;split <;> omega
  have hy : 2 < cap := by decide
  have zero : packed n w < 2 ↔ n = 0 := by unfold packed;split <;> omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s283,E50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
    have p50 := atom ha h50 (op:=i50) rfl (by change 56 ≤ 306;decide) E50 rfl rfl rfl .none rfl
    have flag50 : Cc.eval .b s50.flags = true := by
      rw [F46,arg5,show (2 : Val) = addr 2 from rfl,below _ _ hx hy];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
    obtain ⟨T50,k50,_⟩ := jump50 ha h50.atPc h50.guard E50 true flag50
    obtain ⟨h283,m50⟩ := h50.same T50
    exact ⟨s283,⟨h283,
        ((congrArg (fun b => b.get .rdx) k50).trans ((congrArg (fun b => b.get .rdx) k46).trans arg1)),
        (((congrArg (fun b => b.get .r10) k50).trans ((congrArg (fun b => b.get .r10) k46).trans arg5)).trans (congrArg (fun z => addr (packed z w)) ok)),
        ((congrArg (fun b => b.get .r11) k50).trans ((congrArg (fun b => b.get .r11) k46).trans arg6)),
        ((congrArg (fun b => b.get .rbx) k50).trans ((congrArg (fun b => b.get .rbx) k46).trans arg7)),
        ((congrArg (fun b => b.get .rbp) k50).trans ((congrArg (fun b => b.get .rbp) k46).trans arg8)),
        ((congrArg (fun b => b.get .r12) k50).trans ((congrArg (fun b => b.get .r12) k46).trans arg9)),
        ((congrArg (fun b => b.get .r13) k50).trans ((congrArg (fun b => b.get .r13) k46).trans arg10)),
        ((congrArg (fun b => b.get .r14) k50).trans ((congrArg (fun b => b.get .r14) k46).trans arg11)),
        ((congrArg (fun b => b.get .r15) k50).trans ((congrArg (fun b => b.get .r15) k46).trans arg12)),
        ((congrArg Mem.read m50).trans ((congrArg Mem.read m46).trans mem))⟩,
      (p46.join p50)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s56,E50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
    have p50 := atom ha h50 (op:=i50) rfl (by change 56 ≤ 306;decide) E50 rfl rfl rfl .none rfl
    have flag50 : Cc.eval .b s50.flags = false := by
      rw [F46,arg5,show (2 : Val) = addr 2 from rfl,below _ _ hx hy];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
    obtain ⟨T50,k50,_⟩ := jump50 ha h50.atPc h50.guard E50 false flag50
    obtain ⟨h56,m50⟩ := h50.same T50
    exact ⟨s56,⟨h56,
        ((congrArg (fun b => b.get .rsi) k50).trans ((congrArg (fun b => b.get .rsi) k46).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k50).trans ((congrArg (fun b => b.get .rdx) k46).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k50).trans ((congrArg (fun b => b.get .rcx) k46).trans arg2)),
        ((congrArg (fun b => b.get .r8) k50).trans ((congrArg (fun b => b.get .r8) k46).trans arg3)),
        ((congrArg (fun b => b.get .r9) k50).trans ((congrArg (fun b => b.get .r9) k46).trans arg4)),
        (((congrArg (fun b => b.get .r10) k50).trans ((congrArg (fun b => b.get .r10) k46).trans arg5)).trans (congrArg (fun z => addr (packed z w)) (show n = n-1+1 by omega))),
        ((congrArg (fun b => b.get .r11) k50).trans ((congrArg (fun b => b.get .r11) k46).trans arg6)),
        ((congrArg (fun b => b.get .rbx) k50).trans ((congrArg (fun b => b.get .rbx) k46).trans arg7)),
        ((congrArg (fun b => b.get .rbp) k50).trans ((congrArg (fun b => b.get .rbp) k46).trans arg8)),
        ((congrArg (fun b => b.get .r12) k50).trans ((congrArg (fun b => b.get .r12) k46).trans arg9)),
        ((congrArg (fun b => b.get .r13) k50).trans ((congrArg (fun b => b.get .r13) k46).trans arg10)),
        ((congrArg (fun b => b.get .r14) k50).trans ((congrArg (fun b => b.get .r14) k46).trans arg11)),
        ((congrArg (fun b => b.get .r15) k50).trans ((congrArg (fun b => b.get .r15) k46).trans arg12)),
        ((congrArg Mem.read m50).trans ((congrArg Mem.read m46).trans mem))⟩,
      (p46.join p50)⟩

end Lantern.X86_64.AttestationScore
