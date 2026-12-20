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

theorem blockFollow (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).follow i n w j p s →
    ∃ t, (backend e m a).walkTest i n w j p t ∧ (backend e m a).segment s t (ticksFollow .x86_64) := by
  intro s222 i n w j p hi hj hp hs
  obtain ⟨h222,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,arg14,mem⟩ := hs
  obtain ⟨s229,E222⟩ : ∃ t, t = step (i222 a.preset) s222 := ⟨_,rfl⟩
  have p222 := atom ha h222 (op:=(i222 a.preset)) rfl (by change 229 ≤ 306;decide) E222 rfl rfl rfl .none rfl
  obtain ⟨T222,U222,k222⟩ := i222Write a.preset h222.atPc E222
  obtain ⟨h229,m222⟩ := h222.same T222
  have v222 : s229.regs.get .rax = addr (offset a j) := by rw [U222,arg7,← BitVec.ofNat_mul] <;> rfl
  obtain ⟨s232,E229⟩ : ∃ t, t = step i229 s229 := ⟨_,rfl⟩
  have p229 := atom ha h229 (op:=i229) rfl (by change 232 ≤ 306;decide) E229 rfl rfl rfl .none rfl
  obtain ⟨T229,U229,k229⟩ := i229Write h229.atPc E229
  obtain ⟨h232,m229⟩ := h229.same T229
  have v229 : s232.regs.get .rax = addr (node a j) := by rw [U229,v222,((k222 .r8 (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s199,E232⟩ : ∃ t, t = step i232 s232 := ⟨_,rfl⟩
  have p232 := atom ha h232 (op:=i232) rfl (by change 234 ≤ 306;decide) E232 rfl rfl rfl .none rfl
  obtain ⟨T232,k232⟩ := jump232 ha h232.atPc h232.guard E232
  obtain ⟨h199,m232⟩ := h232.same T232
  exact ⟨s199,⟨h199,
      ((congrArg (fun b => b.get .rsi) k232).trans ((k229 .rsi (by decide)).trans ((k222 .rsi (by decide)).trans arg0))),
      ((congrArg (fun b => b.get .rdx) k232).trans ((k229 .rdx (by decide)).trans ((k222 .rdx (by decide)).trans arg1))),
      ((congrArg (fun b => b.get .rcx) k232).trans ((k229 .rcx (by decide)).trans ((k222 .rcx (by decide)).trans arg2))),
      ((congrArg (fun b => b.get .r8) k232).trans ((k229 .r8 (by decide)).trans ((k222 .r8 (by decide)).trans arg3))),
      ((congrArg (fun b => b.get .r9) k232).trans ((k229 .r9 (by decide)).trans ((k222 .r9 (by decide)).trans arg4))),
      ((congrArg (fun b => b.get .r10) k232).trans ((k229 .r10 (by decide)).trans ((k222 .r10 (by decide)).trans arg5))),
      ((congrArg (fun b => b.get .r11) k232).trans ((k229 .r11 (by decide)).trans ((k222 .r11 (by decide)).trans arg6))),
      ((congrArg (fun b => b.get .rax) k232).trans v229),
      ((congrArg (fun b => b.get .rdi) k232).trans ((k229 .rdi (by decide)).trans ((k222 .rdi (by decide)).trans arg8))),
      ((congrArg (fun b => b.get .rbx) k232).trans ((k229 .rbx (by decide)).trans ((k222 .rbx (by decide)).trans arg9))),
      ((congrArg (fun b => b.get .rbp) k232).trans ((k229 .rbp (by decide)).trans ((k222 .rbp (by decide)).trans arg10))),
      ((congrArg (fun b => b.get .r12) k232).trans ((k229 .r12 (by decide)).trans ((k222 .r12 (by decide)).trans arg11))),
      ((congrArg (fun b => b.get .r13) k232).trans ((k229 .r13 (by decide)).trans ((k222 .r13 (by decide)).trans arg12))),
      ((congrArg (fun b => b.get .r14) k232).trans ((k229 .r14 (by decide)).trans ((k222 .r14 (by decide)).trans arg13))),
      ((congrArg (fun b => b.get .r15) k232).trans ((k229 .r15 (by decide)).trans ((k222 .r15 (by decide)).trans arg14))),
      ((congrArg Mem.read m232).trans ((congrArg Mem.read m229).trans ((congrArg Mem.read m222).trans mem)))⟩,
    (p222.join (p229.join p232))⟩

end Lantern.X86_64.AttestationScore
