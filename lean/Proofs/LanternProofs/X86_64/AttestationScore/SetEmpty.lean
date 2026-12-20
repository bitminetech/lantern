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

theorem blockSetEmpty (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setEmpty i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 0 t ∧ (backend e m a).segment s t (ticksSetEmpty .x86_64) := by
  intro s187 i n w j hi hj hs
  obtain ⟨h187,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s192,E187⟩ : ∃ t, t = step i187 s187 := ⟨_,rfl⟩
  have p187 := atom ha h187 (op:=i187) rfl (by change 192 ≤ 306;decide) E187 rfl rfl rfl .none rfl
  obtain ⟨T187,U187,k187⟩ := i187Write h187.atPc E187
  obtain ⟨h192,m187⟩ := h187.same T187
  have v187 : s192.regs.get .rdi = addr (0) := by rw [U187] <;> rfl
  obtain ⟨s199,E192⟩ : ∃ t, t = step i192 s192 := ⟨_,rfl⟩
  have p192 := atom ha h192 (op:=i192) rfl (by change 194 ≤ 306;decide) E192 rfl rfl rfl .none rfl
  obtain ⟨T192,k192⟩ := jump192 ha h192.atPc h192.guard E192
  obtain ⟨h199,m192⟩ := h192.same T192
  exact ⟨s199,⟨h199,
      ((congrArg (fun b => b.get .rsi) k192).trans ((k187 .rsi (by decide)).trans arg0)),
      ((congrArg (fun b => b.get .rdx) k192).trans ((k187 .rdx (by decide)).trans arg1)),
      ((congrArg (fun b => b.get .rcx) k192).trans ((k187 .rcx (by decide)).trans arg2)),
      ((congrArg (fun b => b.get .r8) k192).trans ((k187 .r8 (by decide)).trans arg3)),
      ((congrArg (fun b => b.get .r9) k192).trans ((k187 .r9 (by decide)).trans arg4)),
      ((congrArg (fun b => b.get .r10) k192).trans ((k187 .r10 (by decide)).trans arg5)),
      ((congrArg (fun b => b.get .r11) k192).trans ((k187 .r11 (by decide)).trans arg6)),
      ((congrArg (fun b => b.get .rax) k192).trans ((k187 .rax (by decide)).trans arg7)),
      ((congrArg (fun b => b.get .rdi) k192).trans v187),
      ((congrArg (fun b => b.get .rbx) k192).trans ((k187 .rbx (by decide)).trans arg8)),
      ((congrArg (fun b => b.get .rbp) k192).trans ((k187 .rbp (by decide)).trans arg9)),
      ((congrArg (fun b => b.get .r12) k192).trans ((k187 .r12 (by decide)).trans arg10)),
      ((congrArg (fun b => b.get .r13) k192).trans ((k187 .r13 (by decide)).trans arg11)),
      ((congrArg (fun b => b.get .r14) k192).trans ((k187 .r14 (by decide)).trans arg12)),
      ((congrArg (fun b => b.get .r15) k192).trans ((k187 .r15 (by decide)).trans arg13)),
      ((congrArg Mem.read m192).trans ((congrArg Mem.read m187).trans mem))⟩,
    (p187.join p192)⟩

end Lantern.X86_64.AttestationScore
