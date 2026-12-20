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

theorem blockSetFull (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setFull i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 1 t ∧ (backend e m a).segment s t (ticksSetFull .x86_64) := by
  intro s180 i n w j hi hj hs
  obtain ⟨h180,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s185,E180⟩ : ∃ t, t = step i180 s180 := ⟨_,rfl⟩
  have p180 := atom ha h180 (op:=i180) rfl (by change 185 ≤ 306;decide) E180 rfl rfl rfl .none rfl
  obtain ⟨T180,U180,k180⟩ := i180Write h180.atPc E180
  obtain ⟨h185,m180⟩ := h180.same T180
  have v180 : s185.regs.get .rdi = addr (1) := by rw [U180] <;> rfl
  obtain ⟨s199,E185⟩ : ∃ t, t = step i185 s185 := ⟨_,rfl⟩
  have p185 := atom ha h185 (op:=i185) rfl (by change 187 ≤ 306;decide) E185 rfl rfl rfl .none rfl
  obtain ⟨T185,k185⟩ := jump185 ha h185.atPc h185.guard E185
  obtain ⟨h199,m185⟩ := h185.same T185
  exact ⟨s199,⟨h199,
      ((congrArg (fun b => b.get .rsi) k185).trans ((k180 .rsi (by decide)).trans arg0)),
      ((congrArg (fun b => b.get .rdx) k185).trans ((k180 .rdx (by decide)).trans arg1)),
      ((congrArg (fun b => b.get .rcx) k185).trans ((k180 .rcx (by decide)).trans arg2)),
      ((congrArg (fun b => b.get .r8) k185).trans ((k180 .r8 (by decide)).trans arg3)),
      ((congrArg (fun b => b.get .r9) k185).trans ((k180 .r9 (by decide)).trans arg4)),
      ((congrArg (fun b => b.get .r10) k185).trans ((k180 .r10 (by decide)).trans arg5)),
      ((congrArg (fun b => b.get .r11) k185).trans ((k180 .r11 (by decide)).trans arg6)),
      ((congrArg (fun b => b.get .rax) k185).trans ((k180 .rax (by decide)).trans arg7)),
      ((congrArg (fun b => b.get .rdi) k185).trans v180),
      ((congrArg (fun b => b.get .rbx) k185).trans ((k180 .rbx (by decide)).trans arg8)),
      ((congrArg (fun b => b.get .rbp) k185).trans ((k180 .rbp (by decide)).trans arg9)),
      ((congrArg (fun b => b.get .r12) k185).trans ((k180 .r12 (by decide)).trans arg10)),
      ((congrArg (fun b => b.get .r13) k185).trans ((k180 .r13 (by decide)).trans arg11)),
      ((congrArg (fun b => b.get .r14) k185).trans ((k180 .r14 (by decide)).trans arg12)),
      ((congrArg (fun b => b.get .r15) k185).trans ((k180 .r15 (by decide)).trans arg13)),
      ((congrArg Mem.read m185).trans ((congrArg Mem.read m180).trans mem))⟩,
    (p180.join p185)⟩

end Lantern.X86_64.AttestationScore
