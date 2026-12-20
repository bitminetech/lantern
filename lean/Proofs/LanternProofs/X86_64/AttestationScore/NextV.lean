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

theorem blockNextV (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).nextV i n w s →
    ∃ t, (backend e m a).vtest (i+1) n w t ∧ (backend e m a).segment s t (ticksNextV .x86_64) := by
  intro s270 i n w hi hs
  obtain ⟨h270,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s274,E270⟩ : ∃ t, t = step i270 s270 := ⟨_,rfl⟩
  have p270 := atom ha h270 (op:=i270) rfl (by change 274 ≤ 306;decide) E270 rfl rfl rfl .none rfl
  obtain ⟨T270,U270,k270⟩ := i270Write h270.atPc E270
  obtain ⟨h274,m270⟩ := h270.same T270
  have v270 : s274.regs.get .rcx = addr (member a (i+1)) := by rw [U270,arg2,show (32 : Val) = addr 32 from rfl,addrPlus,show member a i+32 = member a (i+1) by unfold member;omega] <;> rfl
  obtain ⟨s278,E274⟩ : ∃ t, t = step i274 s274 := ⟨_,rfl⟩
  have p274 := atom ha h274 (op:=i274) rfl (by change 278 ≤ 306;decide) E274 rfl rfl rfl .none rfl
  obtain ⟨T274,U274,k274⟩ := i274Write h274.atPc E274
  obtain ⟨h278,m274⟩ := h274.same T274
  have v274 : s278.regs.get .r10 = addr (packed n w) := by rw [U274,((k270 .r10 (by decide)).trans arg5),show (2 : Val) = addr 2 from rfl,addrMinus (by unfold packed;omega),show packed (n+1) w - 2 = packed n w by unfold packed;omega] <;> rfl
  obtain ⟨s46,E278⟩ : ∃ t, t = step i278 s278 := ⟨_,rfl⟩
  have p278 := atom ha h278 (op:=i278) rfl (by change 283 ≤ 306;decide) E278 rfl rfl rfl .none rfl
  obtain ⟨T278,k278⟩ := jump278 ha h278.atPc h278.guard E278
  obtain ⟨h46,m278⟩ := h278.same T278
  exact ⟨s46,⟨h46,
      ((congrArg (fun b => b.get .rsi) k278).trans ((k274 .rsi (by decide)).trans ((k270 .rsi (by decide)).trans arg0))),
      ((congrArg (fun b => b.get .rdx) k278).trans ((k274 .rdx (by decide)).trans ((k270 .rdx (by decide)).trans arg1))),
      ((congrArg (fun b => b.get .rcx) k278).trans ((k274 .rcx (by decide)).trans v270)),
      ((congrArg (fun b => b.get .r8) k278).trans ((k274 .r8 (by decide)).trans ((k270 .r8 (by decide)).trans arg3))),
      ((congrArg (fun b => b.get .r9) k278).trans ((k274 .r9 (by decide)).trans ((k270 .r9 (by decide)).trans arg4))),
      ((congrArg (fun b => b.get .r10) k278).trans v274),
      ((congrArg (fun b => b.get .r11) k278).trans ((k274 .r11 (by decide)).trans ((k270 .r11 (by decide)).trans arg6))),
      ((congrArg (fun b => b.get .rbx) k278).trans ((k274 .rbx (by decide)).trans ((k270 .rbx (by decide)).trans arg7))),
      ((congrArg (fun b => b.get .rbp) k278).trans ((k274 .rbp (by decide)).trans ((k270 .rbp (by decide)).trans arg8))),
      ((congrArg (fun b => b.get .r12) k278).trans ((k274 .r12 (by decide)).trans ((k270 .r12 (by decide)).trans arg9))),
      ((congrArg (fun b => b.get .r13) k278).trans ((k274 .r13 (by decide)).trans ((k270 .r13 (by decide)).trans arg10))),
      ((congrArg (fun b => b.get .r14) k278).trans ((k274 .r14 (by decide)).trans ((k270 .r14 (by decide)).trans arg11))),
      ((congrArg (fun b => b.get .r15) k278).trans ((k274 .r15 (by decide)).trans ((k270 .r15 (by decide)).trans arg12))),
      ((congrArg Mem.read m278).trans ((congrArg Mem.read m274).trans ((congrArg Mem.read m270).trans mem)))⟩,
    (p270.join (p274.join p278))⟩

end Lantern.X86_64.AttestationScore
