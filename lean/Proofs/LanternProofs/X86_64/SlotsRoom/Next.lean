import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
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

theorem blockNext (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s p remaining left n}, n ≤ left → (backend e m a).advance p remaining left n s →
    ∃ t, (backend e m a).scanning (p+n) remaining (left-n) t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.next .x86_64) := by
  intro s241 p remaining left n ok hs
  obtain ⟨h241,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨s244,E241⟩ : ∃ t, t = step i241 s241 := ⟨_,rfl⟩
  have p241 := atom ha h241 (op:=i241) rfl (by change 244 ≤ 265;decide) E241 rfl rfl rfl .none rfl
  obtain ⟨T241,U241,k241⟩ := i241Write h241.atPc E241
  obtain ⟨h244,m241⟩ := h241.same T241
  have v241 : s244.regs.get .r9 = addr (left-n) := by rw [U241,arg4,arg5,addrMinus ok] <;> rfl
  obtain ⟨s247,E244⟩ : ∃ t, t = step i244 s244 := ⟨_,rfl⟩
  have p244 := atom ha h244 (op:=i244) rfl (by change 247 ≤ 265;decide) E244 rfl rfl rfl .none rfl
  obtain ⟨T244,U244,k244⟩ := i244Write h244.atPc E244
  obtain ⟨h247,m244⟩ := h244.same T244
  have v244 : s247.regs.get .rsi = addr (p+n) := by rw [U244,((k241 .rsi (by decide)).trans arg2),((k241 .rcx (by decide)).trans arg5),addrPlus] <;> rfl
  have dec : addr (remaining+1) - addr 1 = addr remaining := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨s251,E247⟩ : ∃ t, t = step i247 s247 := ⟨_,rfl⟩
  have p247 := atom ha h247 (op:=i247) rfl (by change 251 ≤ 265;decide) E247 rfl rfl rfl .none rfl
  obtain ⟨T247,U247,k247⟩ := i247Write h247.atPc E247
  obtain ⟨h251,m247⟩ := h247.same T247
  have v247 : s251.regs.get .rax = addr (remaining) := by rw [U247,((k244 .rax (by decide)).trans ((k241 .rax (by decide)).trans arg3)),show (1 : Val) = addr 1 from rfl,dec] <;> rfl
  obtain ⟨s228,E251⟩ : ∃ t, t = step i251 s251 := ⟨_,rfl⟩
  have p251 := atom ha h251 (op:=i251) rfl (by change 253 ≤ 265;decide) E251 rfl rfl rfl .none rfl
  obtain ⟨T251,k251⟩ := jump251 ha h251.atPc h251.guard E251
  obtain ⟨h228,m251⟩ := h251.same T251
  exact ⟨s228,⟨h228,
      ((congrArg (fun b => b.get .r8) k251).trans ((k247 .r8 (by decide)).trans ((k244 .r8 (by decide)).trans ((k241 .r8 (by decide)).trans arg0)))),
      ((congrArg (fun b => b.get .r11) k251).trans ((k247 .r11 (by decide)).trans ((k244 .r11 (by decide)).trans ((k241 .r11 (by decide)).trans arg1)))),
      ((congrArg (fun b => b.get .rsi) k251).trans ((k247 .rsi (by decide)).trans v244)),
      ((congrArg (fun b => b.get .rax) k251).trans v247),
      ((congrArg (fun b => b.get .r9) k251).trans ((k247 .r9 (by decide)).trans ((k244 .r9 (by decide)).trans v241))),
      ((congrArg (fun b => b.get .rbx) k251).trans ((k247 .rbx (by decide)).trans ((k244 .rbx (by decide)).trans ((k241 .rbx (by decide)).trans arg6)))),
      ((congrArg (fun b => b.get .rbp) k251).trans ((k247 .rbp (by decide)).trans ((k244 .rbp (by decide)).trans ((k241 .rbp (by decide)).trans arg7)))),
      ((congrArg (fun b => b.get .r12) k251).trans ((k247 .r12 (by decide)).trans ((k244 .r12 (by decide)).trans ((k241 .r12 (by decide)).trans arg8)))),
      ((congrArg (fun b => b.get .r13) k251).trans ((k247 .r13 (by decide)).trans ((k244 .r13 (by decide)).trans ((k241 .r13 (by decide)).trans arg9)))),
      ((congrArg (fun b => b.get .r14) k251).trans ((k247 .r14 (by decide)).trans ((k244 .r14 (by decide)).trans ((k241 .r14 (by decide)).trans arg10)))),
      ((congrArg (fun b => b.get .r15) k251).trans ((k247 .r15 (by decide)).trans ((k244 .r15 (by decide)).trans ((k241 .r15 (by decide)).trans arg11)))),
      ((congrArg Mem.read m251).trans ((congrArg Mem.read m247).trans ((congrArg Mem.read m244).trans ((congrArg Mem.read m241).trans mem))))⟩,
    (p241.join (p244.join (p247.join p251)))⟩

end Lantern.X86_64.SlotsRoom
