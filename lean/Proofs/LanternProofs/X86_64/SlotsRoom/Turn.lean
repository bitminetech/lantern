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

theorem blockTurn (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h}, (backend e m a).onward h s →
    ∃ t, (backend e m a).row (h+40) a.epochs t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.turn .x86_64) := by
  intro s141 h hs
  obtain ⟨h141,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s144,E141⟩ : ∃ t, t = step i141 s141 := ⟨_,rfl⟩
  have p141 := atom ha h141 (op:=i141) rfl (by change 144 ≤ 265;decide) E141 rfl rfl rfl .none rfl
  obtain ⟨T141,U141,k141⟩ := i141Write h141.atPc E141
  obtain ⟨h144,m141⟩ := h141.same T141
  have v141 : s144.regs.get .rsi = addr (a.epochs) := by rw [U141,arg4] <;> rfl
  obtain ⟨s148,E144⟩ : ∃ t, t = step i144 s144 := ⟨_,rfl⟩
  have p144 := atom ha h144 (op:=i144) rfl (by change 148 ≤ 265;decide) E144 rfl rfl rfl .none rfl
  obtain ⟨T144,U144,k144⟩ := i144Write h144.atPc E144
  obtain ⟨h148,m144⟩ := h144.same T144
  have v144 : s148.regs.get .r10 = addr (a.table+(h+40)) := by rw [U144,((k141 .r10 (by decide)).trans arg2),show (40 : Val) = addr 40 from rfl,addrPlus,Nat.add_assoc] <;> rfl
  obtain ⟨s73,E148⟩ : ∃ t, t = step i148 s148 := ⟨_,rfl⟩
  have p148 := atom ha h148 (op:=i148) rfl (by change 150 ≤ 265;decide) E148 rfl rfl rfl .none rfl
  obtain ⟨T148,k148⟩ := jump148 ha h148.atPc h148.guard E148
  obtain ⟨h73,m148⟩ := h148.same T148
  exact ⟨s73,⟨h73,
      ((congrArg (fun b => b.get .rdi) k148).trans ((k144 .rdi (by decide)).trans ((k141 .rdi (by decide)).trans arg0))),
      ((congrArg (fun b => b.get .r8) k148).trans ((k144 .r8 (by decide)).trans ((k141 .r8 (by decide)).trans arg1))),
      ((congrArg (fun b => b.get .r10) k148).trans v144),
      ((congrArg (fun b => b.get .r9) k148).trans ((k144 .r9 (by decide)).trans ((k141 .r9 (by decide)).trans arg3))),
      ((congrArg (fun b => b.get .r11) k148).trans ((k144 .r11 (by decide)).trans ((k141 .r11 (by decide)).trans arg4))),
      ((congrArg (fun b => b.get .rsi) k148).trans ((k144 .rsi (by decide)).trans v141)),
      ((congrArg (fun b => b.get .rbx) k148).trans ((k144 .rbx (by decide)).trans ((k141 .rbx (by decide)).trans arg5))),
      ((congrArg (fun b => b.get .rbp) k148).trans ((k144 .rbp (by decide)).trans ((k141 .rbp (by decide)).trans arg6))),
      ((congrArg (fun b => b.get .r12) k148).trans ((k144 .r12 (by decide)).trans ((k141 .r12 (by decide)).trans arg7))),
      ((congrArg (fun b => b.get .r13) k148).trans ((k144 .r13 (by decide)).trans ((k141 .r13 (by decide)).trans arg8))),
      ((congrArg (fun b => b.get .r14) k148).trans ((k144 .r14 (by decide)).trans ((k141 .r14 (by decide)).trans arg9))),
      ((congrArg (fun b => b.get .r15) k148).trans ((k144 .r15 (by decide)).trans ((k141 .r15 (by decide)).trans arg10))),
      ((congrArg Mem.read m148).trans ((congrArg Mem.read m144).trans ((congrArg Mem.read m141).trans mem)))⟩,
    (p141.join (p144.join p148))⟩

end Lantern.X86_64.SlotsRoom
