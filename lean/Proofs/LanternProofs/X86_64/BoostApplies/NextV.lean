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

theorem blockNextV (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).nextV i n w s →
    ∃ t, (backend e m a).vtest (i+1) n w t ∧ (backend e m a).segment s t (ticksNextV .x86_64) := by
  intro s59 i n w hi hw hs
  obtain ⟨h59,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  have pos : addr (member a i) + addr (32) = addr (member a (i+1)) := by
    rw [addrPlus];simp [member,Nat.add_mul,Nat.add_assoc]
  obtain ⟨s63,E59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  have p59 := atom ha h59 (op:=i59) rfl (by change 63 ≤ 185;decide) E59 rfl rfl rfl .none rfl
  obtain ⟨T59,U59,k59⟩ := i59Write h59.atPc E59
  obtain ⟨h63,m59⟩ := h59.same T59
  have v59 : s63.regs.get .r9 = addr (member a (i+1)) := by rw [U59,arg5,show (32 : Val) = addr 32 from rfl,pos] <;> rfl
  obtain ⟨s67,E63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  have p63 := atom ha h63 (op:=i63) rfl (by change 67 ≤ 185;decide) E63 rfl rfl rfl .none rfl
  obtain ⟨T63,U63,k63⟩ := i63Write h63.atPc E63
  obtain ⟨h67,m63⟩ := h63.same T63
  have v63 : s67.regs.get .r10 = addr (n) := by rw [U63,((k59 .r10 (by decide)).trans arg6),show addr (n+1) - (1 : Val) = addr n by exact (addrMinus (by omega : 1 ≤ n+1)).trans (by simp)] <;> rfl
  obtain ⟨s21,E67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  have p67 := atom ha h67 (op:=i67) rfl (by change 69 ≤ 185;decide) E67 rfl rfl rfl .none rfl
  obtain ⟨T67,k67⟩ := jump67 ha h67.atPc h67.guard E67
  obtain ⟨h21,m67⟩ := h67.same T67
  exact ⟨s21,⟨h21,
      ((congrArg (fun b => b.get .rdi) k67).trans ((k63 .rdi (by decide)).trans ((k59 .rdi (by decide)).trans arg0))),
      ((congrArg (fun b => b.get .rsi) k67).trans ((k63 .rsi (by decide)).trans ((k59 .rsi (by decide)).trans arg1))),
      ((congrArg (fun b => b.get .rdx) k67).trans ((k63 .rdx (by decide)).trans ((k59 .rdx (by decide)).trans arg2))),
      ((congrArg (fun b => b.get .rcx) k67).trans ((k63 .rcx (by decide)).trans ((k59 .rcx (by decide)).trans arg3))),
      ((congrArg (fun b => b.get .r8) k67).trans ((k63 .r8 (by decide)).trans ((k59 .r8 (by decide)).trans arg4))),
      ((congrArg (fun b => b.get .r9) k67).trans ((k63 .r9 (by decide)).trans v59)),
      ((congrArg (fun b => b.get .r10) k67).trans v63),
      ((congrArg (fun b => b.get .rbx) k67).trans ((k63 .rbx (by decide)).trans ((k59 .rbx (by decide)).trans arg7))),
      ((congrArg (fun b => b.get .rbp) k67).trans ((k63 .rbp (by decide)).trans ((k59 .rbp (by decide)).trans arg8))),
      ((congrArg (fun b => b.get .r12) k67).trans ((k63 .r12 (by decide)).trans ((k59 .r12 (by decide)).trans arg9))),
      ((congrArg (fun b => b.get .r13) k67).trans ((k63 .r13 (by decide)).trans ((k59 .r13 (by decide)).trans arg10))),
      ((congrArg (fun b => b.get .r14) k67).trans ((k63 .r14 (by decide)).trans ((k59 .r14 (by decide)).trans arg11))),
      ((congrArg (fun b => b.get .r15) k67).trans ((k63 .r15 (by decide)).trans ((k59 .r15 (by decide)).trans arg12))),
      ((congrArg Mem.read m67).trans ((congrArg Mem.read m63).trans ((congrArg Mem.read m59).trans mem)))⟩,
    (p59.join (p63.join p67))⟩

end Lantern.X86_64.BoostApplies
