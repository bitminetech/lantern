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

theorem blockField (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).row h steps s →
    ∃ t, (backend e m a).atLimit h steps z t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.fetch a h .x86_64) := by
  intro s73 h steps z rs cur hs
  obtain ⟨h73,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨s76,E73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
  have L73 : s73.regs.get .r10 = addr (a.table+h) := by rw [arg2]
  have A73 : accessOf i73 s73 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L73
  have p73 := atom ha h73 (op:=i73) rfl (by change 76 ≤ 265;decide) E73 rfl rfl rfl (.read (a.table+h)) A73
  obtain ⟨T73,U73,k73⟩ := i73Write h73.atPc E73
  obtain ⟨h76,m73⟩ := h73.same T73
  have v73 : s76.regs.get .rcx = addr (z.row.field) := by rw [U73,L73,h73.read ha he (cur.firstWord he) (cur.loaded.field)] <;> rfl
  obtain ⟨s79,E76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
  have p76 := atom ha h76 (op:=i76) rfl (by change 79 ≤ 265;decide) E76 rfl rfl rfl .none rfl
  obtain ⟨T76,F76,k76⟩ := i76Write h76.atPc E76
  obtain ⟨h79,m76⟩ := h76.same T76
  obtain ⟨s81,E79⟩ : ∃ t, t = step i79 s79 := ⟨_,rfl⟩
  have p79 := atom ha h79 (op:=i79) rfl (by change 81 ≤ 265;decide) E79 rfl rfl rfl .none rfl
  have flag79 : Cc.eval .e s79.flags = false := by
    rw [F76,testZero];exact decide_eq_false (by rw [v73];exact notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m _))
  obtain ⟨T79,k79,_⟩ := jump79 ha h79.atPc h79.guard E79 false flag79
  obtain ⟨h81,m79⟩ := h79.same T79
  exact ⟨s81,⟨h81,
      ((congrArg (fun b => b.get .rdi) k79).trans ((congrArg (fun b => b.get .rdi) k76).trans ((k73 .rdi (by decide)).trans arg0))),
      ((congrArg (fun b => b.get .r8) k79).trans ((congrArg (fun b => b.get .r8) k76).trans ((k73 .r8 (by decide)).trans arg1))),
      ((congrArg (fun b => b.get .r10) k79).trans ((congrArg (fun b => b.get .r10) k76).trans ((k73 .r10 (by decide)).trans arg2))),
      ((congrArg (fun b => b.get .r9) k79).trans ((congrArg (fun b => b.get .r9) k76).trans ((k73 .r9 (by decide)).trans arg3))),
      ((congrArg (fun b => b.get .r11) k79).trans ((congrArg (fun b => b.get .r11) k76).trans ((k73 .r11 (by decide)).trans arg4))),
      ((congrArg (fun b => b.get .rsi) k79).trans ((congrArg (fun b => b.get .rsi) k76).trans ((k73 .rsi (by decide)).trans arg5))),
      ((congrArg (fun b => b.get .rcx) k79).trans ((congrArg (fun b => b.get .rcx) k76).trans v73)),
      ((congrArg (fun b => b.get .rbx) k79).trans ((congrArg (fun b => b.get .rbx) k76).trans ((k73 .rbx (by decide)).trans arg6))),
      ((congrArg (fun b => b.get .rbp) k79).trans ((congrArg (fun b => b.get .rbp) k76).trans ((k73 .rbp (by decide)).trans arg7))),
      ((congrArg (fun b => b.get .r12) k79).trans ((congrArg (fun b => b.get .r12) k76).trans ((k73 .r12 (by decide)).trans arg8))),
      ((congrArg (fun b => b.get .r13) k79).trans ((congrArg (fun b => b.get .r13) k76).trans ((k73 .r13 (by decide)).trans arg9))),
      ((congrArg (fun b => b.get .r14) k79).trans ((congrArg (fun b => b.get .r14) k76).trans ((k73 .r14 (by decide)).trans arg10))),
      ((congrArg (fun b => b.get .r15) k79).trans ((congrArg (fun b => b.get .r15) k76).trans ((k73 .r15 (by decide)).trans arg11))),
      ((congrArg Mem.read m79).trans ((congrArg Mem.read m76).trans ((congrArg Mem.read m73).trans mem)))⟩,
    (p73.join (p76.join p79))⟩

end Lantern.X86_64.SlotsRoom
