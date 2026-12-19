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

theorem blockEndOfPart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).atEnd h steps z s →
    ∃ t, (backend e m a).atUsed h steps z t ∧ (backend e m a).segment s t (checkEnd a h z .x86_64) := by
  intro s94 h steps z rs cur hs
  obtain ⟨h94,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s98,E94⟩ : ∃ t, t = step i94 s94 := ⟨_,rfl⟩
  have L94 : s94.regs.get .r10 + 8 = addr (a.table+h+8) := by rw [arg2] <;> exact addrPlus _ 8
  have A94 : accessOf i94 s94 = [⟨false,addr (a.table+h+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i94,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L94
  have p94 := atom ha h94 (op:=i94) rfl (by change 98 ≤ 265;decide) E94 rfl rfl rfl (.read (a.table+h+8)) A94
  obtain ⟨T94,U94,k94⟩ := i94Write h94.atPc E94
  obtain ⟨h98,m94⟩ := h94.same T94
  have v94 : s98.regs.get .rdx = addr (z.row.following) := by rw [U94,L94,h94.read ha he (cur.tableWord he (by decide) (by decide)) (cur.loaded.following)] <;> rfl
  obtain ⟨s101,E98⟩ : ∃ t, t = step i98 s98 := ⟨_,rfl⟩
  have p98 := atom ha h98 (op:=i98) rfl (by change 101 ≤ 265;decide) E98 rfl rfl rfl .none rfl
  obtain ⟨T98,U98,k98⟩ := i98Write h98.atPc E98
  obtain ⟨h101,m98⟩ := h98.same T98
  have v98 : s101.regs.get .rdx = addr (a.state+z.row.following) := by rw [U98,v94,((k94 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s104,E101⟩ : ∃ t, t = step i101 s101 := ⟨_,rfl⟩
  have L101 : s101.regs.get .rdx = addr (a.state+z.row.following) := by rw [v98]
  have A101 : accessOf i101 s101 = [⟨false,addr (a.state+z.row.following),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i101,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L101
  have p101 := atom ha h101 (op:=i101) rfl (by change 104 ≤ 265;decide) E101 rfl rfl rfl (.read (a.state+z.row.following)) A101
  obtain ⟨T101,U101,k101⟩ := i101Write h101.atPc E101
  obtain ⟨h104,m101⟩ := h101.same T101
  have v101 : s104.regs.get .rax = addr (z.last) := by rw [U101,L101,h101.read ha he (cur.followingWord he) (cur.valid.lastEq)] <;> rfl
  exact ⟨s104,⟨h104,
      ((k101 .rdi (by decide)).trans ((k98 .rdi (by decide)).trans ((k94 .rdi (by decide)).trans arg0))),
      ((k101 .r8 (by decide)).trans ((k98 .r8 (by decide)).trans ((k94 .r8 (by decide)).trans arg1))),
      ((k101 .r10 (by decide)).trans ((k98 .r10 (by decide)).trans ((k94 .r10 (by decide)).trans arg2))),
      ((k101 .r9 (by decide)).trans ((k98 .r9 (by decide)).trans ((k94 .r9 (by decide)).trans arg3))),
      ((k101 .r11 (by decide)).trans ((k98 .r11 (by decide)).trans ((k94 .r11 (by decide)).trans arg4))),
      ((k101 .rsi (by decide)).trans ((k98 .rsi (by decide)).trans ((k94 .rsi (by decide)).trans arg5))),
      ((k101 .rcx (by decide)).trans ((k98 .rcx (by decide)).trans ((k94 .rcx (by decide)).trans arg6))),
      v101,
      ((k101 .rbx (by decide)).trans ((k98 .rbx (by decide)).trans ((k94 .rbx (by decide)).trans arg7))),
      ((k101 .rbp (by decide)).trans ((k98 .rbp (by decide)).trans ((k94 .rbp (by decide)).trans arg8))),
      ((k101 .r12 (by decide)).trans ((k98 .r12 (by decide)).trans ((k94 .r12 (by decide)).trans arg9))),
      ((k101 .r13 (by decide)).trans ((k98 .r13 (by decide)).trans ((k94 .r13 (by decide)).trans arg10))),
      ((k101 .r14 (by decide)).trans ((k98 .r14 (by decide)).trans ((k94 .r14 (by decide)).trans arg11))),
      ((k101 .r15 (by decide)).trans ((k98 .r15 (by decide)).trans ((k94 .r15 (by decide)).trans arg12))),
      ((congrArg Mem.read m101).trans ((congrArg Mem.read m98).trans ((congrArg Mem.read m94).trans mem)))⟩,
    (p94.join (p98.join p101))⟩

end Lantern.X86_64.SlotsRoom
