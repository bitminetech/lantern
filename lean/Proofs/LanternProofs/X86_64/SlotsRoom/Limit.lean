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

theorem blockLimit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps < cap → (backend e m a).atLimit h steps z s →
    ∃ t, (if steps ≤ z.row.limit then (backend e m a).atEnd h steps z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.limit a h .x86_64) := by
  intro s81 h steps z rs cur bound hs
  obtain ⟨h81,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s85,E81⟩ : ∃ t, t = step i81 s81 := ⟨_,rfl⟩
  have L81 : s81.regs.get .r10 + 32 = addr (a.table+h+32) := by rw [arg2] <;> exact addrPlus _ 32
  have A81 : accessOf i81 s81 = [⟨false,addr (a.table+h+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L81
  have p81 := atom ha h81 (op:=i81) rfl (by change 85 ≤ 265;decide) E81 rfl rfl rfl (.read (a.table+h+32)) A81
  obtain ⟨T81,U81,k81⟩ := i81Write h81.atPc E81
  obtain ⟨h85,m81⟩ := h81.same T81
  have v81 : s85.regs.get .rax = addr (z.row.limit) := by rw [U81,L81,h81.read ha he (cur.tableWord he (by decide) (by decide)) (cur.loaded.limit)] <;> rfl
  obtain ⟨s88,E85⟩ : ∃ t, t = step i85 s85 := ⟨_,rfl⟩
  have p85 := atom ha h85 (op:=i85) rfl (by change 88 ≤ 265;decide) E85 rfl rfl rfl .none rfl
  obtain ⟨T85,F85,k85⟩ := i85Write h85.atPc E85
  obtain ⟨h88,m85⟩ := h85.same T85
  by_cases ok : steps ≤ z.row.limit
  · simp only [ite_eq_left ok]
    obtain ⟨s94,E88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
    have p88 := atom ha h88 (op:=i88) rfl (by change 94 ≤ 265;decide) E88 rfl rfl rfl .none rfl
    have flag88 : Cc.eval .b s88.flags = false := by
      rw [F85,v81,((k81 .rsi (by decide)).trans arg5),below _ _ (cur.loaded.limit ▸ SaturatingSub.u64At_lt m _) (bound)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T88,k88,_⟩ := jump88 ha h88.atPc h88.guard E88 false flag88
    obtain ⟨h94,m88⟩ := h88.same T88
    exact ⟨s94,⟨h94,
        ((congrArg (fun b => b.get .rdi) k88).trans ((congrArg (fun b => b.get .rdi) k85).trans ((k81 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .r8) k88).trans ((congrArg (fun b => b.get .r8) k85).trans ((k81 .r8 (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .r10) k88).trans ((congrArg (fun b => b.get .r10) k85).trans ((k81 .r10 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r9) k88).trans ((congrArg (fun b => b.get .r9) k85).trans ((k81 .r9 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r11) k88).trans ((congrArg (fun b => b.get .r11) k85).trans ((k81 .r11 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rsi) k88).trans ((congrArg (fun b => b.get .rsi) k85).trans ((k81 .rsi (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rcx) k88).trans ((congrArg (fun b => b.get .rcx) k85).trans ((k81 .rcx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbx) k88).trans ((congrArg (fun b => b.get .rbx) k85).trans ((k81 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k88).trans ((congrArg (fun b => b.get .rbp) k85).trans ((k81 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k88).trans ((congrArg (fun b => b.get .r12) k85).trans ((k81 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k88).trans ((congrArg (fun b => b.get .r13) k85).trans ((k81 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k88).trans ((congrArg (fun b => b.get .r14) k85).trans ((k81 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k88).trans ((congrArg (fun b => b.get .r15) k85).trans ((k81 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m88).trans ((congrArg Mem.read m85).trans ((congrArg Mem.read m81).trans mem)))⟩,
      (p81.join (p85.join p88))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s259,E88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
    have p88 := atom ha h88 (op:=i88) rfl (by change 94 ≤ 265;decide) E88 rfl rfl rfl .none rfl
    have flag88 : Cc.eval .b s88.flags = true := by
      rw [F85,v81,((k81 .rsi (by decide)).trans arg5),below _ _ (cur.loaded.limit ▸ SaturatingSub.u64At_lt m _) (bound)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T88,k88,_⟩ := jump88 ha h88.atPc h88.guard E88 true flag88
    obtain ⟨h259,m88⟩ := h88.same T88
    exact ⟨s259,⟨h259,
        ((congrArg (fun b => b.get .rbx) k88).trans ((congrArg (fun b => b.get .rbx) k85).trans ((k81 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k88).trans ((congrArg (fun b => b.get .rbp) k85).trans ((k81 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k88).trans ((congrArg (fun b => b.get .r12) k85).trans ((k81 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k88).trans ((congrArg (fun b => b.get .r13) k85).trans ((k81 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k88).trans ((congrArg (fun b => b.get .r14) k85).trans ((k81 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k88).trans ((congrArg (fun b => b.get .r15) k85).trans ((k81 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m88).trans ((congrArg Mem.read m85).trans ((congrArg Mem.read m81).trans mem)))⟩,
      (p81.join (p85.join p88))⟩

end Lantern.X86_64.SlotsRoom
