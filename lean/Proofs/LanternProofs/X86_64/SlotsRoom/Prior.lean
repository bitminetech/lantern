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

theorem blockPrior (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → (backend e m a).pendingAt h s →
    ∃ t, (if a.prev = 0 then (backend e m a).publishAt t else (backend e m a).pending t) ∧ (backend e m a).segment s t (pendingTest a h .x86_64) := by
  intro s196 h cur hs
  obtain ⟨h196,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s200,E196⟩ : ∃ t, t = step i196 s196 := ⟨_,rfl⟩
  have L196 : s196.regs.get .r10 + 40 = addr (a.table+h+40) := by rw [arg1] <;> exact addrPlus _ 40
  have A196 : accessOf i196 s196 = [⟨false,addr (a.table+h+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i196,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L196
  have p196 := atom ha h196 (op:=i196) rfl (by change 200 ≤ 265;decide) E196 rfl rfl rfl (.read (a.table+h+40)) A196
  obtain ⟨T196,U196,k196⟩ := i196Write h196.atPc E196
  obtain ⟨h200,m196⟩ := h196.same T196
  have v196 : s200.regs.get .rcx = addr (a.prev) := by rw [U196,L196,h196.read ha he (cur.endWord he (by decide) (by decide)) (cur.trailer.previousEq)] <;> rfl
  by_cases ok : a.prev = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s203,E200⟩ : ∃ t, t = step i200 s200 := ⟨_,rfl⟩
    have p200 := atom ha h200 (op:=i200) rfl (by change 203 ≤ 265;decide) E200 rfl rfl rfl .none rfl
    obtain ⟨T200,F200,k200⟩ := i200Write h200.atPc E200
    obtain ⟨h203,m200⟩ := h200.same T200
    obtain ⟨s253,E203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
    have p203 := atom ha h203 (op:=i203) rfl (by change 205 ≤ 265;decide) E203 rfl rfl rfl .none rfl
    have flag203 : Cc.eval .e s203.flags = true := by
      rw [F200,testZero];exact decide_eq_true (by rw [v196,ok];rfl)
    obtain ⟨T203,k203,_⟩ := jump203 ha h203.atPc h203.guard E203 true flag203
    obtain ⟨h253,m203⟩ := h203.same T203
    exact ⟨s253,⟨h253,
        ((congrArg (fun b => b.get .r8) k203).trans ((congrArg (fun b => b.get .r8) k200).trans ((k196 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r11) k203).trans ((congrArg (fun b => b.get .r11) k200).trans ((k196 .r11 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .rbx) k203).trans ((congrArg (fun b => b.get .rbx) k200).trans ((k196 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k203).trans ((congrArg (fun b => b.get .rbp) k200).trans ((k196 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k203).trans ((congrArg (fun b => b.get .r12) k200).trans ((k196 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k203).trans ((congrArg (fun b => b.get .r13) k200).trans ((k196 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k203).trans ((congrArg (fun b => b.get .r14) k200).trans ((k196 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k203).trans ((congrArg (fun b => b.get .r15) k200).trans ((k196 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m203).trans ((congrArg Mem.read m200).trans ((congrArg Mem.read m196).trans mem)))⟩,
      (p196.join (p200.join p203))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s203,E200⟩ : ∃ t, t = step i200 s200 := ⟨_,rfl⟩
    have p200 := atom ha h200 (op:=i200) rfl (by change 203 ≤ 265;decide) E200 rfl rfl rfl .none rfl
    obtain ⟨T200,F200,k200⟩ := i200Write h200.atPc E200
    obtain ⟨h203,m200⟩ := h200.same T200
    obtain ⟨s205,E203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
    have p203 := atom ha h203 (op:=i203) rfl (by change 205 ≤ 265;decide) E203 rfl rfl rfl .none rfl
    have flag203 : Cc.eval .e s203.flags = false := by
      rw [F200,testZero];exact decide_eq_false (by rw [v196];exact notZero (Nat.pos_of_ne_zero ok) (cur.trailer.previousEq ▸ SaturatingSub.u64At_lt m _))
    obtain ⟨T203,k203,_⟩ := jump203 ha h203.atPc h203.guard E203 false flag203
    obtain ⟨h205,m203⟩ := h203.same T203
    exact ⟨s205,⟨h205,
        ((congrArg (fun b => b.get .rdi) k203).trans ((congrArg (fun b => b.get .rdi) k200).trans ((k196 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rcx) k203).trans ((congrArg (fun b => b.get .rcx) k200).trans v196)),
        ((congrArg (fun b => b.get .r11) k203).trans ((congrArg (fun b => b.get .r11) k200).trans ((k196 .r11 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k203).trans ((congrArg (fun b => b.get .r8) k200).trans ((k196 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .rbx) k203).trans ((congrArg (fun b => b.get .rbx) k200).trans ((k196 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k203).trans ((congrArg (fun b => b.get .rbp) k200).trans ((k196 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k203).trans ((congrArg (fun b => b.get .r12) k200).trans ((k196 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k203).trans ((congrArg (fun b => b.get .r13) k200).trans ((k196 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k203).trans ((congrArg (fun b => b.get .r14) k200).trans ((k196 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k203).trans ((congrArg (fun b => b.get .r15) k200).trans ((k196 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m203).trans ((congrArg Mem.read m200).trans ((congrArg Mem.read m196).trans mem)))⟩,
      (p196.join (p200.join p203))⟩

end Lantern.X86_64.SlotsRoom
