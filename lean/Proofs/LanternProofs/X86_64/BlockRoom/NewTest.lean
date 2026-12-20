import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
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

theorem blockNewTest (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s n p left}, n < cap → (backend e m a).newTest p n left s →
    ∃ t, (if n = 0 then (backend e m a).newEnough left t else (backend e m a).newItem p (n-1) left t) ∧ (backend e m a).segment s t (ticksNewTest .x86_64) := by
  intro s831 n p left hl hs
  obtain ⟨h831,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s834,E831⟩ : ∃ t, t = step i831 s831 := ⟨_,rfl⟩
    have p831 := atom ha h831 (op:=i831) rfl (by change 834 ≤ 868;decide) E831 rfl rfl rfl .none rfl
    obtain ⟨T831,F831,k831⟩ := i831Write h831.atPc E831
    obtain ⟨h834,m831⟩ := h831.same T831
    obtain ⟨s851,E834⟩ : ∃ t, t = step i834 s834 := ⟨_,rfl⟩
    have p834 := atom ha h834 (op:=i834) rfl (by change 836 ≤ 868;decide) E834 rfl rfl rfl .none rfl
    have flag834 : Cc.eval .e s834.flags = true := by
      rw [F831,testZero];exact decide_eq_true (by rw [arg2,ok];rfl)
    obtain ⟨T834,k834,_⟩ := jump834 ha h834.atPc h834.guard E834 true flag834
    obtain ⟨h851,m834⟩ := h834.same T834
    exact ⟨s851,⟨h851,
        ((congrArg (fun b => b.get .r11) k834).trans ((congrArg (fun b => b.get .r11) k831).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k834).trans ((congrArg (fun b => b.get .rdx) k831).trans arg3)),
        ((congrArg (fun b => b.get .rbx) k834).trans ((congrArg (fun b => b.get .rbx) k831).trans arg4)),
        ((congrArg (fun b => b.get .rbp) k834).trans ((congrArg (fun b => b.get .rbp) k831).trans arg5)),
        ((congrArg (fun b => b.get .r12) k834).trans ((congrArg (fun b => b.get .r12) k831).trans arg6)),
        ((congrArg (fun b => b.get .r13) k834).trans ((congrArg (fun b => b.get .r13) k831).trans arg7)),
        ((congrArg (fun b => b.get .r14) k834).trans ((congrArg (fun b => b.get .r14) k831).trans arg8)),
        ((congrArg (fun b => b.get .r15) k834).trans ((congrArg (fun b => b.get .r15) k831).trans arg9)),
        ((congrArg Mem.read m834).trans ((congrArg Mem.read m831).trans mem))⟩,
      (p831.join p834)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s834,E831⟩ : ∃ t, t = step i831 s831 := ⟨_,rfl⟩
    have p831 := atom ha h831 (op:=i831) rfl (by change 834 ≤ 868;decide) E831 rfl rfl rfl .none rfl
    obtain ⟨T831,F831,k831⟩ := i831Write h831.atPc E831
    obtain ⟨h834,m831⟩ := h831.same T831
    obtain ⟨s836,E834⟩ : ∃ t, t = step i834 s834 := ⟨_,rfl⟩
    have p834 := atom ha h834 (op:=i834) rfl (by change 836 ≤ 868;decide) E834 rfl rfl rfl .none rfl
    have flag834 : Cc.eval .e s834.flags = false := by
      rw [F831,testZero];exact decide_eq_false (by rw [arg2];exact notZero (Nat.pos_of_ne_zero ok) hl)
    obtain ⟨T834,k834,_⟩ := jump834 ha h834.atPc h834.guard E834 false flag834
    obtain ⟨h836,m834⟩ := h834.same T834
    exact ⟨s836,⟨h836,
        ((congrArg (fun b => b.get .r11) k834).trans ((congrArg (fun b => b.get .r11) k831).trans arg0)),
        ((congrArg (fun b => b.get .rax) k834).trans ((congrArg (fun b => b.get .rax) k831).trans arg1)),
        (((congrArg (fun b => b.get .r9) k834).trans ((congrArg (fun b => b.get .r9) k831).trans arg2)).trans (congrArg addr (show n = n-1+1 by omega))),
        ((congrArg (fun b => b.get .rdx) k834).trans ((congrArg (fun b => b.get .rdx) k831).trans arg3)),
        ((congrArg (fun b => b.get .rbx) k834).trans ((congrArg (fun b => b.get .rbx) k831).trans arg4)),
        ((congrArg (fun b => b.get .rbp) k834).trans ((congrArg (fun b => b.get .rbp) k831).trans arg5)),
        ((congrArg (fun b => b.get .r12) k834).trans ((congrArg (fun b => b.get .r12) k831).trans arg6)),
        ((congrArg (fun b => b.get .r13) k834).trans ((congrArg (fun b => b.get .r13) k831).trans arg7)),
        ((congrArg (fun b => b.get .r14) k834).trans ((congrArg (fun b => b.get .r14) k831).trans arg8)),
        ((congrArg (fun b => b.get .r15) k834).trans ((congrArg (fun b => b.get .r15) k831).trans arg9)),
        ((congrArg Mem.read m834).trans ((congrArg Mem.read m831).trans mem))⟩,
      (p831.join p834)⟩

end Lantern.X86_64.BlockRoom
