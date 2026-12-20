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

theorem blockNewItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → (backend e m a).newItem p ns.length left s →
    ∃ t, (backend e m a).newTest (p+n) ns.length (left-n) t ∧ (backend e m a).segment s t (ticksNewItem p .x86_64) := by
  intro s836 p n ns left w hl hs
  obtain ⟨h836,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s839,E836⟩ : ∃ t, t = step i836 s836 := ⟨_,rfl⟩
  have L836 : s836.regs.get .rax = addr (p) := by rw [arg1]
  have A836 : accessOf i836 s836 = [⟨false,addr (p),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i836,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L836
  have p836 := atom ha h836 (op:=i836) rfl (by change 839 ≤ 868;decide) E836 rfl rfl rfl (.read (p)) A836
  obtain ⟨T836,U836,k836⟩ := i836Write h836.atPc E836
  obtain ⟨h839,m836⟩ := h836.same T836
  have v836 : s839.regs.get .rcx = addr (n) := by rw [U836,L836,h836.read ha he (w.word he) (w.read)] <;> rfl
  obtain ⟨s842,E839⟩ : ∃ t, t = step i839 s839 := ⟨_,rfl⟩
  have p839 := atom ha h839 (op:=i839) rfl (by change 842 ≤ 868;decide) E839 rfl rfl rfl .none rfl
  obtain ⟨T839,U839,k839⟩ := i839Write h839.atPc E839
  obtain ⟨h842,m839⟩ := h839.same T839
  have v839 : s842.regs.get .rdx = addr (left-n) := by rw [U839,((k836 .rdx (by decide)).trans arg3),v836,addrMinus hl] <;> rfl
  obtain ⟨s845,E842⟩ : ∃ t, t = step i842 s842 := ⟨_,rfl⟩
  have p842 := atom ha h842 (op:=i842) rfl (by change 845 ≤ 868;decide) E842 rfl rfl rfl .none rfl
  obtain ⟨T842,U842,k842⟩ := i842Write h842.atPc E842
  obtain ⟨h845,m842⟩ := h842.same T842
  have v842 : s845.regs.get .rax = addr (p+n) := by rw [U842,((k839 .rax (by decide)).trans ((k836 .rax (by decide)).trans arg1)),((k839 .rcx (by decide)).trans v836),addrPlus] <;> rfl
  have dec : addr (ns.length+1) - addr 1 = addr ns.length := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨s849,E845⟩ : ∃ t, t = step i845 s845 := ⟨_,rfl⟩
  have p845 := atom ha h845 (op:=i845) rfl (by change 849 ≤ 868;decide) E845 rfl rfl rfl .none rfl
  obtain ⟨T845,U845,k845⟩ := i845Write h845.atPc E845
  obtain ⟨h849,m845⟩ := h845.same T845
  have v845 : s849.regs.get .r9 = addr (ns.length) := by rw [U845,((k842 .r9 (by decide)).trans ((k839 .r9 (by decide)).trans ((k836 .r9 (by decide)).trans arg2))),show (1 : Val) = addr 1 from rfl,dec] <;> rfl
  obtain ⟨s831,E849⟩ : ∃ t, t = step i849 s849 := ⟨_,rfl⟩
  have p849 := atom ha h849 (op:=i849) rfl (by change 851 ≤ 868;decide) E849 rfl rfl rfl .none rfl
  obtain ⟨T849,k849⟩ := jump849 ha h849.atPc h849.guard E849
  obtain ⟨h831,m849⟩ := h849.same T849
  exact ⟨s831,⟨h831,
      ((congrArg (fun b => b.get .r11) k849).trans ((k845 .r11 (by decide)).trans ((k842 .r11 (by decide)).trans ((k839 .r11 (by decide)).trans ((k836 .r11 (by decide)).trans arg0))))),
      ((congrArg (fun b => b.get .rax) k849).trans ((k845 .rax (by decide)).trans v842)),
      ((congrArg (fun b => b.get .r9) k849).trans v845),
      ((congrArg (fun b => b.get .rdx) k849).trans ((k845 .rdx (by decide)).trans ((k842 .rdx (by decide)).trans v839))),
      ((congrArg (fun b => b.get .rbx) k849).trans ((k845 .rbx (by decide)).trans ((k842 .rbx (by decide)).trans ((k839 .rbx (by decide)).trans ((k836 .rbx (by decide)).trans arg4))))),
      ((congrArg (fun b => b.get .rbp) k849).trans ((k845 .rbp (by decide)).trans ((k842 .rbp (by decide)).trans ((k839 .rbp (by decide)).trans ((k836 .rbp (by decide)).trans arg5))))),
      ((congrArg (fun b => b.get .r12) k849).trans ((k845 .r12 (by decide)).trans ((k842 .r12 (by decide)).trans ((k839 .r12 (by decide)).trans ((k836 .r12 (by decide)).trans arg6))))),
      ((congrArg (fun b => b.get .r13) k849).trans ((k845 .r13 (by decide)).trans ((k842 .r13 (by decide)).trans ((k839 .r13 (by decide)).trans ((k836 .r13 (by decide)).trans arg7))))),
      ((congrArg (fun b => b.get .r14) k849).trans ((k845 .r14 (by decide)).trans ((k842 .r14 (by decide)).trans ((k839 .r14 (by decide)).trans ((k836 .r14 (by decide)).trans arg8))))),
      ((congrArg (fun b => b.get .r15) k849).trans ((k845 .r15 (by decide)).trans ((k842 .r15 (by decide)).trans ((k839 .r15 (by decide)).trans ((k836 .r15 (by decide)).trans arg9))))),
      ((congrArg Mem.read m849).trans ((congrArg Mem.read m845).trans ((congrArg Mem.read m842).trans ((congrArg Mem.read m839).trans ((congrArg Mem.read m836).trans mem)))))⟩,
    (p836.join (p839.join (p842.join (p845.join p849))))⟩

end Lantern.X86_64.BlockRoom
