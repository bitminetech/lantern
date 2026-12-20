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

theorem blockCurStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .phase0 → (backend e m a).curStart s →
    ∃ t, (backend e m a).newTest (a.state+a.first 32) a.current.length (a.extent-a.first 32) t ∧ (backend e m a).segment s t (ticksCurStart a .x86_64) := by
  intro s808 hp hs
  obtain ⟨h808,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.current hp
  obtain ⟨s812,E808⟩ : ∃ t, t = step i808 s808 := ⟨_,rfl⟩
  have L808 : s808.regs.get .r10 + 32 = addr (a.table+32) := by rw [arg1] <;> exact addrPlus _ 32
  have A808 : accessOf i808 s808 = [⟨false,addr (a.table+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i808,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L808
  have p808 := atom ha h808 (op:=i808) rfl (by change 812 ≤ 868;decide) E808 rfl rfl rfl (.read (a.table+32)) A808
  obtain ⟨T808,U808,k808⟩ := i808Write h808.atPc E808
  obtain ⟨h812,m808⟩ := h808.same T808
  have v808 : s812.regs.get .rcx = addr (a.field 32) := by rw [U808,L808,h808.read ha he (he.tableWord 32 (by decide) (by decide)) (he.layout 32 (by decide) (by decide))] <;> rfl
  obtain ⟨s815,E812⟩ : ∃ t, t = step i812 s812 := ⟨_,rfl⟩
  have p812 := atom ha h812 (op:=i812) rfl (by change 815 ≤ 868;decide) E812 rfl rfl rfl .none rfl
  obtain ⟨T812,U812,k812⟩ := i812Write h812.atPc E812
  obtain ⟨h815,m812⟩ := h812.same T812
  have v812 : s815.regs.get .rcx = addr (a.slot 32) := by rw [U812,v808,((k808 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s818,E815⟩ : ∃ t, t = step i815 s815 := ⟨_,rfl⟩
  have L815 : s815.regs.get .rdi = addr (a.state) := by rw [((k812 .rdi (by decide)).trans ((k808 .rdi (by decide)).trans arg0))]
  have A815 : accessOf i815 s815 = [⟨false,addr (a.state),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i815,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L815
  have p815 := atom ha h815 (op:=i815) rfl (by change 818 ≤ 868;decide) E815 rfl rfl rfl (.read (a.state)) A815
  obtain ⟨T815,U815,k815⟩ := i815Write h815.atPc E815
  obtain ⟨h818,m815⟩ := h815.same T815
  have v815 : s818.regs.get .rdx = addr (a.extent) := by rw [U815,L815,h815.read ha he (he.sizeWord) (he.stateSize)] <;> rfl
  obtain ⟨s821,E818⟩ : ∃ t, t = step i818 s818 := ⟨_,rfl⟩
  have L818 : s818.regs.get .rcx = addr (a.slot 32) := by rw [((k815 .rcx (by decide)).trans v812)]
  have A818 : accessOf i818 s818 = [⟨false,addr (a.slot 32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i818,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L818
  have p818 := atom ha h818 (op:=i818) rfl (by change 821 ≤ 868;decide) E818 rfl rfl rfl (.read (a.slot 32)) A818
  obtain ⟨T818,U818,k818⟩ := i818Write h818.atPc E818
  obtain ⟨h821,m818⟩ := h818.same T818
  have v818 : s821.regs.get .rax = addr (a.first 32) := by rw [U818,L818,h818.read ha he (vn.start.word he) (vn.start.value)] <;> rfl
  obtain ⟨s824,E821⟩ : ∃ t, t = step i821 s821 := ⟨_,rfl⟩
  have p821 := atom ha h821 (op:=i821) rfl (by change 824 ≤ 868;decide) E821 rfl rfl rfl .none rfl
  obtain ⟨T821,U821,k821⟩ := i821Write h821.atPc E821
  obtain ⟨h824,m821⟩ := h821.same T821
  have v821 : s824.regs.get .rdx = addr (a.extent-a.first 32) := by rw [U821,((k818 .rdx (by decide)).trans v815),v818,addrMinus (Nat.le_trans (Nat.le_add_right _ _) vn.live)] <;> rfl
  obtain ⟨s828,E824⟩ : ∃ t, t = step i824 s824 := ⟨_,rfl⟩
  have L824 : s824.regs.get .rcx + 8 = addr (a.slot 32+8) := by rw [((k821 .rcx (by decide)).trans ((k818 .rcx (by decide)).trans ((k815 .rcx (by decide)).trans v812)))] <;> exact addrPlus _ 8
  have A824 : accessOf i824 s824 = [⟨false,addr (a.slot 32+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i824,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L824
  have p824 := atom ha h824 (op:=i824) rfl (by change 828 ≤ 868;decide) E824 rfl rfl rfl (.read (a.slot 32+8)) A824
  obtain ⟨T824,U824,k824⟩ := i824Write h824.atPc E824
  obtain ⟨h828,m824⟩ := h824.same T824
  have v824 : s828.regs.get .r9 = addr (a.current.length) := by rw [U824,L824,h824.read ha he (vn.word he) (vn.count)] <;> rfl
  obtain ⟨s831,E828⟩ : ∃ t, t = step i828 s828 := ⟨_,rfl⟩
  have p828 := atom ha h828 (op:=i828) rfl (by change 831 ≤ 868;decide) E828 rfl rfl rfl .none rfl
  obtain ⟨T828,U828,k828⟩ := i828Write h828.atPc E828
  obtain ⟨h831,m828⟩ := h828.same T828
  have v828 : s831.regs.get .rax = addr (a.state+a.first 32) := by rw [U828,((k824 .rax (by decide)).trans ((k821 .rax (by decide)).trans v818)),((k824 .rdi (by decide)).trans ((k821 .rdi (by decide)).trans ((k818 .rdi (by decide)).trans ((k815 .rdi (by decide)).trans ((k812 .rdi (by decide)).trans ((k808 .rdi (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl
  exact ⟨s831,⟨h831,
      ((k828 .r11 (by decide)).trans ((k824 .r11 (by decide)).trans ((k821 .r11 (by decide)).trans ((k818 .r11 (by decide)).trans ((k815 .r11 (by decide)).trans ((k812 .r11 (by decide)).trans ((k808 .r11 (by decide)).trans arg2))))))),
      v828,
      ((k828 .r9 (by decide)).trans v824),
      ((k828 .rdx (by decide)).trans ((k824 .rdx (by decide)).trans v821)),
      ((k828 .rbx (by decide)).trans ((k824 .rbx (by decide)).trans ((k821 .rbx (by decide)).trans ((k818 .rbx (by decide)).trans ((k815 .rbx (by decide)).trans ((k812 .rbx (by decide)).trans ((k808 .rbx (by decide)).trans arg3))))))),
      ((k828 .rbp (by decide)).trans ((k824 .rbp (by decide)).trans ((k821 .rbp (by decide)).trans ((k818 .rbp (by decide)).trans ((k815 .rbp (by decide)).trans ((k812 .rbp (by decide)).trans ((k808 .rbp (by decide)).trans arg4))))))),
      ((k828 .r12 (by decide)).trans ((k824 .r12 (by decide)).trans ((k821 .r12 (by decide)).trans ((k818 .r12 (by decide)).trans ((k815 .r12 (by decide)).trans ((k812 .r12 (by decide)).trans ((k808 .r12 (by decide)).trans arg5))))))),
      ((k828 .r13 (by decide)).trans ((k824 .r13 (by decide)).trans ((k821 .r13 (by decide)).trans ((k818 .r13 (by decide)).trans ((k815 .r13 (by decide)).trans ((k812 .r13 (by decide)).trans ((k808 .r13 (by decide)).trans arg6))))))),
      ((k828 .r14 (by decide)).trans ((k824 .r14 (by decide)).trans ((k821 .r14 (by decide)).trans ((k818 .r14 (by decide)).trans ((k815 .r14 (by decide)).trans ((k812 .r14 (by decide)).trans ((k808 .r14 (by decide)).trans arg7))))))),
      ((k828 .r15 (by decide)).trans ((k824 .r15 (by decide)).trans ((k821 .r15 (by decide)).trans ((k818 .r15 (by decide)).trans ((k815 .r15 (by decide)).trans ((k812 .r15 (by decide)).trans ((k808 .r15 (by decide)).trans arg8))))))),
      ((congrArg Mem.read m828).trans ((congrArg Mem.read m824).trans ((congrArg Mem.read m821).trans ((congrArg Mem.read m818).trans ((congrArg Mem.read m815).trans ((congrArg Mem.read m812).trans ((congrArg Mem.read m808).trans mem)))))))⟩,
    (p808.join (p812.join (p815.join (p818.join (p821.join (p824.join p828))))))⟩

end Lantern.X86_64.BlockRoom
