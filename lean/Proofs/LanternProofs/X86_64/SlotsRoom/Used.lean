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

theorem blockUsed (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).atUsed h steps z s →
    ∃ t, (backend e m a).atNeed h steps z t ∧ (backend e m a).segment s t (checkUsed a h z .x86_64) := by
  intro s104 h steps z rs cur hs
  obtain ⟨h104,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  have room := cur.valid.room
  obtain ⟨s107,E104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
  have p104 := atom ha h104 (op:=i104) rfl (by change 107 ≤ 265;decide) E104 rfl rfl rfl .none rfl
  obtain ⟨T104,U104,k104⟩ := i104Write h104.atPc E104
  obtain ⟨h107,m104⟩ := h104.same T104
  have v104 : s107.regs.get .rcx = addr (a.state+z.row.field) := by rw [U104,arg6,arg0,BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s110,E107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  have L107 : s107.regs.get .rcx = addr (a.state+z.row.field) := by rw [v104]
  have A107 : accessOf i107 s107 = [⟨false,addr (a.state+z.row.field),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i107,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L107
  have p107 := atom ha h107 (op:=i107) rfl (by change 110 ≤ 265;decide) E107 rfl rfl rfl (.read (a.state+z.row.field)) A107
  obtain ⟨T107,U107,k107⟩ := i107Write h107.atPc E107
  obtain ⟨h110,m107⟩ := h107.same T107
  have v107 : s110.regs.get .rdx = addr (z.first) := by rw [U107,L107,h107.read ha he (cur.offsetWord he) (cur.valid.firstEq)] <;> rfl
  obtain ⟨s113,E110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
  have p110 := atom ha h110 (op:=i110) rfl (by change 113 ≤ 265;decide) E110 rfl rfl rfl .none rfl
  obtain ⟨T110,U110,k110⟩ := i110Write h110.atPc E110
  obtain ⟨h113,m110⟩ := h110.same T110
  have v110 : s113.regs.get .rax = addr (z.last-z.first) := by rw [U110,((k107 .rax (by decide)).trans ((k104 .rax (by decide)).trans arg7)),v107,addrMinus (show z.first ≤ z.last by omega)] <;> rfl
  obtain ⟨s117,E113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  have L113 : s113.regs.get .rcx + 8 = addr (a.state+z.row.field+8) := by rw [((k110 .rcx (by decide)).trans ((k107 .rcx (by decide)).trans v104))] <;> exact addrPlus _ 8
  have A113 : accessOf i113 s113 = [⟨false,addr (a.state+z.row.field+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L113
  have p113 := atom ha h113 (op:=i113) rfl (by change 117 ≤ 265;decide) E113 rfl rfl rfl (.read (a.state+z.row.field+8)) A113
  obtain ⟨T113,U113,k113⟩ := i113Write h113.atPc E113
  obtain ⟨h117,m113⟩ := h113.same T113
  have v113 : s117.regs.get .rdx = addr (z.count) := by rw [U113,L113,h113.read ha he (cur.countWord he) (cur.valid.countEq)] <;> rfl
  obtain ⟨s121,E117⟩ : ∃ t, t = step i117 s117 := ⟨_,rfl⟩
  have L117 : s117.regs.get .r10 + 16 = addr (a.table+h+16) := by rw [((k113 .r10 (by decide)).trans ((k110 .r10 (by decide)).trans ((k107 .r10 (by decide)).trans ((k104 .r10 (by decide)).trans arg2))))] <;> exact addrPlus _ 16
  have A117 : accessOf i117 s117 = [⟨false,addr (a.table+h+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L117
  have p117 := atom ha h117 (op:=i117) rfl (by change 121 ≤ 265;decide) E117 rfl rfl rfl (.read (a.table+h+16)) A117
  obtain ⟨T117,U117,k117⟩ := i117Write h117.atPc E117
  obtain ⟨h121,m117⟩ := h117.same T117
  have v117 : s121.regs.get .rcx = addr (z.row.stride) := by rw [U117,L117,h117.read ha he (cur.tableWord he (by decide) (by decide)) (cur.loaded.stride)] <;> rfl
  obtain ⟨s125,E121⟩ : ∃ t, t = step i121 s121 := ⟨_,rfl⟩
  have p121 := atom ha h121 (op:=i121) rfl (by change 125 ≤ 265;decide) E121 rfl rfl rfl .none rfl
  obtain ⟨T121,U121,k121⟩ := i121Write h121.atPc E121
  obtain ⟨h125,m121⟩ := h121.same T121
  have v121 : s125.regs.get .rdx = addr (z.used) := by rw [U121,((k117 .rdx (by decide)).trans v113),v117,addrMul] <;> rfl
  obtain ⟨s128,E125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  have p125 := atom ha h125 (op:=i125) rfl (by change 128 ≤ 265;decide) E125 rfl rfl rfl .none rfl
  obtain ⟨T125,U125,k125⟩ := i125Write h125.atPc E125
  obtain ⟨h128,m125⟩ := h125.same T125
  have v125 : s128.regs.get .rax = addr (z.free) := by rw [U125,((k121 .rax (by decide)).trans ((k117 .rax (by decide)).trans ((k113 .rax (by decide)).trans v110))),v121,addrMinus (show z.used ≤ z.last-z.first by omega)] <;> rfl
  exact ⟨s128,⟨h128,
      ((k125 .rdi (by decide)).trans ((k121 .rdi (by decide)).trans ((k117 .rdi (by decide)).trans ((k113 .rdi (by decide)).trans ((k110 .rdi (by decide)).trans ((k107 .rdi (by decide)).trans ((k104 .rdi (by decide)).trans arg0))))))),
      ((k125 .r8 (by decide)).trans ((k121 .r8 (by decide)).trans ((k117 .r8 (by decide)).trans ((k113 .r8 (by decide)).trans ((k110 .r8 (by decide)).trans ((k107 .r8 (by decide)).trans ((k104 .r8 (by decide)).trans arg1))))))),
      ((k125 .r10 (by decide)).trans ((k121 .r10 (by decide)).trans ((k117 .r10 (by decide)).trans ((k113 .r10 (by decide)).trans ((k110 .r10 (by decide)).trans ((k107 .r10 (by decide)).trans ((k104 .r10 (by decide)).trans arg2))))))),
      ((k125 .r9 (by decide)).trans ((k121 .r9 (by decide)).trans ((k117 .r9 (by decide)).trans ((k113 .r9 (by decide)).trans ((k110 .r9 (by decide)).trans ((k107 .r9 (by decide)).trans ((k104 .r9 (by decide)).trans arg3))))))),
      ((k125 .r11 (by decide)).trans ((k121 .r11 (by decide)).trans ((k117 .r11 (by decide)).trans ((k113 .r11 (by decide)).trans ((k110 .r11 (by decide)).trans ((k107 .r11 (by decide)).trans ((k104 .r11 (by decide)).trans arg4))))))),
      ((k125 .rsi (by decide)).trans ((k121 .rsi (by decide)).trans ((k117 .rsi (by decide)).trans ((k113 .rsi (by decide)).trans ((k110 .rsi (by decide)).trans ((k107 .rsi (by decide)).trans ((k104 .rsi (by decide)).trans arg5))))))),
      v125,
      ((k125 .rbx (by decide)).trans ((k121 .rbx (by decide)).trans ((k117 .rbx (by decide)).trans ((k113 .rbx (by decide)).trans ((k110 .rbx (by decide)).trans ((k107 .rbx (by decide)).trans ((k104 .rbx (by decide)).trans arg8))))))),
      ((k125 .rbp (by decide)).trans ((k121 .rbp (by decide)).trans ((k117 .rbp (by decide)).trans ((k113 .rbp (by decide)).trans ((k110 .rbp (by decide)).trans ((k107 .rbp (by decide)).trans ((k104 .rbp (by decide)).trans arg9))))))),
      ((k125 .r12 (by decide)).trans ((k121 .r12 (by decide)).trans ((k117 .r12 (by decide)).trans ((k113 .r12 (by decide)).trans ((k110 .r12 (by decide)).trans ((k107 .r12 (by decide)).trans ((k104 .r12 (by decide)).trans arg10))))))),
      ((k125 .r13 (by decide)).trans ((k121 .r13 (by decide)).trans ((k117 .r13 (by decide)).trans ((k113 .r13 (by decide)).trans ((k110 .r13 (by decide)).trans ((k107 .r13 (by decide)).trans ((k104 .r13 (by decide)).trans arg11))))))),
      ((k125 .r14 (by decide)).trans ((k121 .r14 (by decide)).trans ((k117 .r14 (by decide)).trans ((k113 .r14 (by decide)).trans ((k110 .r14 (by decide)).trans ((k107 .r14 (by decide)).trans ((k104 .r14 (by decide)).trans arg12))))))),
      ((k125 .r15 (by decide)).trans ((k121 .r15 (by decide)).trans ((k117 .r15 (by decide)).trans ((k113 .r15 (by decide)).trans ((k110 .r15 (by decide)).trans ((k107 .r15 (by decide)).trans ((k104 .r15 (by decide)).trans arg13))))))),
      ((congrArg Mem.read m125).trans ((congrArg Mem.read m121).trans ((congrArg Mem.read m117).trans ((congrArg Mem.read m113).trans ((congrArg Mem.read m110).trans ((congrArg Mem.read m107).trans ((congrArg Mem.read m104).trans mem)))))))⟩,
    (p104.join (p107.join (p110.join (p113.join (p117.join (p121.join p125))))))⟩

end Lantern.X86_64.SlotsRoom
