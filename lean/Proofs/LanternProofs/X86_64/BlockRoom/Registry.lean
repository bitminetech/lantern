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

theorem blockRegistry (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).registry s →
    ∃ t, (if a.room 8 128 a.extra then (backend e m a).balances t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksRegistry a .x86_64) := by
  intro s83 hl hs
  obtain ⟨h83,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have vr := he.registry hl
  have vp := vr.validators
  have capacity : a.room 8 128 a.extra ↔ (a.count 8+a.extra)*128 ≤ a.space 8 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s90,E83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  have L83 : s83.regs.get .rsi + 264 = addr (a.body+264) := by rw [arg1] <;> exact addrPlus _ 264
  have A83 : accessOf i83 s83 = [⟨false,addr (a.body+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L83
  have p83 := atom ha h83 (op:=i83) rfl (by change 90 ≤ 868;decide) E83 rfl rfl rfl (.read (a.body+264)) A83
  obtain ⟨T83,U83,k83⟩ := i83Write h83.atPc E83
  obtain ⟨h90,m83⟩ := h83.same T83
  have v83 : s90.regs.get .r11 = addr (a.extra) := by rw [U83,L83,h83.read ha he (he.bodyWord (p:=a.body+264) (by omega) (by have := he.bodyHeader;omega) (by have := he.bodyAligned;omega)) (show u64At m (a.body+264) = a.extra from (by rw [Args.extra,ite_eq_left hl];exact vr.deposits))] <;> rfl
  obtain ⟨s94,E90⟩ : ∃ t, t = step i90 s90 := ⟨_,rfl⟩
  have L90 : s90.regs.get .r10 + 8 = addr (a.table+8) := by rw [((k83 .r10 (by decide)).trans arg2)] <;> exact addrPlus _ 8
  have A90 : accessOf i90 s90 = [⟨false,addr (a.table+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i90,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L90
  have p90 := atom ha h90 (op:=i90) rfl (by change 94 ≤ 868;decide) E90 rfl rfl rfl (.read (a.table+8)) A90
  obtain ⟨T90,U90,k90⟩ := i90Write h90.atPc E90
  obtain ⟨h94,m90⟩ := h90.same T90
  have v90 : s94.regs.get .rcx = addr (a.field 8) := by rw [U90,L90,h90.read ha he (he.tableWord 8 (by decide) (by decide)) (he.layout 8 (by decide) (by decide))] <;> rfl
  obtain ⟨s97,E94⟩ : ∃ t, t = step i94 s94 := ⟨_,rfl⟩
  have p94 := atom ha h94 (op:=i94) rfl (by change 97 ≤ 868;decide) E94 rfl rfl rfl .none rfl
  obtain ⟨T94,U94,k94⟩ := i94Write h94.atPc E94
  obtain ⟨h97,m94⟩ := h94.same T94
  have v94 : s97.regs.get .rcx = addr (a.slot 8) := by rw [U94,v90,((k90 .rdi (by decide)).trans ((k83 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s101,E97⟩ : ∃ t, t = step i97 s97 := ⟨_,rfl⟩
  have L97 : s97.regs.get .r10 + 16 = addr (a.table+16) := by rw [((k94 .r10 (by decide)).trans ((k90 .r10 (by decide)).trans ((k83 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 16
  have A97 : accessOf i97 s97 = [⟨false,addr (a.table+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i97,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L97
  have p97 := atom ha h97 (op:=i97) rfl (by change 101 ≤ 868;decide) E97 rfl rfl rfl (.read (a.table+16)) A97
  obtain ⟨T97,U97,k97⟩ := i97Write h97.atPc E97
  obtain ⟨h101,m97⟩ := h97.same T97
  have v97 : s101.regs.get .rdx = addr (a.field 16) := by rw [U97,L97,h97.read ha he (he.tableWord 16 (by decide) (by decide)) (he.layout 16 (by decide) (by decide))] <;> rfl
  obtain ⟨s104,E101⟩ : ∃ t, t = step i101 s101 := ⟨_,rfl⟩
  have p101 := atom ha h101 (op:=i101) rfl (by change 104 ≤ 868;decide) E101 rfl rfl rfl .none rfl
  obtain ⟨T101,U101,k101⟩ := i101Write h101.atPc E101
  obtain ⟨h104,m101⟩ := h101.same T101
  have v101 : s104.regs.get .rdx = addr (a.slot 16) := by rw [U101,v97,((k97 .rdi (by decide)).trans ((k94 .rdi (by decide)).trans ((k90 .rdi (by decide)).trans ((k83 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s107,E104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
  have L104 : s104.regs.get .rdx = addr (a.slot 16) := by rw [v101]
  have A104 : accessOf i104 s104 = [⟨false,addr (a.slot 16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L104
  have p104 := atom ha h104 (op:=i104) rfl (by change 107 ≤ 868;decide) E104 rfl rfl rfl (.read (a.slot 16)) A104
  obtain ⟨T104,U104,k104⟩ := i104Write h104.atPc E104
  obtain ⟨h107,m104⟩ := h104.same T104
  have v104 : s107.regs.get .rdx = addr (a.first 16) := by rw [U104,L104,h104.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s110,E107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  have L107 : s107.regs.get .rcx = addr (a.slot 8) := by rw [((k104 .rcx (by decide)).trans ((k101 .rcx (by decide)).trans ((k97 .rcx (by decide)).trans v94)))]
  have A107 : accessOf i107 s107 = [⟨false,addr (a.slot 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i107,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L107
  have p107 := atom ha h107 (op:=i107) rfl (by change 110 ≤ 868;decide) E107 rfl rfl rfl (.read (a.slot 8)) A107
  obtain ⟨T107,U107,k107⟩ := i107Write h107.atPc E107
  obtain ⟨h110,m107⟩ := h107.same T107
  have v107 : s110.regs.get .rax = addr (a.first 8) := by rw [U107,L107,h107.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s113,E110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
  have p110 := atom ha h110 (op:=i110) rfl (by change 113 ≤ 868;decide) E110 rfl rfl rfl .none rfl
  obtain ⟨T110,U110,k110⟩ := i110Write h110.atPc E110
  obtain ⟨h113,m110⟩ := h110.same T110
  have v110 : s113.regs.get .rdx = addr (a.space 8) := by rw [U110,((k107 .rdx (by decide)).trans v104),v107,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s117,E113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  have L113 : s113.regs.get .rcx + 8 = addr (a.slot 8+8) := by rw [((k110 .rcx (by decide)).trans ((k107 .rcx (by decide)).trans ((k104 .rcx (by decide)).trans ((k101 .rcx (by decide)).trans ((k97 .rcx (by decide)).trans v94)))))] <;> exact addrPlus _ 8
  have A113 : accessOf i113 s113 = [⟨false,addr (a.slot 8+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L113
  have p113 := atom ha h113 (op:=i113) rfl (by change 117 ≤ 868;decide) E113 rfl rfl rfl (.read (a.slot 8+8)) A113
  obtain ⟨T113,U113,k113⟩ := i113Write h113.atPc E113
  obtain ⟨h117,m113⟩ := h113.same T113
  have v113 : s117.regs.get .rax = addr (a.count 8) := by rw [U113,L113,h113.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s120,E117⟩ : ∃ t, t = step i117 s117 := ⟨_,rfl⟩
  have p117 := atom ha h117 (op:=i117) rfl (by change 120 ≤ 868;decide) E117 rfl rfl rfl .none rfl
  obtain ⟨T117,U117,k117⟩ := i117Write h117.atPc E117
  obtain ⟨h120,m117⟩ := h117.same T117
  have v117 : s120.regs.get .rax = addr (a.count 8+a.extra) := by rw [U117,v113,((k113 .r11 (by decide)).trans ((k110 .r11 (by decide)).trans ((k107 .r11 (by decide)).trans ((k104 .r11 (by decide)).trans ((k101 .r11 (by decide)).trans ((k97 .r11 (by decide)).trans ((k94 .r11 (by decide)).trans ((k90 .r11 (by decide)).trans v83)))))))),addrPlus] <;> rfl
  obtain ⟨s125,E120⟩ : ∃ t, t = step i120 s120 := ⟨_,rfl⟩
  have p120 := atom ha h120 (op:=i120) rfl (by change 125 ≤ 868;decide) E120 rfl rfl rfl .none rfl
  obtain ⟨T120,U120,k120⟩ := i120Write h120.atPc E120
  obtain ⟨h125,m120⟩ := h120.same T120
  have v120 : s125.regs.get .rcx = addr (128) := by rw [U120] <;> rfl
  obtain ⟨s129,E125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  have p125 := atom ha h125 (op:=i125) rfl (by change 129 ≤ 868;decide) E125 rfl rfl rfl .none rfl
  obtain ⟨T125,U125,k125⟩ := i125Write h125.atPc E125
  obtain ⟨h129,m125⟩ := h125.same T125
  have v125 : s129.regs.get .rax = addr ((a.count 8+a.extra)*128) := by rw [U125,((k120 .rax (by decide)).trans v117),v120,addrMul] <;> rfl
  obtain ⟨s132,E129⟩ : ∃ t, t = step i129 s129 := ⟨_,rfl⟩
  have p129 := atom ha h129 (op:=i129) rfl (by change 132 ≤ 868;decide) E129 rfl rfl rfl .none rfl
  obtain ⟨T129,F129,k129⟩ := i129Write h129.atPc E129
  obtain ⟨h132,m129⟩ := h129.same T129
  by_cases ok : (a.count 8+a.extra)*128 ≤ a.space 8
  · simp only [ite_eq_left ok]
    obtain ⟨s138,E132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
    have p132 := atom ha h132 (op:=i132) rfl (by change 138 ≤ 868;decide) E132 rfl rfl rfl .none rfl
    have flag132 : Cc.eval .b s132.flags = false := by
      rw [F129,((k125 .rdx (by decide)).trans ((k120 .rdx (by decide)).trans ((k117 .rdx (by decide)).trans ((k113 .rdx (by decide)).trans v110)))),v125,below _ _ (vp.spaceLt he) (vr.needLt (i:=8) (n:=128) (by decide) (Or.inl (by decide)) (by decide))];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T132,k132,_⟩ := jump132 ha h132.atPc h132.guard E132 false flag132
    obtain ⟨h138,m132⟩ := h132.same T132
    exact ⟨s138,⟨h138,
        ((congrArg (fun b => b.get .rdi) k132).trans ((congrArg (fun b => b.get .rdi) k129).trans ((k125 .rdi (by decide)).trans ((k120 .rdi (by decide)).trans ((k117 .rdi (by decide)).trans ((k113 .rdi (by decide)).trans ((k110 .rdi (by decide)).trans ((k107 .rdi (by decide)).trans ((k104 .rdi (by decide)).trans ((k101 .rdi (by decide)).trans ((k97 .rdi (by decide)).trans ((k94 .rdi (by decide)).trans ((k90 .rdi (by decide)).trans ((k83 .rdi (by decide)).trans arg0)))))))))))))),
        ((congrArg (fun b => b.get .rsi) k132).trans ((congrArg (fun b => b.get .rsi) k129).trans ((k125 .rsi (by decide)).trans ((k120 .rsi (by decide)).trans ((k117 .rsi (by decide)).trans ((k113 .rsi (by decide)).trans ((k110 .rsi (by decide)).trans ((k107 .rsi (by decide)).trans ((k104 .rsi (by decide)).trans ((k101 .rsi (by decide)).trans ((k97 .rsi (by decide)).trans ((k94 .rsi (by decide)).trans ((k90 .rsi (by decide)).trans ((k83 .rsi (by decide)).trans arg1)))))))))))))),
        ((congrArg (fun b => b.get .r10) k132).trans ((congrArg (fun b => b.get .r10) k129).trans ((k125 .r10 (by decide)).trans ((k120 .r10 (by decide)).trans ((k117 .r10 (by decide)).trans ((k113 .r10 (by decide)).trans ((k110 .r10 (by decide)).trans ((k107 .r10 (by decide)).trans ((k104 .r10 (by decide)).trans ((k101 .r10 (by decide)).trans ((k97 .r10 (by decide)).trans ((k94 .r10 (by decide)).trans ((k90 .r10 (by decide)).trans ((k83 .r10 (by decide)).trans arg2)))))))))))))),
        ((congrArg (fun b => b.get .r11) k132).trans ((congrArg (fun b => b.get .r11) k129).trans ((k125 .r11 (by decide)).trans ((k120 .r11 (by decide)).trans ((k117 .r11 (by decide)).trans ((k113 .r11 (by decide)).trans ((k110 .r11 (by decide)).trans ((k107 .r11 (by decide)).trans ((k104 .r11 (by decide)).trans ((k101 .r11 (by decide)).trans ((k97 .r11 (by decide)).trans ((k94 .r11 (by decide)).trans ((k90 .r11 (by decide)).trans v83))))))))))))),
        ((congrArg (fun b => b.get .rbx) k132).trans ((congrArg (fun b => b.get .rbx) k129).trans ((k125 .rbx (by decide)).trans ((k120 .rbx (by decide)).trans ((k117 .rbx (by decide)).trans ((k113 .rbx (by decide)).trans ((k110 .rbx (by decide)).trans ((k107 .rbx (by decide)).trans ((k104 .rbx (by decide)).trans ((k101 .rbx (by decide)).trans ((k97 .rbx (by decide)).trans ((k94 .rbx (by decide)).trans ((k90 .rbx (by decide)).trans ((k83 .rbx (by decide)).trans arg3)))))))))))))),
        ((congrArg (fun b => b.get .rbp) k132).trans ((congrArg (fun b => b.get .rbp) k129).trans ((k125 .rbp (by decide)).trans ((k120 .rbp (by decide)).trans ((k117 .rbp (by decide)).trans ((k113 .rbp (by decide)).trans ((k110 .rbp (by decide)).trans ((k107 .rbp (by decide)).trans ((k104 .rbp (by decide)).trans ((k101 .rbp (by decide)).trans ((k97 .rbp (by decide)).trans ((k94 .rbp (by decide)).trans ((k90 .rbp (by decide)).trans ((k83 .rbp (by decide)).trans arg4)))))))))))))),
        ((congrArg (fun b => b.get .r12) k132).trans ((congrArg (fun b => b.get .r12) k129).trans ((k125 .r12 (by decide)).trans ((k120 .r12 (by decide)).trans ((k117 .r12 (by decide)).trans ((k113 .r12 (by decide)).trans ((k110 .r12 (by decide)).trans ((k107 .r12 (by decide)).trans ((k104 .r12 (by decide)).trans ((k101 .r12 (by decide)).trans ((k97 .r12 (by decide)).trans ((k94 .r12 (by decide)).trans ((k90 .r12 (by decide)).trans ((k83 .r12 (by decide)).trans arg5)))))))))))))),
        ((congrArg (fun b => b.get .r13) k132).trans ((congrArg (fun b => b.get .r13) k129).trans ((k125 .r13 (by decide)).trans ((k120 .r13 (by decide)).trans ((k117 .r13 (by decide)).trans ((k113 .r13 (by decide)).trans ((k110 .r13 (by decide)).trans ((k107 .r13 (by decide)).trans ((k104 .r13 (by decide)).trans ((k101 .r13 (by decide)).trans ((k97 .r13 (by decide)).trans ((k94 .r13 (by decide)).trans ((k90 .r13 (by decide)).trans ((k83 .r13 (by decide)).trans arg6)))))))))))))),
        ((congrArg (fun b => b.get .r14) k132).trans ((congrArg (fun b => b.get .r14) k129).trans ((k125 .r14 (by decide)).trans ((k120 .r14 (by decide)).trans ((k117 .r14 (by decide)).trans ((k113 .r14 (by decide)).trans ((k110 .r14 (by decide)).trans ((k107 .r14 (by decide)).trans ((k104 .r14 (by decide)).trans ((k101 .r14 (by decide)).trans ((k97 .r14 (by decide)).trans ((k94 .r14 (by decide)).trans ((k90 .r14 (by decide)).trans ((k83 .r14 (by decide)).trans arg7)))))))))))))),
        ((congrArg (fun b => b.get .r15) k132).trans ((congrArg (fun b => b.get .r15) k129).trans ((k125 .r15 (by decide)).trans ((k120 .r15 (by decide)).trans ((k117 .r15 (by decide)).trans ((k113 .r15 (by decide)).trans ((k110 .r15 (by decide)).trans ((k107 .r15 (by decide)).trans ((k104 .r15 (by decide)).trans ((k101 .r15 (by decide)).trans ((k97 .r15 (by decide)).trans ((k94 .r15 (by decide)).trans ((k90 .r15 (by decide)).trans ((k83 .r15 (by decide)).trans arg8)))))))))))))),
        ((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m125).trans ((congrArg Mem.read m120).trans ((congrArg Mem.read m117).trans ((congrArg Mem.read m113).trans ((congrArg Mem.read m110).trans ((congrArg Mem.read m107).trans ((congrArg Mem.read m104).trans ((congrArg Mem.read m101).trans ((congrArg Mem.read m97).trans ((congrArg Mem.read m94).trans ((congrArg Mem.read m90).trans ((congrArg Mem.read m83).trans mem))))))))))))))⟩,
      (p83.join (p90.join (p94.join (p97.join (p101.join (p104.join (p107.join (p110.join (p113.join (p117.join (p120.join (p125.join (p129.join p132)))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
    have p132 := atom ha h132 (op:=i132) rfl (by change 138 ≤ 868;decide) E132 rfl rfl rfl .none rfl
    have flag132 : Cc.eval .b s132.flags = true := by
      rw [F129,((k125 .rdx (by decide)).trans ((k120 .rdx (by decide)).trans ((k117 .rdx (by decide)).trans ((k113 .rdx (by decide)).trans v110)))),v125,below _ _ (vp.spaceLt he) (vr.needLt (i:=8) (n:=128) (by decide) (Or.inl (by decide)) (by decide))];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T132,k132,_⟩ := jump132 ha h132.atPc h132.guard E132 true flag132
    obtain ⟨h862,m132⟩ := h132.same T132
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k132).trans ((congrArg (fun b => b.get .rbx) k129).trans ((k125 .rbx (by decide)).trans ((k120 .rbx (by decide)).trans ((k117 .rbx (by decide)).trans ((k113 .rbx (by decide)).trans ((k110 .rbx (by decide)).trans ((k107 .rbx (by decide)).trans ((k104 .rbx (by decide)).trans ((k101 .rbx (by decide)).trans ((k97 .rbx (by decide)).trans ((k94 .rbx (by decide)).trans ((k90 .rbx (by decide)).trans ((k83 .rbx (by decide)).trans arg3)))))))))))))),
        ((congrArg (fun b => b.get .rbp) k132).trans ((congrArg (fun b => b.get .rbp) k129).trans ((k125 .rbp (by decide)).trans ((k120 .rbp (by decide)).trans ((k117 .rbp (by decide)).trans ((k113 .rbp (by decide)).trans ((k110 .rbp (by decide)).trans ((k107 .rbp (by decide)).trans ((k104 .rbp (by decide)).trans ((k101 .rbp (by decide)).trans ((k97 .rbp (by decide)).trans ((k94 .rbp (by decide)).trans ((k90 .rbp (by decide)).trans ((k83 .rbp (by decide)).trans arg4)))))))))))))),
        ((congrArg (fun b => b.get .r12) k132).trans ((congrArg (fun b => b.get .r12) k129).trans ((k125 .r12 (by decide)).trans ((k120 .r12 (by decide)).trans ((k117 .r12 (by decide)).trans ((k113 .r12 (by decide)).trans ((k110 .r12 (by decide)).trans ((k107 .r12 (by decide)).trans ((k104 .r12 (by decide)).trans ((k101 .r12 (by decide)).trans ((k97 .r12 (by decide)).trans ((k94 .r12 (by decide)).trans ((k90 .r12 (by decide)).trans ((k83 .r12 (by decide)).trans arg5)))))))))))))),
        ((congrArg (fun b => b.get .r13) k132).trans ((congrArg (fun b => b.get .r13) k129).trans ((k125 .r13 (by decide)).trans ((k120 .r13 (by decide)).trans ((k117 .r13 (by decide)).trans ((k113 .r13 (by decide)).trans ((k110 .r13 (by decide)).trans ((k107 .r13 (by decide)).trans ((k104 .r13 (by decide)).trans ((k101 .r13 (by decide)).trans ((k97 .r13 (by decide)).trans ((k94 .r13 (by decide)).trans ((k90 .r13 (by decide)).trans ((k83 .r13 (by decide)).trans arg6)))))))))))))),
        ((congrArg (fun b => b.get .r14) k132).trans ((congrArg (fun b => b.get .r14) k129).trans ((k125 .r14 (by decide)).trans ((k120 .r14 (by decide)).trans ((k117 .r14 (by decide)).trans ((k113 .r14 (by decide)).trans ((k110 .r14 (by decide)).trans ((k107 .r14 (by decide)).trans ((k104 .r14 (by decide)).trans ((k101 .r14 (by decide)).trans ((k97 .r14 (by decide)).trans ((k94 .r14 (by decide)).trans ((k90 .r14 (by decide)).trans ((k83 .r14 (by decide)).trans arg7)))))))))))))),
        ((congrArg (fun b => b.get .r15) k132).trans ((congrArg (fun b => b.get .r15) k129).trans ((k125 .r15 (by decide)).trans ((k120 .r15 (by decide)).trans ((k117 .r15 (by decide)).trans ((k113 .r15 (by decide)).trans ((k110 .r15 (by decide)).trans ((k107 .r15 (by decide)).trans ((k104 .r15 (by decide)).trans ((k101 .r15 (by decide)).trans ((k97 .r15 (by decide)).trans ((k94 .r15 (by decide)).trans ((k90 .r15 (by decide)).trans ((k83 .r15 (by decide)).trans arg8)))))))))))))),
        ((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m125).trans ((congrArg Mem.read m120).trans ((congrArg Mem.read m117).trans ((congrArg Mem.read m113).trans ((congrArg Mem.read m110).trans ((congrArg Mem.read m107).trans ((congrArg Mem.read m104).trans ((congrArg Mem.read m101).trans ((congrArg Mem.read m97).trans ((congrArg Mem.read m94).trans ((congrArg Mem.read m90).trans ((congrArg Mem.read m83).trans mem))))))))))))))⟩,
      (p83.join (p90.join (p94.join (p97.join (p101.join (p104.join (p107.join (p110.join (p113.join (p117.join (p120.join (p125.join (p129.join p132)))))))))))))⟩

end Lantern.X86_64.BlockRoom
