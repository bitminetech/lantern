import LanternProofs.ARM64.SeenAddBlock.Packed

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


open lantern_app_store_slot (get put movZStep addRegStep)

theorem reachTarget {e a l} (h : Layout e a l) :
    e.base + 72#64 + ((callImm (e.base+72#64) l.target).signExtend 64 <<< 2) = l.target := by
  rw [h.reach];bv_omega

theorem FrameMemory.push {e m a m₀} {mem : Arm64.Memory} (ha : Admit e m a) (hm : FrameMemory e m₀ mem)
    {k : Nat} (hk : k + 8 ≤ 112) (value : Lantern.Reference.Address) :
    FrameMemory e m₀ (mem.write64 (cell e a k) value) :=
  FrameMemory.store (s:={e.state with mem:=mem}) ha hm hk value

theorem savedOther {e m a} (v : Admit e m a) (mem : Arm64.Memory)
    (p q : Nat) (hp : p+8 ≤ 112) (hq : q+8 ≤ 112)
    (sep : p+8 ≤ q ∨ q+8 ≤ p) (x : BitVec 64) :
    (mem.write64 (cell e a p) x).read64 (cell e a q) = mem.read64 (cell e a q) :=
  readBeforeWrite _ _ (slotFits v hp) (slotFits v hq) (by unfold Apart;omega)

theorem savedSelf {e m a} (v : Admit e m a) (mem : Arm64.Memory)
    (p : Nat) (hp : p+8 ≤ 112) (x : BitVec 64) :
    (mem.write64 (cell e a p) x).read64 (cell e a p) = x :=
  readStored _ _ _ (slotFits v hp)


theorem moveQ (p : Program) (s : State) :
    p.evalInst i16 s = (s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 2#5))).advancePC := by
  simp [i16,Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
    State.readReg,State.writeReg,show s.readReg64 .xzr = 0 from rfl,BitVec.zero_or]

def preTrace (e : Env) (a : Args) (l : Site) :=
  saveTrace e a ++ [row e a 8 [⟨false,addr a.payload,8⟩],
    row e a 12 [⟨false,addr a.slot,8⟩],
    row e a 16 [⟨true,cell e a 16,8⟩,⟨true,cell e a 24,8⟩],
    row e a 20 [⟨true,cell e a 32,8⟩,⟨true,cell e a 40,8⟩],
    row e a 24 [⟨false,addr (a.seen+40),8⟩,⟨false,addr (a.seen+48),8⟩],
    row e a 28 [],
    row e a 32 [],
    row e a 36 [],
    row e a 40 [⟨true,cell e a 80,8⟩,⟨true,cell e a 88,8⟩],
    row e a 44 [⟨true,cell e a 104,8⟩],
    row e a 48 [⟨false,addr (a.root+0),8⟩,⟨false,addr (a.root+8),8⟩],
    row e a 52 [⟨true,cell e a 48,8⟩,⟨true,cell e a 56,8⟩],
    row e a 56 [⟨false,addr (a.root+16),8⟩,⟨false,addr (a.root+24),8⟩],
    row e a 60 [⟨true,cell e a 64,8⟩,⟨true,cell e a 72,8⟩],
    row e a 64 [],
    row e a 68 [],
    row e a 72 [] (some l.target)]

structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) : Prop where
  ready : Ready e m a l s
  lr : s.readReg64 (argReg 30) = e.base + 76
  rest : ∀ i, 18 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  kept : SavedWords e a s 2
  fp : floatingState s = floatingState e.state
  packed : Packed e m a s
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ ev)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}

theorem beginCall (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) : ∃ s, Pre e m a l s := by
  obtain ⟨s2,_,run,_,pc2,sp2,live2,fm2,sv,regs,fp2,rfl⟩ := setFrameReg v
  have arg0 : s2.readReg64 (.gpr 0#5) = addr a.seen := (regs 0#5 (by decide)).trans (v.entry.argRegs 0 (by simp [argsList]))
  have arg1 : s2.readReg64 (.gpr 1#5) = addr a.root := (regs 1#5 (by decide)).trans (v.entry.argRegs 1 (by simp [argsList]))
  have arg2 : s2.readReg64 (.gpr 2#5) = addr a.payload := (regs 2#5 (by decide)).trans (v.entry.argRegs 2 (by simp [argsList]))
  have arg3 : s2.readReg64 (.gpr 3#5) = addr a.slot := (regs 3#5 (by decide)).trans (v.entry.argRegs 3 (by simp [argsList]))
  have ad2 : s2.readReg64 (.gpr 2#5) + 0#64 = addr a.payload := by rw [arg2];rw [BitVec.add_zero]
  obtain ⟨can2_0,val2_0⟩ := readOriginal (s:=s2) v fm2 a.payload ent.pay.fit ent.pay.rd
  obtain ⟨s3,eq2⟩ : ∃ y, y = (s2.writeReg64 (.gpr 2#5) (addr (u64At m a.payload))).advancePC := ⟨_,rfl⟩
  have step2 : e.prog.evalInst i2 s2 = s3 := by
    have hv := ldrQ e.prog s2 2#5 2#5 0#64 (by rw [ad2];exact can2_0)
    rw [ad2,val2_0] at hv
    rw [eq2];exact hv
  have p2 := flatOne (s:=s2) v.matching fm2.loaded live2 pc2 (by decide) (by decide) dec2 rfl rfl step2
  have evt2 : e.mkEvent i2 s2 = row e a 8 [⟨false,addr a.payload,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s2.pc s2.sp [⟨false,s2.readReg64 (.gpr 2#5) + 0#64,8⟩] none = _
    rw [ad2,pc2,sp2] <;> rfl
  rw [evt2] at p2
  have pc3 : s3.pc = wrapperPC e 12 := by rw [eq2];change s2.pc + 4#64 = _;rw [pc2,advancePc]
  have sp3 : s3.sp = addr (frameBase e a) := by rw [eq2];exact sp2
  have live3 : s3.status = .Running := by rw [eq2];exact live2
  have fp3 : floatingState s3 = floatingState e.state := by rw [eq2];exact fp2
  have fm3 : FrameMemory e m s3.mem := by
    rw [eq2];exact fm2
  have mem3 : s3.mem = s2.mem := by rw [eq2] <;> rfl
  have reg3 (g : BitVec 5) (ne2 : g ≠ 2#5) : s3.readReg64 (.gpr g) = s2.readReg64 (.gpr g) := by
    rw [eq2,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne2]
  have set3_2 : s3.readReg64 (.gpr 2#5) = addr (u64At m a.payload) := by
    rw [eq2,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  have ad3 : s3.readReg64 (.gpr 3#5) + 0#64 = addr a.slot := by rw [reg3 _ (by decide),arg3];rw [BitVec.add_zero]
  obtain ⟨can3_0,val3_0⟩ := readOriginal (s:=s3) v fm3 a.slot ent.time.fit ent.time.rd
  obtain ⟨s4,eq3⟩ : ∃ y, y = (s3.writeReg64 (.gpr 3#5) (addr (u64At m a.slot))).advancePC := ⟨_,rfl⟩
  have step3 : e.prog.evalInst i3 s3 = s4 := by
    have hv := ldrQ e.prog s3 3#5 3#5 0#64 (by rw [ad3];exact can3_0)
    rw [ad3,val3_0] at hv
    rw [eq3];exact hv
  have p3 := flatOne (s:=s3) v.matching fm3.loaded live3 pc3 (by decide) (by decide) dec3 rfl rfl step3
  have evt3 : e.mkEvent i3 s3 = row e a 12 [⟨false,addr a.slot,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s3.pc s3.sp [⟨false,s3.readReg64 (.gpr 3#5) + 0#64,8⟩] none = _
    rw [ad3,pc3,sp3] <;> rfl
  rw [evt3] at p3
  have pc4 : s4.pc = wrapperPC e 16 := by rw [eq3];change s3.pc + 4#64 = _;rw [pc3,advancePc]
  have sp4 : s4.sp = addr (frameBase e a) := by rw [eq3];exact sp3
  have live4 : s4.status = .Running := by rw [eq3];exact live3
  have fp4 : floatingState s4 = floatingState e.state := by rw [eq3];exact fp3
  have fm4 : FrameMemory e m s4.mem := by
    rw [eq3];exact fm3
  have mem4 : s4.mem = s3.mem := by rw [eq3] <;> rfl
  have reg4 (g : BitVec 5) (ne3 : g ≠ 3#5) : s4.readReg64 (.gpr g) = s3.readReg64 (.gpr g) := by
    rw [eq3,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne3]
  have set4_3 : s4.readReg64 (.gpr 3#5) = addr (u64At m a.slot) := by
    rw [eq3,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  have ad4 : s4.readReg64 .sp + 16#64 = cell e a 16 := by
    change s4.sp + 16#64 = _;rw [sp4];exact frameAddress e a 16
  have hi4 : cell e a 16 + 8#64 = cell e a 24 := by
    exact (BitVec.ofNat_add (frameBase e a+16) 8).symm
  obtain ⟨s5,eq4⟩ : ∃ y, y = (s4.setMem ((s4.mem.write64 (cell e a 16) (addr a.seen)).write64 (cell e a 24) (addr a.root))).advancePC := ⟨_,rfl⟩
  have step4 : e.prog.evalInst i4 s4 = s5 := by
    have hv := stpQ e.prog s4 0#5 1#5 .sp 16#64 (cell e a 16) (frameSpAligned (s:=s4) v sp4) ad4 (slotCanWrite v fm4 (k:=16) (by decide)) (by rw [hi4];exact slotCanWrite v fm4 (k:=24) (by decide))
    rw [hi4,reg4 _ (by decide),reg3 _ (by decide),arg0,reg4 _ (by decide),reg3 _ (by decide),arg1] at hv
    rw [eq4];exact hv
  have p4 := flatOne (s:=s4) v.matching fm4.loaded live4 pc4 (by decide) (by decide) dec4 rfl rfl step4
  have evt4 : e.mkEvent i4 s4 = row e a 16 [⟨true,cell e a 16,8⟩,⟨true,cell e a 24,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s4.pc s4.sp [⟨true,s4.readReg64 .sp + 16#64,8⟩,⟨true,s4.readReg64 .sp + 16#64 + 8#64,8⟩] none = _
    rw [ad4,hi4,pc4,sp4] <;> rfl
  rw [evt4] at p4
  have pc5 : s5.pc = wrapperPC e 20 := by rw [eq4];change s4.pc + 4#64 = _;rw [pc4,advancePc]
  have sp5 : s5.sp = addr (frameBase e a) := by rw [eq4];exact sp4
  have live5 : s5.status = .Running := by rw [eq4];exact live4
  have fp5 : floatingState s5 = floatingState e.state := by rw [eq4];exact fp4
  have fm5 : FrameMemory e m s5.mem := by
    rw [eq4];exact ((fm4.push v (k:=16) (by decide) (addr a.seen)).push v (k:=24) (by decide) (addr a.root))
  have mem5 : s5.mem = ((s4.mem.write64 (cell e a 16) (addr a.seen)).write64 (cell e a 24) (addr a.root)) := by rw [eq4] <;> rfl
  have reg5 (g : BitVec 5) : s5.readReg64 (.gpr g) = s4.readReg64 (.gpr g) := by rw [eq4] <;> rfl

  have ad5 : s5.readReg64 .sp + 32#64 = cell e a 32 := by
    change s5.sp + 32#64 = _;rw [sp5];exact frameAddress e a 32
  have hi5 : cell e a 32 + 8#64 = cell e a 40 := by
    exact (BitVec.ofNat_add (frameBase e a+32) 8).symm
  obtain ⟨s6,eq5⟩ : ∃ y, y = (s5.setMem ((s5.mem.write64 (cell e a 32) (addr (u64At m a.payload))).write64 (cell e a 40) (addr (u64At m a.slot)))).advancePC := ⟨_,rfl⟩
  have step5 : e.prog.evalInst i5 s5 = s6 := by
    have hv := stpQ e.prog s5 2#5 3#5 .sp 32#64 (cell e a 32) (frameSpAligned (s:=s5) v sp5) ad5 (slotCanWrite v fm5 (k:=32) (by decide)) (by rw [hi5];exact slotCanWrite v fm5 (k:=40) (by decide))
    rw [hi5,reg5,reg4 _ (by decide),set3_2,reg5,set4_3] at hv
    rw [eq5];exact hv
  have p5 := flatOne (s:=s5) v.matching fm5.loaded live5 pc5 (by decide) (by decide) dec5 rfl rfl step5
  have evt5 : e.mkEvent i5 s5 = row e a 20 [⟨true,cell e a 32,8⟩,⟨true,cell e a 40,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s5.pc s5.sp [⟨true,s5.readReg64 .sp + 32#64,8⟩,⟨true,s5.readReg64 .sp + 32#64 + 8#64,8⟩] none = _
    rw [ad5,hi5,pc5,sp5] <;> rfl
  rw [evt5] at p5
  have pc6 : s6.pc = wrapperPC e 24 := by rw [eq5];change s5.pc + 4#64 = _;rw [pc5,advancePc]
  have sp6 : s6.sp = addr (frameBase e a) := by rw [eq5];exact sp5
  have live6 : s6.status = .Running := by rw [eq5];exact live5
  have fp6 : floatingState s6 = floatingState e.state := by rw [eq5];exact fp5
  have fm6 : FrameMemory e m s6.mem := by
    rw [eq5];exact ((fm5.push v (k:=32) (by decide) (addr (u64At m a.payload))).push v (k:=40) (by decide) (addr (u64At m a.slot)))
  have mem6 : s6.mem = ((s5.mem.write64 (cell e a 32) (addr (u64At m a.payload))).write64 (cell e a 40) (addr (u64At m a.slot))) := by rw [eq5] <;> rfl
  have reg6 (g : BitVec 5) : s6.readReg64 (.gpr g) = s5.readReg64 (.gpr g) := by rw [eq5] <;> rfl

  have ad6 : s6.readReg64 (.gpr 0#5) + 40#64 = addr (a.seen+40) := by rw [reg6,reg5,reg4 _ (by decide),reg3 _ (by decide),arg0];exact (BitVec.ofNat_add ..).symm
  obtain ⟨can6_0,val6_0⟩ := readOriginal (s:=s6) v fm6 (a.seen+40) (ent.header 40 (by decide) (by decide)).fit (ent.header 40 (by decide) (by decide)).rd
  obtain ⟨can6_1,val6_1⟩ := readOriginal (s:=s6) v fm6 (a.seen+48) (ent.header 48 (by decide) (by decide)).fit (ent.header 48 (by decide) (by decide)).rd
  have hi6 : addr (a.seen+40) + 8#64 = addr (a.seen+48) := by
    exact (BitVec.ofNat_add (a.seen+40) 8).symm
  obtain ⟨s7,eq6⟩ : ∃ y, y = ((s6.writeReg64 (.gpr 9#5) (addr a.blocks)).writeReg64 (.gpr 10#5) (addr a.count)).advancePC := ⟨_,rfl⟩
  have step6 : e.prog.evalInst i6 s6 = s7 := by
    have hv := ldpQ e.prog s6 9#5 10#5 (.gpr 0#5) 40#64 (addr (a.seen+40)) rfl ad6 (can6_0) (by rw [hi6];exact can6_1)
    rw [hi6,val6_0,val6_1,ent.blocksEq,show u64At m (a.seen+48) = a.count from ent.countEq] at hv
    rw [eq6];exact hv
  have p6 := flatOne (s:=s6) v.matching fm6.loaded live6 pc6 (by decide) (by decide) dec6 rfl rfl step6
  have evt6 : e.mkEvent i6 s6 = row e a 24 [⟨false,addr (a.seen+40),8⟩,⟨false,addr (a.seen+48),8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s6.pc s6.sp [⟨false,s6.readReg64 (.gpr 0#5) + 40#64,8⟩,⟨false,s6.readReg64 (.gpr 0#5) + 40#64 + 8#64,8⟩] none = _
    rw [ad6,hi6,pc6,sp6] <;> rfl
  rw [evt6] at p6
  have pc7 : s7.pc = wrapperPC e 28 := by rw [eq6];change s6.pc + 4#64 = _;rw [pc6,advancePc]
  have sp7 : s7.sp = addr (frameBase e a) := by rw [eq6];exact sp6
  have live7 : s7.status = .Running := by rw [eq6];exact live6
  have fp7 : floatingState s7 = floatingState e.state := by rw [eq6];exact fp6
  have fm7 : FrameMemory e m s7.mem := by
    rw [eq6];exact fm6
  have mem7 : s7.mem = s6.mem := by rw [eq6] <;> rfl
  have reg7 (g : BitVec 5) (ne9 : g ≠ 9#5) (ne10 : g ≠ 10#5) : s7.readReg64 (.gpr g) = s6.readReg64 (.gpr g) := by
    rw [eq6,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne10,writeReg64_readReg64_diff _ _ _ _ ne9]
  have set7_9 : s7.readReg64 (.gpr 9#5) = addr a.blocks := by
    rw [eq6,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (by decide),writeReg64_readReg64_same _ _ (by decide)]
  have set7_10 : s7.readReg64 (.gpr 10#5) = addr a.count := by
    rw [eq6,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  obtain ⟨s8,eq7⟩ : ∃ y, y = (s7.writeReg64 (.gpr 0#5) (addr (table a))).advancePC := ⟨_,rfl⟩
  have step7 : e.prog.evalInst i7 s7 = s8 := by
    have hv := addRegStep e.prog s7 0 0 9
    unfold put at hv
    simp only [lantern_app_store_slot.get,lantern_app_store_slot.r,argReg] at hv
    rw [reg7 _ (by decide) (by decide),reg6,reg5,reg4 _ (by decide),reg3 _ (by decide),arg0,set7_9,← BitVec.ofNat_add] at hv
    rw [eq7];exact hv
  have p7 := flatOne (s:=s7) v.matching fm7.loaded live7 pc7 (by decide) (by decide) dec7 rfl rfl step7
  have evt7 : e.mkEvent i7 s7 = row e a 28 [] := by
    rw [v.matching.mkEvent]
    change Event.mk s7.pc s7.sp [] none = _
    rw [pc7,sp7] <;> rfl
  rw [evt7] at p7
  have pc8 : s8.pc = wrapperPC e 32 := by rw [eq7];change s7.pc + 4#64 = _;rw [pc7,advancePc]
  have sp8 : s8.sp = addr (frameBase e a) := by rw [eq7];exact sp7
  have live8 : s8.status = .Running := by rw [eq7];exact live7
  have fp8 : floatingState s8 = floatingState e.state := by rw [eq7];exact fp7
  have fm8 : FrameMemory e m s8.mem := by
    rw [eq7];exact fm7
  have mem8 : s8.mem = s7.mem := by rw [eq7] <;> rfl
  have reg8 (g : BitVec 5) (ne0 : g ≠ 0#5) : s8.readReg64 (.gpr g) = s7.readReg64 (.gpr g) := by
    rw [eq7,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne0]
  have set8_0 : s8.readReg64 (.gpr 0#5) = addr (table a) := by
    rw [eq7,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  obtain ⟨s9,eq8⟩ : ∃ y, y = (s8.writeReg64 (.gpr 11#5) (48#64)).advancePC := ⟨_,rfl⟩
  have step8 : e.prog.evalInst i8 s8 = s9 := by
    have hv := movZStep e.prog s8 11 48
    unfold put at hv
    rw [eq8];exact hv
  have p8 := flatOne (s:=s8) v.matching fm8.loaded live8 pc8 (by decide) (by decide) dec8 rfl rfl step8
  have evt8 : e.mkEvent i8 s8 = row e a 32 [] := by
    rw [v.matching.mkEvent]
    change Event.mk s8.pc s8.sp [] none = _
    rw [pc8,sp8] <;> rfl
  rw [evt8] at p8
  have pc9 : s9.pc = wrapperPC e 36 := by rw [eq8];change s8.pc + 4#64 = _;rw [pc8,advancePc]
  have sp9 : s9.sp = addr (frameBase e a) := by rw [eq8];exact sp8
  have live9 : s9.status = .Running := by rw [eq8];exact live8
  have fp9 : floatingState s9 = floatingState e.state := by rw [eq8];exact fp8
  have fm9 : FrameMemory e m s9.mem := by
    rw [eq8];exact fm8
  have mem9 : s9.mem = s8.mem := by rw [eq8] <;> rfl
  have reg9 (g : BitVec 5) (ne11 : g ≠ 11#5) : s9.readReg64 (.gpr g) = s8.readReg64 (.gpr g) := by
    rw [eq8,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne11]
  have set9_11 : s9.readReg64 (.gpr 11#5) = 48#64 := by
    rw [eq8,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  obtain ⟨s10,eq9⟩ : ∃ y, y = (s9.writeReg64 (.gpr 2#5) (cell e a 48)).advancePC := ⟨_,rfl⟩
  have step9 : e.prog.evalInst i9 s9 = s10 := by
    have hv := evalAdd e.prog s9 (.gpr 2#5) .sp 48
    rw [show s9.readReg64 .sp = addr (frameBase e a) from sp9] at hv
    change _ = (s9.writeReg64 (.gpr 2#5) (addr (frameBase e a) + addr 48)).advancePC at hv
    rw [← BitVec.ofNat_add] at hv
    rw [eq9];exact hv
  have p9 := flatOne (s:=s9) v.matching fm9.loaded live9 pc9 (by decide) (by decide) dec9 rfl rfl step9
  have evt9 : e.mkEvent i9 s9 = row e a 36 [] := by
    rw [v.matching.mkEvent]
    change Event.mk s9.pc s9.sp [] none = _
    rw [pc9,sp9] <;> rfl
  rw [evt9] at p9
  have pc10 : s10.pc = wrapperPC e 40 := by rw [eq9];change s9.pc + 4#64 = _;rw [pc9,advancePc]
  have sp10 : s10.sp = addr (frameBase e a) := by rw [eq9];exact sp9
  have live10 : s10.status = .Running := by rw [eq9];exact live9
  have fp10 : floatingState s10 = floatingState e.state := by rw [eq9];exact fp9
  have fm10 : FrameMemory e m s10.mem := by
    rw [eq9];exact fm9
  have mem10 : s10.mem = s9.mem := by rw [eq9] <;> rfl
  have reg10 (g : BitVec 5) (ne2 : g ≠ 2#5) : s10.readReg64 (.gpr g) = s9.readReg64 (.gpr g) := by
    rw [eq9,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne2]
  have set10_2 : s10.readReg64 (.gpr 2#5) = cell e a 48 := by
    rw [eq9,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  have ad10 : s10.readReg64 (.gpr 2#5) + 32#64 = cell e a 80 := by
    rw [set10_2];unfold cell;rw [← BitVec.ofNat_add (frameBase e a+48) 32,Nat.add_assoc] <;> rfl
  have hi10 : cell e a 80 + 8#64 = cell e a 88 := by
    exact (BitVec.ofNat_add (frameBase e a+80) 8).symm
  obtain ⟨s11,eq10⟩ : ∃ y, y = (s10.setMem ((s10.mem.write64 (cell e a 80) (addr a.count)).write64 (cell e a 88) (48#64))).advancePC := ⟨_,rfl⟩
  have step10 : e.prog.evalInst i10 s10 = s11 := by
    have hv := stpQ e.prog s10 10#5 11#5 (.gpr 2#5) 32#64 (cell e a 80) rfl ad10 (slotCanWrite v fm10 (k:=80) (by decide)) (by rw [hi10];exact slotCanWrite v fm10 (k:=88) (by decide))
    rw [hi10,reg10 _ (by decide),reg9 _ (by decide),reg8 _ (by decide),set7_10,reg10 _ (by decide),set9_11] at hv
    rw [eq10];exact hv
  have p10 := flatOne (s:=s10) v.matching fm10.loaded live10 pc10 (by decide) (by decide) dec10 rfl rfl step10
  have evt10 : e.mkEvent i10 s10 = row e a 40 [⟨true,cell e a 80,8⟩,⟨true,cell e a 88,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s10.pc s10.sp [⟨true,s10.readReg64 (.gpr 2#5) + 32#64,8⟩,⟨true,s10.readReg64 (.gpr 2#5) + 32#64 + 8#64,8⟩] none = _
    rw [ad10,hi10,pc10,sp10] <;> rfl
  rw [evt10] at p10
  have pc11 : s11.pc = wrapperPC e 44 := by rw [eq10];change s10.pc + 4#64 = _;rw [pc10,advancePc]
  have sp11 : s11.sp = addr (frameBase e a) := by rw [eq10];exact sp10
  have live11 : s11.status = .Running := by rw [eq10];exact live10
  have fp11 : floatingState s11 = floatingState e.state := by rw [eq10];exact fp10
  have fm11 : FrameMemory e m s11.mem := by
    rw [eq10];exact ((fm10.push v (k:=80) (by decide) (addr a.count)).push v (k:=88) (by decide) (48#64))
  have mem11 : s11.mem = ((s10.mem.write64 (cell e a 80) (addr a.count)).write64 (cell e a 88) (48#64)) := by rw [eq10] <;> rfl
  have reg11 (g : BitVec 5) : s11.readReg64 (.gpr g) = s10.readReg64 (.gpr g) := by rw [eq10] <;> rfl

  have ad11 : s11.readReg64 (.gpr 2#5) + 56#64 = cell e a 104 := by
    rw [reg11,set10_2];unfold cell;rw [← BitVec.ofNat_add (frameBase e a+48) 56,Nat.add_assoc] <;> rfl
  obtain ⟨s12,eq11⟩ : ∃ y, y = (s11.setMem (s11.mem.write64 (cell e a 104) (addr (table a)))).advancePC := ⟨_,rfl⟩
  have step11 : e.prog.evalInst i11 s11 = s12 := by
    have hv := strQ e.prog s11 0#5 2#5 56#64 (by rw [ad11];exact slotCanWrite v fm11 (k:=104) (by decide))
    rw [ad11,reg11,reg10 _ (by decide),reg9 _ (by decide),set8_0] at hv
    rw [eq11];exact hv
  have p11 := flatOne (s:=s11) v.matching fm11.loaded live11 pc11 (by decide) (by decide) dec11 rfl rfl step11
  have evt11 : e.mkEvent i11 s11 = row e a 44 [⟨true,cell e a 104,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s11.pc s11.sp [⟨true,s11.readReg64 (.gpr 2#5) + 56#64,8⟩] none = _
    rw [ad11,pc11,sp11] <;> rfl
  rw [evt11] at p11
  have pc12 : s12.pc = wrapperPC e 48 := by rw [eq11];change s11.pc + 4#64 = _;rw [pc11,advancePc]
  have sp12 : s12.sp = addr (frameBase e a) := by rw [eq11];exact sp11
  have live12 : s12.status = .Running := by rw [eq11];exact live11
  have fp12 : floatingState s12 = floatingState e.state := by rw [eq11];exact fp11
  have fm12 : FrameMemory e m s12.mem := by
    rw [eq11];exact (fm11.push v (k:=104) (by decide) (addr (table a)))
  have mem12 : s12.mem = (s11.mem.write64 (cell e a 104) (addr (table a))) := by rw [eq11] <;> rfl
  have reg12 (g : BitVec 5) : s12.readReg64 (.gpr g) = s11.readReg64 (.gpr g) := by rw [eq11] <;> rfl

  have ad12 : s12.readReg64 (.gpr 1#5) + 0#64 = addr (a.root+0) := by rw [reg12,reg11,reg10 _ (by decide),reg9 _ (by decide),reg8 _ (by decide),reg7 _ (by decide) (by decide),reg6,reg5,reg4 _ (by decide),reg3 _ (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  obtain ⟨can12_0,val12_0⟩ := readOriginal (s:=s12) v fm12 (a.root+0) (ent.key 0 (by decide) (by decide)).fit (ent.key 0 (by decide) (by decide)).rd
  obtain ⟨can12_1,val12_1⟩ := readOriginal (s:=s12) v fm12 (a.root+8) (ent.key 8 (by decide) (by decide)).fit (ent.key 8 (by decide) (by decide)).rd
  have hi12 : addr (a.root+0) + 8#64 = addr (a.root+8) := by
    exact (BitVec.ofNat_add (a.root+0) 8).symm
  obtain ⟨s13,eq12⟩ : ∃ y, y = ((s12.writeReg64 (.gpr 9#5) (addr (u64At m (a.root+0)))).writeReg64 (.gpr 10#5) (addr (u64At m (a.root+8)))).advancePC := ⟨_,rfl⟩
  have step12 : e.prog.evalInst i12 s12 = s13 := by
    have hv := ldpQ e.prog s12 9#5 10#5 (.gpr 1#5) 0#64 (addr (a.root+0)) rfl ad12 (can12_0) (by rw [hi12];exact can12_1)
    rw [hi12,val12_0,val12_1] at hv
    rw [eq12];exact hv
  have p12 := flatOne (s:=s12) v.matching fm12.loaded live12 pc12 (by decide) (by decide) dec12 rfl rfl step12
  have evt12 : e.mkEvent i12 s12 = row e a 48 [⟨false,addr (a.root+0),8⟩,⟨false,addr (a.root+8),8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s12.pc s12.sp [⟨false,s12.readReg64 (.gpr 1#5) + 0#64,8⟩,⟨false,s12.readReg64 (.gpr 1#5) + 0#64 + 8#64,8⟩] none = _
    rw [ad12,hi12,pc12,sp12] <;> rfl
  rw [evt12] at p12
  have pc13 : s13.pc = wrapperPC e 52 := by rw [eq12];change s12.pc + 4#64 = _;rw [pc12,advancePc]
  have sp13 : s13.sp = addr (frameBase e a) := by rw [eq12];exact sp12
  have live13 : s13.status = .Running := by rw [eq12];exact live12
  have fp13 : floatingState s13 = floatingState e.state := by rw [eq12];exact fp12
  have fm13 : FrameMemory e m s13.mem := by
    rw [eq12];exact fm12
  have mem13 : s13.mem = s12.mem := by rw [eq12] <;> rfl
  have reg13 (g : BitVec 5) (ne9 : g ≠ 9#5) (ne10 : g ≠ 10#5) : s13.readReg64 (.gpr g) = s12.readReg64 (.gpr g) := by
    rw [eq12,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne10,writeReg64_readReg64_diff _ _ _ _ ne9]
  have set13_9 : s13.readReg64 (.gpr 9#5) = addr (u64At m (a.root+0)) := by
    rw [eq12,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (by decide),writeReg64_readReg64_same _ _ (by decide)]
  have set13_10 : s13.readReg64 (.gpr 10#5) = addr (u64At m (a.root+8)) := by
    rw [eq12,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  have ad13 : s13.readReg64 (.gpr 2#5) + 0#64 = cell e a 48 := by
    rw [reg13 _ (by decide) (by decide),reg12,reg11,set10_2];unfold cell;rw [← BitVec.ofNat_add (frameBase e a+48) 0,Nat.add_assoc] <;> rfl
  have hi13 : cell e a 48 + 8#64 = cell e a 56 := by
    exact (BitVec.ofNat_add (frameBase e a+48) 8).symm
  obtain ⟨s14,eq13⟩ : ∃ y, y = (s13.setMem ((s13.mem.write64 (cell e a 48) (addr (u64At m (a.root+0)))).write64 (cell e a 56) (addr (u64At m (a.root+8))))).advancePC := ⟨_,rfl⟩
  have step13 : e.prog.evalInst i13 s13 = s14 := by
    have hv := stpQ e.prog s13 9#5 10#5 (.gpr 2#5) 0#64 (cell e a 48) rfl ad13 (slotCanWrite v fm13 (k:=48) (by decide)) (by rw [hi13];exact slotCanWrite v fm13 (k:=56) (by decide))
    rw [hi13,set13_9,set13_10] at hv
    rw [eq13];exact hv
  have p13 := flatOne (s:=s13) v.matching fm13.loaded live13 pc13 (by decide) (by decide) dec13 rfl rfl step13
  have evt13 : e.mkEvent i13 s13 = row e a 52 [⟨true,cell e a 48,8⟩,⟨true,cell e a 56,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s13.pc s13.sp [⟨true,s13.readReg64 (.gpr 2#5) + 0#64,8⟩,⟨true,s13.readReg64 (.gpr 2#5) + 0#64 + 8#64,8⟩] none = _
    rw [ad13,hi13,pc13,sp13] <;> rfl
  rw [evt13] at p13
  have pc14 : s14.pc = wrapperPC e 56 := by rw [eq13];change s13.pc + 4#64 = _;rw [pc13,advancePc]
  have sp14 : s14.sp = addr (frameBase e a) := by rw [eq13];exact sp13
  have live14 : s14.status = .Running := by rw [eq13];exact live13
  have fp14 : floatingState s14 = floatingState e.state := by rw [eq13];exact fp13
  have fm14 : FrameMemory e m s14.mem := by
    rw [eq13];exact ((fm13.push v (k:=48) (by decide) (addr (u64At m (a.root+0)))).push v (k:=56) (by decide) (addr (u64At m (a.root+8))))
  have mem14 : s14.mem = ((s13.mem.write64 (cell e a 48) (addr (u64At m (a.root+0)))).write64 (cell e a 56) (addr (u64At m (a.root+8)))) := by rw [eq13] <;> rfl
  have reg14 (g : BitVec 5) : s14.readReg64 (.gpr g) = s13.readReg64 (.gpr g) := by rw [eq13] <;> rfl

  have ad14 : s14.readReg64 (.gpr 1#5) + 16#64 = addr (a.root+16) := by rw [reg14,reg13 _ (by decide) (by decide),reg12,reg11,reg10 _ (by decide),reg9 _ (by decide),reg8 _ (by decide),reg7 _ (by decide) (by decide),reg6,reg5,reg4 _ (by decide),reg3 _ (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  obtain ⟨can14_0,val14_0⟩ := readOriginal (s:=s14) v fm14 (a.root+16) (ent.key 16 (by decide) (by decide)).fit (ent.key 16 (by decide) (by decide)).rd
  obtain ⟨can14_1,val14_1⟩ := readOriginal (s:=s14) v fm14 (a.root+24) (ent.key 24 (by decide) (by decide)).fit (ent.key 24 (by decide) (by decide)).rd
  have hi14 : addr (a.root+16) + 8#64 = addr (a.root+24) := by
    exact (BitVec.ofNat_add (a.root+16) 8).symm
  obtain ⟨s15,eq14⟩ : ∃ y, y = ((s14.writeReg64 (.gpr 9#5) (addr (u64At m (a.root+16)))).writeReg64 (.gpr 10#5) (addr (u64At m (a.root+24)))).advancePC := ⟨_,rfl⟩
  have step14 : e.prog.evalInst i14 s14 = s15 := by
    have hv := ldpQ e.prog s14 9#5 10#5 (.gpr 1#5) 16#64 (addr (a.root+16)) rfl ad14 (can14_0) (by rw [hi14];exact can14_1)
    rw [hi14,val14_0,val14_1] at hv
    rw [eq14];exact hv
  have p14 := flatOne (s:=s14) v.matching fm14.loaded live14 pc14 (by decide) (by decide) dec14 rfl rfl step14
  have evt14 : e.mkEvent i14 s14 = row e a 56 [⟨false,addr (a.root+16),8⟩,⟨false,addr (a.root+24),8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s14.pc s14.sp [⟨false,s14.readReg64 (.gpr 1#5) + 16#64,8⟩,⟨false,s14.readReg64 (.gpr 1#5) + 16#64 + 8#64,8⟩] none = _
    rw [ad14,hi14,pc14,sp14] <;> rfl
  rw [evt14] at p14
  have pc15 : s15.pc = wrapperPC e 60 := by rw [eq14];change s14.pc + 4#64 = _;rw [pc14,advancePc]
  have sp15 : s15.sp = addr (frameBase e a) := by rw [eq14];exact sp14
  have live15 : s15.status = .Running := by rw [eq14];exact live14
  have fp15 : floatingState s15 = floatingState e.state := by rw [eq14];exact fp14
  have fm15 : FrameMemory e m s15.mem := by
    rw [eq14];exact fm14
  have mem15 : s15.mem = s14.mem := by rw [eq14] <;> rfl
  have reg15 (g : BitVec 5) (ne9 : g ≠ 9#5) (ne10 : g ≠ 10#5) : s15.readReg64 (.gpr g) = s14.readReg64 (.gpr g) := by
    rw [eq14,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne10,writeReg64_readReg64_diff _ _ _ _ ne9]
  have set15_9 : s15.readReg64 (.gpr 9#5) = addr (u64At m (a.root+16)) := by
    rw [eq14,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (by decide),writeReg64_readReg64_same _ _ (by decide)]
  have set15_10 : s15.readReg64 (.gpr 10#5) = addr (u64At m (a.root+24)) := by
    rw [eq14,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  have ad15 : s15.readReg64 (.gpr 2#5) + 16#64 = cell e a 64 := by
    rw [reg15 _ (by decide) (by decide),reg14,reg13 _ (by decide) (by decide),reg12,reg11,set10_2];unfold cell;rw [← BitVec.ofNat_add (frameBase e a+48) 16,Nat.add_assoc] <;> rfl
  have hi15 : cell e a 64 + 8#64 = cell e a 72 := by
    exact (BitVec.ofNat_add (frameBase e a+64) 8).symm
  obtain ⟨s16,eq15⟩ : ∃ y, y = (s15.setMem ((s15.mem.write64 (cell e a 64) (addr (u64At m (a.root+16)))).write64 (cell e a 72) (addr (u64At m (a.root+24))))).advancePC := ⟨_,rfl⟩
  have step15 : e.prog.evalInst i15 s15 = s16 := by
    have hv := stpQ e.prog s15 9#5 10#5 (.gpr 2#5) 16#64 (cell e a 64) rfl ad15 (slotCanWrite v fm15 (k:=64) (by decide)) (by rw [hi15];exact slotCanWrite v fm15 (k:=72) (by decide))
    rw [hi15,set15_9,set15_10] at hv
    rw [eq15];exact hv
  have p15 := flatOne (s:=s15) v.matching fm15.loaded live15 pc15 (by decide) (by decide) dec15 rfl rfl step15
  have evt15 : e.mkEvent i15 s15 = row e a 60 [⟨true,cell e a 64,8⟩,⟨true,cell e a 72,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s15.pc s15.sp [⟨true,s15.readReg64 (.gpr 2#5) + 16#64,8⟩,⟨true,s15.readReg64 (.gpr 2#5) + 16#64 + 8#64,8⟩] none = _
    rw [ad15,hi15,pc15,sp15] <;> rfl
  rw [evt15] at p15
  have pc16 : s16.pc = wrapperPC e 64 := by rw [eq15];change s15.pc + 4#64 = _;rw [pc15,advancePc]
  have sp16 : s16.sp = addr (frameBase e a) := by rw [eq15];exact sp15
  have live16 : s16.status = .Running := by rw [eq15];exact live15
  have fp16 : floatingState s16 = floatingState e.state := by rw [eq15];exact fp15
  have fm16 : FrameMemory e m s16.mem := by
    rw [eq15];exact ((fm15.push v (k:=64) (by decide) (addr (u64At m (a.root+16)))).push v (k:=72) (by decide) (addr (u64At m (a.root+24))))
  have mem16 : s16.mem = ((s15.mem.write64 (cell e a 64) (addr (u64At m (a.root+16)))).write64 (cell e a 72) (addr (u64At m (a.root+24)))) := by rw [eq15] <;> rfl
  have reg16 (g : BitVec 5) : s16.readReg64 (.gpr g) = s15.readReg64 (.gpr g) := by rw [eq15] <;> rfl

  obtain ⟨s17,eq16⟩ : ∃ y, y = (s16.writeReg64 (.gpr 1#5) (cell e a 48)).advancePC := ⟨_,rfl⟩
  have step16 : e.prog.evalInst i16 s16 = s17 := by
    have hv := moveQ e.prog s16
    rw [reg16,reg15 _ (by decide) (by decide),reg14,reg13 _ (by decide) (by decide),reg12,reg11,set10_2] at hv
    rw [eq16];exact hv
  have p16 := flatOne (s:=s16) v.matching fm16.loaded live16 pc16 (by decide) (by decide) dec16 rfl rfl step16
  have evt16 : e.mkEvent i16 s16 = row e a 64 [] := by
    rw [v.matching.mkEvent]
    change Event.mk s16.pc s16.sp [] none = _
    rw [pc16,sp16] <;> rfl
  rw [evt16] at p16
  have pc17 : s17.pc = wrapperPC e 68 := by rw [eq16];change s16.pc + 4#64 = _;rw [pc16,advancePc]
  have sp17 : s17.sp = addr (frameBase e a) := by rw [eq16];exact sp16
  have live17 : s17.status = .Running := by rw [eq16];exact live16
  have fp17 : floatingState s17 = floatingState e.state := by rw [eq16];exact fp16
  have fm17 : FrameMemory e m s17.mem := by
    rw [eq16];exact fm16
  have mem17 : s17.mem = s16.mem := by rw [eq16] <;> rfl
  have reg17 (g : BitVec 5) (ne1 : g ≠ 1#5) : s17.readReg64 (.gpr g) = s16.readReg64 (.gpr g) := by
    rw [eq16,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne1]
  have set17_1 : s17.readReg64 (.gpr 1#5) = cell e a 48 := by
    rw [eq16,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

  obtain ⟨s18,eq17⟩ : ∃ y, y = (s17.writeReg64 (.gpr 2#5) (cell e a 96)).advancePC := ⟨_,rfl⟩
  have step17 : e.prog.evalInst i17 s17 = s18 := by
    have hv := evalAdd e.prog s17 (.gpr 2#5) (.gpr 2#5) 48
    rw [reg17 _ (by decide),reg16,reg15 _ (by decide) (by decide),reg14,reg13 _ (by decide) (by decide),reg12,reg11,set10_2] at hv
    change _ = (s17.writeReg64 (.gpr 2#5) (addr (frameBase e a + 48) + addr 48)).advancePC at hv
    rw [← BitVec.ofNat_add] at hv
    rw [Nat.add_assoc] at hv
    rw [eq17];exact hv
  have p17 := flatOne (s:=s17) v.matching fm17.loaded live17 pc17 (by decide) (by decide) dec17 rfl rfl step17
  have evt17 : e.mkEvent i17 s17 = row e a 68 [] := by
    rw [v.matching.mkEvent]
    change Event.mk s17.pc s17.sp [] none = _
    rw [pc17,sp17] <;> rfl
  rw [evt17] at p17
  have pc18 : s18.pc = wrapperPC e 72 := by rw [eq17];change s17.pc + 4#64 = _;rw [pc17,advancePc]
  have sp18 : s18.sp = addr (frameBase e a) := by rw [eq17];exact sp17
  have live18 : s18.status = .Running := by rw [eq17];exact live17
  have fp18 : floatingState s18 = floatingState e.state := by rw [eq17];exact fp17
  have fm18 : FrameMemory e m s18.mem := by
    rw [eq17];exact fm17
  have mem18 : s18.mem = s17.mem := by rw [eq17] <;> rfl
  have reg18 (g : BitVec 5) (ne2 : g ≠ 2#5) : s18.readReg64 (.gpr g) = s17.readReg64 (.gpr g) := by
    rw [eq17,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne2]
  have set18_2 : s18.readReg64 (.gpr 2#5) = cell e a 96 := by
    rw [eq17,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]


  let inst := Instr.bl ((callImm (e.base+72#64) l.target).signExtend 64 <<< 2)
  let w := (s18.writeReg64 (.gpr 30#5) (e.base+76#64)).setPC l.target
  have ew : e.prog.evalInst inst s18 = w := by
    dsimp only [inst,Arm64.Program.evalInst,execInstWithSvc]
    change s18.pc = e.base + 72#64 at pc18
    rw [pc18,reachTarget h,BaseReward.bv64_add_add _ 72#64 4#64 76#64 rfl]
  have fetchCall : e.prog.fetchMem s18.mem s18.pc = some inst := by
    rw [pc18]
    exact caller_fetchAt h.code ⟨18,by decide⟩ s18.mem
      (h.code ▸ fm18.loaded) inst (dec18 _ _)
  have packed : Packed e m a s18 := by
    constructor
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 16 (by decide) (by decide) (by decide),
        savedOther v _ 64 16 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 16 (by decide) (by decide) (by decide),
        savedOther v _ 48 16 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 16 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 16 (by decide) (by decide) (by decide),
        savedOther v _ 80 16 (by decide) (by decide) (by decide),
        mem10,
        mem9,
        mem8,
        mem7,
        mem6,
        savedOther v _ 40 16 (by decide) (by decide) (by decide),
        savedOther v _ 32 16 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 24 16 (by decide) (by decide) (by decide),
        savedSelf v _ 16 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 24 (by decide) (by decide) (by decide),
        savedOther v _ 64 24 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 24 (by decide) (by decide) (by decide),
        savedOther v _ 48 24 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 24 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 24 (by decide) (by decide) (by decide),
        savedOther v _ 80 24 (by decide) (by decide) (by decide),
        mem10,
        mem9,
        mem8,
        mem7,
        mem6,
        savedOther v _ 40 24 (by decide) (by decide) (by decide),
        savedOther v _ 32 24 (by decide) (by decide) (by decide),
        mem5,
        savedSelf v _ 24 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 32 (by decide) (by decide) (by decide),
        savedOther v _ 64 32 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 32 (by decide) (by decide) (by decide),
        savedOther v _ 48 32 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 32 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 32 (by decide) (by decide) (by decide),
        savedOther v _ 80 32 (by decide) (by decide) (by decide),
        mem10,
        mem9,
        mem8,
        mem7,
        mem6,
        savedOther v _ 40 32 (by decide) (by decide) (by decide),
        savedSelf v _ 32 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 40 (by decide) (by decide) (by decide),
        savedOther v _ 64 40 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 40 (by decide) (by decide) (by decide),
        savedOther v _ 48 40 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 40 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 40 (by decide) (by decide) (by decide),
        savedOther v _ 80 40 (by decide) (by decide) (by decide),
        mem10,
        mem9,
        mem8,
        mem7,
        mem6,
        savedSelf v _ 40 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 48 (by decide) (by decide) (by decide),
        savedOther v _ 64 48 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 48 (by decide) (by decide) (by decide),
        savedSelf v _ 48 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 56 (by decide) (by decide) (by decide),
        savedOther v _ 64 56 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedSelf v _ 56 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 64 (by decide) (by decide) (by decide),
        savedSelf v _ 64 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedSelf v _ 72 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 80 (by decide) (by decide) (by decide),
        savedOther v _ 64 80 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 80 (by decide) (by decide) (by decide),
        savedOther v _ 48 80 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 80 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 80 (by decide) (by decide) (by decide),
        savedSelf v _ 80 (by decide)]
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 88 (by decide) (by decide) (by decide),
        savedOther v _ 64 88 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 88 (by decide) (by decide) (by decide),
        savedOther v _ 48 88 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 88 (by decide) (by decide) (by decide),
        mem11,
        savedSelf v _ 88 (by decide)] <;> rfl
    · rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 104 (by decide) (by decide) (by decide),
        savedOther v _ 64 104 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 104 (by decide) (by decide) (by decide),
        savedOther v _ 48 104 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedSelf v _ 104 (by decide)]

  refine ⟨w,⟨live18,rfl,sp18,?_,?_,?_,fm18,(Packed.prepare (s:=s18) v ent packed fm18)⟩,rfl,?_,?_,fp18,?_,?_⟩
  · change s18.readReg64 (.gpr 0#5) = _
    rw [reg18 _ (by decide),reg17 _ (by decide),reg16,reg15 _ (by decide) (by decide),reg14,reg13 _ (by decide) (by decide),reg12,reg11,reg10 _ (by decide),reg9 _ (by decide),set8_0]
  · change s18.readReg64 (.gpr 1#5) = _
    rw [reg18 _ (by decide),set17_1] <;> rfl
  · change s18.readReg64 (.gpr 2#5) = _
    rw [set18_2] <;> rfl

  · intro i lo hi
    have ne (k : Nat) (hk : k < 18 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide)),
      reg18 _ (ne 2 (by decide) (by decide)),
      reg17 _ (ne 1 (by decide) (by decide)),
      reg16,
      reg15 _ (ne 9 (by decide) (by decide)) (ne 10 (by decide) (by decide)),
      reg14,
      reg13 _ (ne 9 (by decide) (by decide)) (ne 10 (by decide) (by decide)),
      reg12,
      reg11,
      reg10 _ (ne 2 (by decide) (by decide)),
      reg9 _ (ne 11 (by decide) (by decide)),
      reg8 _ (ne 0 (by decide) (by decide)),
      reg7 _ (ne 9 (by decide) (by decide)) (ne 10 (by decide) (by decide)),
      reg6,
      reg5,
      reg4 _ (ne 3 (by decide) (by decide)),
      reg3 _ (ne 2 (by decide) (by decide)),

      regs _ (ne 29 (by decide) (by decide))]
  · intro k hk
    change s18.mem.read64 _ = _
    refine Eq.trans ?_ (sv k hk)
    match k with
    | 0 =>
      change s18.mem.read64 (cell e a 0) = _
      rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 0 (by decide) (by decide) (by decide),
        savedOther v _ 64 0 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 0 (by decide) (by decide) (by decide),
        savedOther v _ 48 0 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 0 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 0 (by decide) (by decide) (by decide),
        savedOther v _ 80 0 (by decide) (by decide) (by decide),
        mem10,
        mem9,
        mem8,
        mem7,
        mem6,
        savedOther v _ 40 0 (by decide) (by decide) (by decide),
        savedOther v _ 32 0 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 24 0 (by decide) (by decide) (by decide),
        savedOther v _ 16 0 (by decide) (by decide) (by decide),
        mem4,
        mem3] <;> rfl
    | 1 =>
      change s18.mem.read64 (cell e a 8) = _
      rw [mem18,
        mem17,
        mem16,
        savedOther v _ 72 8 (by decide) (by decide) (by decide),
        savedOther v _ 64 8 (by decide) (by decide) (by decide),
        mem15,
        mem14,
        savedOther v _ 56 8 (by decide) (by decide) (by decide),
        savedOther v _ 48 8 (by decide) (by decide) (by decide),
        mem13,
        mem12,
        savedOther v _ 104 8 (by decide) (by decide) (by decide),
        mem11,
        savedOther v _ 88 8 (by decide) (by decide) (by decide),
        savedOther v _ 80 8 (by decide) (by decide) (by decide),
        mem10,
        mem9,
        mem8,
        mem7,
        mem6,
        savedOther v _ 40 8 (by decide) (by decide) (by decide),
        savedOther v _ 32 8 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 24 8 (by decide) (by decide) (by decide),
        savedOther v _ 16 8 (by decide) (by decide) (by decide),
        mem4,
        mem3] <;> rfl

  · exact ⟨packed.seen,packed.root,packed.payload,packed.slot,packed.k0,packed.k8,packed.k16,packed.k24,packed.count,packed.stride,packed.tablePtr⟩
  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 s18 f (e.mkEvent inst s18 :: ev) :=
      .step live18 fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have event : e.mkEvent inst s18 = row e a 72 [] (some l.target) := by
      rw [v.matching.mkEvent]
      change s18.pc = e.base + 72#64 at pc18
      change Event.mk s18.pc s18.sp [] (some (s18.pc+((callImm (e.base+72#64) l.target).signExtend 64 <<< 2))) = _
      rw [pc18,sp18,reachTarget h] <;> rfl
    rw [event] at last
    exact (run _ _ (p2 _ _ (p3 _ _ (p4 _ _ (p5 _ _ (p6 _ _ (p7 _ _ (p8 _ _ (p9 _ _ (p10 _ _ (p11 _ _ (p12 _ _ (p13 _ _ (p14 _ _ (p15 _ _ (p16 _ _ (p17 _ _ last)))))))))))))))))

end Lantern.Proofs.ARM64.SeenAddBlock
