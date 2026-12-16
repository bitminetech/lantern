import LanternProofs.ARM64.NodeEntryServing.Steps

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


def preTrace (e : Env) (a : Args) (l : Site) :=
  saveTrace e a ++ [row e a 8 [⟨true,cell e a 16,8⟩],
    row e a 12 [⟨true,cell e a 24,8⟩],
    row e a 16 [⟨true,cell e a 32,8⟩],
    row e a 20 [⟨true,cell e a 40,8⟩],
    row e a 24 [],
    row e a 28 [] (some l.target)]

structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) : Prop where
  ready : Ready e m a l 72 s
  lr : s.readReg64 (argReg 30) = e.base + 32
  rest : ∀ i, 18 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  kept : SavedWords e a s 2
  fp : floatingState s = floatingState e.state
  slots : Slots e a s
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ ev)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}

theorem beginCall (h : Layout e a l) (v : Admit e m a) (_ent : Entry m a) : ∃ s, Pre e m a l s := by
  obtain ⟨s2,_,run,_,pc2,sp2,live2,fm2,sv,regs,fp2,rfl⟩ := setFrameReg v
  have arg0 : s2.readReg64 (.gpr 0#5) = addr a.table := (regs 0#5 (by decide)).trans (v.entry.argRegs 0 (by simp [argsList]))
  have arg1 : s2.readReg64 (.gpr 1#5) = addr a.layout := (regs 1#5 (by decide)).trans (v.entry.argRegs 1 (by simp [argsList]))
  have arg2 : s2.readReg64 (.gpr 2#5) = addr a.block := (regs 2#5 (by decide)).trans (v.entry.argRegs 2 (by simp [argsList]))
  have arg3 : s2.readReg64 (.gpr 3#5) = addr a.out := (regs 3#5 (by decide)).trans (v.entry.argRegs 3 (by simp [argsList]))
  have ad2 : s2.readReg64 .sp + 16#64 = cell e a 16 := by
    change s2.sp + 16#64 = _;rw [sp2];exact frameAddress e a 16
  obtain ⟨s3,eq2⟩ : ∃ y, y = (s2.setMem (s2.mem.write64 (cell e a 16) (addr a.table))).advancePC := ⟨_,rfl⟩
  have step2 : e.prog.evalInst i2 s2 = s3 := by
    have hv := storeWord e.prog s2 0#5 16#64 (frameSpAligned (s:=s2) v sp2) (by change s2.mem.canWrite (s2.readReg64 .sp + 16#64) 8 = true;rw [ad2];exact slotCanWrite v fm2 (k:=16) (by decide))
    erw [ad2,arg0] at hv
    rw [eq2];exact hv
  have p2 := flatOne (s:=s2) v.matching fm2.loaded live2 pc2 (by decide) (by decide) dec2 rfl rfl step2
  have evt2 : e.mkEvent i2 s2 = row e a 8 [⟨true,cell e a 16,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s2.pc s2.sp [⟨true,s2.readReg64 .sp + 16#64,8⟩] none = _
    rw [ad2,pc2,sp2] <;> rfl
  rw [evt2] at p2
  have pc3 : s3.pc = wrapperPC e 12 := by rw [eq2];change s2.pc + 4#64 = _;rw [pc2,advancePc]
  have sp3 : s3.sp = addr (frameBase e a) := by rw [eq2];exact sp2
  have live3 : s3.status = .Running := by rw [eq2];exact live2
  have fp3 : floatingState s3 = floatingState e.state := by rw [eq2];exact fp2
  have fm3 : FrameMemory e m s3.mem := by
    rw [eq2];exact (fm2.push v (k:=16) (by decide) (addr a.table))
  have mem3 : s3.mem = (s2.mem.write64 (cell e a 16) (addr a.table)) := by rw [eq2] <;> rfl
  have reg3 (g : BitVec 5) : s3.readReg64 (.gpr g) = s2.readReg64 (.gpr g) := by rw [eq2] <;> rfl

  have ad3 : s3.readReg64 .sp + 24#64 = cell e a 24 := by
    change s3.sp + 24#64 = _;rw [sp3];exact frameAddress e a 24
  obtain ⟨s4,eq3⟩ : ∃ y, y = (s3.setMem (s3.mem.write64 (cell e a 24) (addr a.layout))).advancePC := ⟨_,rfl⟩
  have step3 : e.prog.evalInst i3 s3 = s4 := by
    have hv := storeWord e.prog s3 1#5 24#64 (frameSpAligned (s:=s3) v sp3) (by change s3.mem.canWrite (s3.readReg64 .sp + 24#64) 8 = true;rw [ad3];exact slotCanWrite v fm3 (k:=24) (by decide))
    erw [ad3,reg3,arg1] at hv
    rw [eq3];exact hv
  have p3 := flatOne (s:=s3) v.matching fm3.loaded live3 pc3 (by decide) (by decide) dec3 rfl rfl step3
  have evt3 : e.mkEvent i3 s3 = row e a 12 [⟨true,cell e a 24,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s3.pc s3.sp [⟨true,s3.readReg64 .sp + 24#64,8⟩] none = _
    rw [ad3,pc3,sp3] <;> rfl
  rw [evt3] at p3
  have pc4 : s4.pc = wrapperPC e 16 := by rw [eq3];change s3.pc + 4#64 = _;rw [pc3,advancePc]
  have sp4 : s4.sp = addr (frameBase e a) := by rw [eq3];exact sp3
  have live4 : s4.status = .Running := by rw [eq3];exact live3
  have fp4 : floatingState s4 = floatingState e.state := by rw [eq3];exact fp3
  have fm4 : FrameMemory e m s4.mem := by
    rw [eq3];exact (fm3.push v (k:=24) (by decide) (addr a.layout))
  have mem4 : s4.mem = (s3.mem.write64 (cell e a 24) (addr a.layout)) := by rw [eq3] <;> rfl
  have reg4 (g : BitVec 5) : s4.readReg64 (.gpr g) = s3.readReg64 (.gpr g) := by rw [eq3] <;> rfl

  have ad4 : s4.readReg64 .sp + 32#64 = cell e a 32 := by
    change s4.sp + 32#64 = _;rw [sp4];exact frameAddress e a 32
  obtain ⟨s5,eq4⟩ : ∃ y, y = (s4.setMem (s4.mem.write64 (cell e a 32) (addr a.block))).advancePC := ⟨_,rfl⟩
  have step4 : e.prog.evalInst i4 s4 = s5 := by
    have hv := storeWord e.prog s4 2#5 32#64 (frameSpAligned (s:=s4) v sp4) (by change s4.mem.canWrite (s4.readReg64 .sp + 32#64) 8 = true;rw [ad4];exact slotCanWrite v fm4 (k:=32) (by decide))
    erw [ad4,reg4,reg3,arg2] at hv
    rw [eq4];exact hv
  have p4 := flatOne (s:=s4) v.matching fm4.loaded live4 pc4 (by decide) (by decide) dec4 rfl rfl step4
  have evt4 : e.mkEvent i4 s4 = row e a 16 [⟨true,cell e a 32,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s4.pc s4.sp [⟨true,s4.readReg64 .sp + 32#64,8⟩] none = _
    rw [ad4,pc4,sp4] <;> rfl
  rw [evt4] at p4
  have pc5 : s5.pc = wrapperPC e 20 := by rw [eq4];change s4.pc + 4#64 = _;rw [pc4,advancePc]
  have sp5 : s5.sp = addr (frameBase e a) := by rw [eq4];exact sp4
  have live5 : s5.status = .Running := by rw [eq4];exact live4
  have fp5 : floatingState s5 = floatingState e.state := by rw [eq4];exact fp4
  have fm5 : FrameMemory e m s5.mem := by
    rw [eq4];exact (fm4.push v (k:=32) (by decide) (addr a.block))
  have mem5 : s5.mem = (s4.mem.write64 (cell e a 32) (addr a.block)) := by rw [eq4] <;> rfl
  have reg5 (g : BitVec 5) : s5.readReg64 (.gpr g) = s4.readReg64 (.gpr g) := by rw [eq4] <;> rfl

  have ad5 : s5.readReg64 .sp + 40#64 = cell e a 40 := by
    change s5.sp + 40#64 = _;rw [sp5];exact frameAddress e a 40
  obtain ⟨s6,eq5⟩ : ∃ y, y = (s5.setMem (s5.mem.write64 (cell e a 40) (addr a.out))).advancePC := ⟨_,rfl⟩
  have step5 : e.prog.evalInst i5 s5 = s6 := by
    have hv := storeWord e.prog s5 3#5 40#64 (frameSpAligned (s:=s5) v sp5) (by change s5.mem.canWrite (s5.readReg64 .sp + 40#64) 8 = true;rw [ad5];exact slotCanWrite v fm5 (k:=40) (by decide))
    erw [ad5,reg5,reg4,reg3,arg3] at hv
    rw [eq5];exact hv
  have p5 := flatOne (s:=s5) v.matching fm5.loaded live5 pc5 (by decide) (by decide) dec5 rfl rfl step5
  have evt5 : e.mkEvent i5 s5 = row e a 20 [⟨true,cell e a 40,8⟩] := by
    rw [v.matching.mkEvent]
    change Event.mk s5.pc s5.sp [⟨true,s5.readReg64 .sp + 40#64,8⟩] none = _
    rw [ad5,pc5,sp5] <;> rfl
  rw [evt5] at p5
  have pc6 : s6.pc = wrapperPC e 24 := by rw [eq5];change s5.pc + 4#64 = _;rw [pc5,advancePc]
  have sp6 : s6.sp = addr (frameBase e a) := by rw [eq5];exact sp5
  have live6 : s6.status = .Running := by rw [eq5];exact live5
  have fp6 : floatingState s6 = floatingState e.state := by rw [eq5];exact fp5
  have fm6 : FrameMemory e m s6.mem := by
    rw [eq5];exact (fm5.push v (k:=40) (by decide) (addr a.out))
  have mem6 : s6.mem = (s5.mem.write64 (cell e a 40) (addr a.out)) := by rw [eq5] <;> rfl
  have reg6 (g : BitVec 5) : s6.readReg64 (.gpr g) = s5.readReg64 (.gpr g) := by rw [eq5] <;> rfl

  obtain ⟨s7,eq6⟩ : ∃ y, y = (s6.writeReg64 (.gpr 2#5) (addr (a.block+72))).advancePC := ⟨_,rfl⟩
  have step6 : e.prog.evalInst i6 s6 = s7 := by
    have hv := evalAdd e.prog s6 (.gpr 2#5) (.gpr 2#5) 72
    erw [reg6,reg5,reg4,reg3,arg2] at hv
    change _ = (s6.writeReg64 (.gpr 2#5) (addr a.block + addr 72)).advancePC at hv
    rw [← BitVec.ofNat_add] at hv
    rw [eq6];exact hv
  have p6 := flatOne (s:=s6) v.matching fm6.loaded live6 pc6 (by decide) (by decide) dec6 rfl rfl step6
  have evt6 : e.mkEvent i6 s6 = row e a 24 [] := by
    rw [v.matching.mkEvent]
    change Event.mk s6.pc s6.sp [] none = _
    rw [pc6,sp6] <;> rfl
  rw [evt6] at p6
  have pc7 : s7.pc = wrapperPC e 28 := by rw [eq6];change s6.pc + 4#64 = _;rw [pc6,advancePc]
  have sp7 : s7.sp = addr (frameBase e a) := by rw [eq6];exact sp6
  have live7 : s7.status = .Running := by rw [eq6];exact live6
  have fp7 : floatingState s7 = floatingState e.state := by rw [eq6];exact fp6
  have fm7 : FrameMemory e m s7.mem := by
    rw [eq6];exact fm6
  have mem7 : s7.mem = s6.mem := by rw [eq6] <;> rfl
  have reg7 (g : BitVec 5) (ne2 : g ≠ 2#5) : s7.readReg64 (.gpr g) = s6.readReg64 (.gpr g) := by
    rw [eq6,BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ ne2]
  have set7_2 : s7.readReg64 (.gpr 2#5) = addr (a.block+72) := by
    rw [eq6,BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]


  let inst := Instr.bl ((callImm (e.base+28#64) l.target).signExtend 64 <<< 2)
  let w := (s7.writeReg64 (.gpr 30#5) (e.base+32#64)).setPC l.target
  have ew : e.prog.evalInst inst s7 = w := by
    dsimp only [inst,Arm64.Program.evalInst,execInstWithSvc]
    change s7.pc = e.base + 28#64 at pc7
    rw [pc7,reachTarget h,BaseReward.bv64_add_add _ 28#64 4#64 32#64 rfl]
  have fetchCall : e.prog.fetchMem s7.mem s7.pc = some inst := by
    rw [pc7]
    exact caller_fetchAt h.code ⟨7,by decide⟩ s7.mem
      (h.code ▸ fm7.loaded) inst (dec7 _ _)
  refine ⟨w,⟨live7,rfl,sp7,?_,?_,?_,?_,?_,fun p ns _ => fm7.preserved p ns⟩,rfl,?_,?_,fp7,⟨?_,?_,?_,?_⟩,?_⟩
  · change s7.readReg64 (.gpr 0#5) = _
    rw [reg7 _ (by decide),reg6,reg5,reg4,reg3,arg0]
  · change s7.readReg64 (.gpr 1#5) = _
    rw [reg7 _ (by decide),reg6,reg5,reg4,reg3,arg1]
  · change s7.readReg64 (.gpr 2#5) = _
    rw [set7_2]
  · change s7.readReg64 (.gpr 3#5) = _
    rw [reg7 _ (by decide),reg6,reg5,reg4,reg3,arg3]

  · exact ⟨fun _ _ => rfl,fm7.readPerm,fm7.writePerm,fm7.loaded,fm7.perm,fm7.lazy⟩
  · intro i lo hi
    have ne (k : Nat) (hk : k < 18 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide)),
      reg7 _ (ne 2 (by decide) (by decide)),
      reg6,
      reg5,
      reg4,
      reg3,

      regs _ (ne 29 (by decide) (by decide))]
  · intro k hk
    change s7.mem.read64 _ = _
    refine Eq.trans ?_ (sv k hk)
    match k with
    | 0 =>
      change s7.mem.read64 (cell e a 0) = _
      rw [mem7,
        mem6,
        savedOther v _ 40 0 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 32 0 (by decide) (by decide) (by decide),
        mem4,
        savedOther v _ 24 0 (by decide) (by decide) (by decide),
        mem3,
        savedOther v _ 16 0 (by decide) (by decide) (by decide)]
    | 1 =>
      change s7.mem.read64 (cell e a 8) = _
      rw [mem7,
        mem6,
        savedOther v _ 40 8 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 32 8 (by decide) (by decide) (by decide),
        mem4,
        savedOther v _ 24 8 (by decide) (by decide) (by decide),
        mem3,
        savedOther v _ 16 8 (by decide) (by decide) (by decide)]

  · change s7.mem.read64 (cell e a 16) = _
    rw [mem7,
        mem6,
        savedOther v _ 40 16 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 32 16 (by decide) (by decide) (by decide),
        mem4,
        savedOther v _ 24 16 (by decide) (by decide) (by decide),
        mem3,
        savedSelf v _ 16 (by decide)]
  · change s7.mem.read64 (cell e a 24) = _
    rw [mem7,
        mem6,
        savedOther v _ 40 24 (by decide) (by decide) (by decide),
        mem5,
        savedOther v _ 32 24 (by decide) (by decide) (by decide),
        mem4,
        savedSelf v _ 24 (by decide)]
  · change s7.mem.read64 (cell e a 32) = _
    rw [mem7,
        mem6,
        savedOther v _ 40 32 (by decide) (by decide) (by decide),
        mem5,
        savedSelf v _ 32 (by decide)]
  · change s7.mem.read64 (cell e a 40) = _
    rw [mem7,
        mem6,
        savedSelf v _ 40 (by decide)]

  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 s7 f (e.mkEvent inst s7 :: ev) :=
      .step live7 fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have event : e.mkEvent inst s7 = row e a 28 [] (some l.target) := by
      rw [v.matching.mkEvent]
      change s7.pc = e.base + 28#64 at pc7
      change Event.mk s7.pc s7.sp [] (some (s7.pc+((callImm (e.base+28#64) l.target).signExtend 64 <<< 2))) = _
      rw [pc7,sp7,reachTarget h] <;> rfl
    rw [event] at last
    exact (run _ _ (p2 _ _ (p3 _ _ (p4 _ _ (p5 _ _ (p6 _ _ last))))))

end Lantern.Proofs.ARM64.NodeEntryServing
