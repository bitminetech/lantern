import LanternProofs.ARM64.SidecarFulu.Invoke

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


abbrev copyReg (d i : Nat) := Instr.logicalShift .W64 .ORR (r d) .xzr (r i) .LSL 0

theorem copyStep (p : Program) (s : State) (d i : Nat) :
    p.evalInst (copyReg d i) s = (put s d (get s i)).advancePC := by
  simp [Program.evalInst,copyReg,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,lantern_app_store_slot.put,lantern_app_store_slot.get,r,argReg] <;> rfl

theorem writeStep (p : Program) (s : State) (reg : Reg) (h : s.mem.canWrite (get s 21) 8 = true) :
    p.evalInst (.str .X64 reg (.Offset (r 21) 0)) s =
      (s.setMem (s.mem.write64 (get s 21) (s.readReg64 reg))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 21#5)) 8 = true at h
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,h]
  rfl

theorem canWrite {n : Lantern.Reference.Memory} {mem : Arm64.Memory} (h : FrameMemory e n mem)
    (ha : Admit e m a) (he : Entry m a) : mem.canWrite (addr a.out) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact h.writePerm _ (ha.entry.writePerm _ (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) hj)).2

theorem getM (s : State) (m : Arm64.Memory) (i : Nat) : get (s.setMem m) i = get s i := rfl

def startTrace (e : Env) (a : Args) := saveTrace e 5 ++ [row e 28,
    row e 32,
    row e 36,
    row e 40 [⟨true,addr a.out,8⟩]]

theorem start (ha : Admit e m a) (he : Entry m a) :
    ∃ s, Prefix e e.state s (startTrace e a) ∧ Ready e m a s ∧
      s.pc = wrapperPC e 44 ∧ get s 20 = addr a.source := by
  obtain ⟨s7,_,pre,_,pc7,sp,run,hm,hs,hg,fp,rfl⟩ := saveRegisters ha 5 (by decide)
  have loaded := hm.loaded
  let s8 := (put s7 19 (get s7 0)).advancePC
  have pc8 : s8.pc = wrapperPC e 32 := by
    change s7.pc + 4#64 = _
    rw [pc7,advancePc]
  have got7 : e.prog.evalInst (copyReg 19 0) s7 = s8 := copyStep _ _ _ _
  have f7 : Prefix e s7 s8 [row e 28] := by
    have frag := flatOne (s := s7) (i := (copyReg 19 0)) (off := 28) ha.matching loaded run pc7 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got7
    have ev : e.mkEvent (copyReg 19 0) s7 = row e 28 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc7,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s9 := (put s8 20 (get s8 1)).advancePC
  have pc9 : s9.pc = wrapperPC e 36 := by
    change s8.pc + 4#64 = _
    rw [pc8,advancePc]
  have got8 : e.prog.evalInst (copyReg 20 1) s8 = s9 := copyStep _ _ _ _
  have f8 : Prefix e s8 s9 [row e 32] := by
    have frag := flatOne (s := s8) (i := (copyReg 20 1)) (off := 32) ha.matching loaded run pc8 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got8
    have ev : e.mkEvent (copyReg 20 1) s8 = row e 32 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc8,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s10 := (put s9 21 (get s9 2)).advancePC
  have pc10 : s10.pc = wrapperPC e 40 := by
    change s9.pc + 4#64 = _
    rw [pc9,advancePc]
  have got9 : e.prog.evalInst (copyReg 21 2) s9 = s10 := copyStep _ _ _ _
  have f9 : Prefix e s9 s10 [row e 36] := by
    have frag := flatOne (s := s9) (i := (copyReg 21 2)) (off := 36) ha.matching loaded run pc9 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got9
    have ev : e.mkEvent (copyReg 21 2) s9 = row e 36 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc9,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag

  have arg (i : Nat) (lt : i < 3) : get s7 i = addr ((argsList a)[i]'lt) := by
    exact (hg (BitVec.ofNat 5 i) (by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl <;> decide)).trans (ha.entry.argRegs i lt)
  have out : get s10 21 = addr a.out := by
    simp (config := {decide := true}) only [s10,s9,s8,getNext,getPutSame,getPutOther]
    exact arg 2 (by decide)
  let s11 := (s10.setMem (s10.mem.write64 (addr a.out) 0)).advancePC
  have got10 : e.prog.evalInst (.str .X64 .xzr (.Offset (r 21) 0)) s10 = s11 := by
    rw [writeStep _ _ _ (out.symm ▸ canWrite hm ha he),out];rfl
  have f10 : Prefix e s10 s11 [row e 40 [⟨true,addr a.out,8⟩]] := by
    have frag := flatOne (s := s10) (i := (.str .X64 .xzr (.Offset (r 21) 0))) (off := 40) ha.matching loaded run pc10 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got10
    have ev : e.mkEvent (.str .X64 .xzr (.Offset (r 21) 0)) s10 = row e 40 [⟨true,addr a.out,8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc10,sp,congrArg (fun p => [DataAccess.mk true p 8]) ((BitVec.add_zero (get s10 21)).trans out),rfl⟩
    rw [ev] at frag
    exact frag

  have mem := publish (s := s7) ha he hm hs (fun q h _ => hm.preserved q h) 0 (by decide)
  refine ⟨s11,pre.append ((((f7.append f8).append f9).append f10)),⟨sp,run,mem,fp,?_,?_,out⟩,?_,?_⟩
  · simp (config := {decide := true}) only [s11,s10,s9,s8,getNext,getM,getPutSame,getPutOther]
    exact hg 18 (by decide)
  · simp (config := {decide := true}) only [s11,s10,s9,s8,getNext,getM,getPutSame,getPutOther]
    exact arg 0 (by decide)
  · change s10.pc + 4#64 = _
    rw [pc10,advancePc]
  · simp (config := {decide := true}) only [s11,s10,s9,s8,getNext,getM,getPutSame,getPutOther]
    exact arg 1 (by decide)

end Lantern.Proofs.ARM64.SidecarFulu
