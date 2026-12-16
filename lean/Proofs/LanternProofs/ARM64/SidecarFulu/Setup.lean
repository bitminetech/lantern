import LanternProofs.ARM64.SidecarFulu.Resume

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

theorem evalStoreSp (prog : Program) (s : State) (rt : Reg) (off : Lantern.Reference.Address)
    (hal : s.spAligned = true) (hp : s.mem.canWrite (s.sp + off) 8 = true) :
    prog.evalInst (.str .X64 rt (.Offset .sp off)) s =
      ({ s with mem := s.mem.write64 (s.sp + off) (s.readReg64 rt) }).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  rw [show checkAddrSPAligned s (.Offset .sp off) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl


def shift (p : Preset) : Instr :=
  .bitfield .W64 .UBFM (r 10) (r 10) (ComputeEpochAtSlot.log2SlotsPerEpoch p) 63

theorem shiftStep (p : Preset) (prog : Program) (s : State) :
    prog.evalInst (shift p) s =
    (put s 10 (get s 10 >>> ComputeEpochAtSlot.log2SlotsPerEpoch p)).advancePC := by
  have hn : ComputeEpochAtSlot.log2SlotsPerEpoch p < 64 := by cases p <;> decide
  simp [Program.evalInst,shift,execInstWithSvc,State.readReg,State.writeReg,evalBitfield,
    Nat.mod_eq_of_lt hn,show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl] <;> rfl

def setupTrace (e : Env) (a : Args) := [row e 64 [⟨false,addr (a.sidecar+64),8⟩],
    row e 68,
    row e 72 [⟨true,addr (tmp e),8⟩],
    row e 76,
    row e 80,
    row e 84]

theorem setup (ha : Admit e m a) (hf : a.era = .fulu) (he : Entry m a)
    {s16 : State} (h : Ready e m a s16) (pc16 : s16.pc = wrapperPC e 64)
    (source : get s16 20 = addr a.source) :
    ∃ s, Prefix e s16 s (setupTrace e a) ∧ Ready e m a s ∧ s.pc = wrapperPC e 88 ∧
      get s 0 = addr (tmp e) ∧ get s 1 = addr a.source ∧ get s 2 = addr (tmp e+8) ∧
      u64At s.mem.read8 (tmp e) = epoch m a := by
  have sp := h.sp
  have run := h.running
  have loaded := h.mem.frame.loaded
  let s17 := (put s16 10 (addr (slot m a))).advancePC
  have arg16 : get s16 19 = addr a.sidecar := by
    simp (config := {decide := true}) only [getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  have got16 : e.prog.evalInst (field 10 19 (addr 64)) s16 = s17 := by
    obtain ⟨permit,read⟩ := h.mem.read ha he.sideFit he.sideApart (fun _ h => Or.inl h)
      64 (by rw [sideSize hf];decide)
    change s16.mem.canRead _ _ = true at permit
    change s16.mem.read64 _ = _ at read
    rw [← arg16] at permit read
    rw [loadField _ s16 _ _ _ permit,read]
    simp only [s17,slot,hf,ite_true] <;> rfl
  have in16 : get s16 19 + addr 64 = addr (a.sidecar+64) := by
    rw [arg16];exact (BitVec.ofNat_add ..).symm
  have pc17 : s17.pc = wrapperPC e 68 := by
    change s16.pc + 4#64 = _
    rw [pc16,advancePc]
  have f16 : Prefix e s16 s17 [row e 64 [⟨false,addr (a.sidecar+64),8⟩]] := by
    have frag := flatOne (s := s16) (i := (field 10 19 (addr 64))) (off := 64) ha.matching loaded run pc16 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got16
    have ev : e.mkEvent (field 10 19 (addr 64)) s16 = row e 64 [⟨false,addr (a.sidecar+64),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc16,sp,congrArg (fun p => [DataAccess.mk false p 8]) in16,rfl⟩
    rw [ev] at frag
    exact frag

  let s18 := (put s17 10 (addr (epoch m a))).advancePC
  have got17 : e.prog.evalInst (shift a.preset) s17 = s18 := by
    rw [shiftStep]
    simp (config := {decide := true}) only [s18,s17,getNext,getPutSame,epochShift]
  have pc18 : s18.pc = wrapperPC e 72 := by
    change s17.pc + 4#64 = _
    rw [pc17,advancePc]
  have f17 : Prefix e s17 s18 [row e 68] := by
    have frag := flatOne (s := s17) (i := (shift a.preset)) (off := 68) ha.matching loaded run pc17 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got17
    have ev : e.mkEvent (shift a.preset) s17 = row e 68 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc17,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag

  let s19 := (s18.setMem (s18.mem.write64 (addr (tmp e)) (addr (epoch m a)))).advancePC
  have arg18 : s18.sp + (96 : BitVec 64) = addr (tmp e) := by
    change s16.sp + addr 96 = _
    rw [sp,frameAddress]
  have got18 : e.prog.evalInst (.str .X64 (r 10) (.Offset .sp 96)) s18 = s19 := by
    have aligned := frameSpAligned (s := s18) ha sp
    have perm : s18.mem.canWrite (s18.sp+(96 : BitVec 64)) 8 = true := by
      rw [arg18];exact slotCanWrite ha h.mem.frame (k:=96) (by decide)
    rw [evalStoreSp _ _ _ _ aligned perm,arg18]
    change (s18.setMem (s18.mem.write64 _ (get s18 10))).advancePC = _
    simp (config := {decide := true}) only [s19,s18,getNext,getPutSame]
  have pc19 : s19.pc = wrapperPC e 76 := by
    change s18.pc + 4#64 = _
    rw [pc18,advancePc]
  have f18 : Prefix e s18 s19 [row e 72 [⟨true,addr (tmp e),8⟩]] := by
    have frag := flatOne (s := s18) (i := (.str .X64 (r 10) (.Offset .sp 96))) (off := 72) ha.matching loaded run pc18 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got18
    have ev : e.mkEvent (.str .X64 (r 10) (.Offset .sp 96)) s18 = row e 72 [⟨true,addr (tmp e),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc18,sp,congrArg (fun p => [DataAccess.mk true p 8]) arg18,rfl⟩
    rw [ev] at frag
    exact frag

  have updated : Buffer e m a 0 s19.mem :=
    h.mem.store ha he (i:=96) (by decide) (by decide) (addr (epoch m a))
  let s20 := (put s19 0 (addr (frameBase e+96))).advancePC
  have got19 : e.prog.evalInst (.addSubImm .W64 .ADD (r 0) .sp 96 false) s19 = s20 := by
    rw [evalAdd]
    change (put s19 0 (s16.sp + addr 96)).advancePC = _
    rw [sp,frameAddress]
  have pc20 : s20.pc = wrapperPC e 80 := by
    change s19.pc + 4#64 = _
    rw [pc19,advancePc]
  have f19 : Prefix e s19 s20 [row e 76] := by
    have frag := flatOne (s := s19) (i := (.addSubImm .W64 .ADD (r 0) .sp 96 false)) (off := 76) ha.matching updated.frame.loaded run pc19 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got19
    have ev : e.mkEvent (.addSubImm .W64 .ADD (r 0) .sp 96 false) s19 = row e 76 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc19,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s21 := (put s20 1 (addr a.source)).advancePC
  have got20 : e.prog.evalInst (copyReg 1 20) s20 = s21 := by
    rw [copyStep]
    simp (config := {decide := true}) only [s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther,s21,source]
  have pc21 : s21.pc = wrapperPC e 84 := by
    change s20.pc + 4#64 = _
    rw [pc20,advancePc]
  have f20 : Prefix e s20 s21 [row e 80] := by
    have frag := flatOne (s := s20) (i := (copyReg 1 20)) (off := 80) ha.matching updated.frame.loaded run pc20 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got20
    have ev : e.mkEvent (copyReg 1 20) s20 = row e 80 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc20,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s22 := (put s21 2 (addr (frameBase e+104))).advancePC
  have got21 : e.prog.evalInst (.addSubImm .W64 .ADD (r 2) .sp 104 false) s21 = s22 := by
    rw [evalAdd]
    change (put s21 2 (s16.sp + addr 104)).advancePC = _
    rw [sp,frameAddress]
  have pc22 : s22.pc = wrapperPC e 88 := by
    change s21.pc + 4#64 = _
    rw [pc21,advancePc]
  have f21 : Prefix e s21 s22 [row e 84] := by
    have frag := flatOne (s := s21) (i := (.addSubImm .W64 .ADD (r 2) .sp 104 false)) (off := 84) ha.matching updated.frame.loaded run pc21 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got21
    have ev : e.mkEvent (.addSubImm .W64 .ADD (r 2) .sp 104 false) s21 = row e 84 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc21,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  refine ⟨s22,(((((f16.append f17).append f18).append f19).append f20).append f21),⟨sp,run,updated,h.fp,?_,?_,?_⟩,pc22,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.output]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther,tmp]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getM,getPS,getPc,getPutSame,getPutOther,tmp,Nat.add_assoc]

  · have bound : epoch m a < 2^64 := ComputeEpochAtSlot.ref_lt _ _ (GetBlobParameters.u64At_lt _ _)
    exact (readLE_write64 s18.mem (tmp e) (addr (epoch m a)) (slotFits ha (k:=96) (by decide))).trans
      (Nat.mod_eq_of_lt bound)

end Lantern.Proofs.ARM64.SidecarFulu
