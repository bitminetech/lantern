import LanternProofs.ARM64.StateCacheInit.Ops
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}

abbrev reload : Instr := .ldp .W64 false (r 0) (r 1) (.Offset .sp (addr 16))
abbrev readSize : Instr := .ldr .W64 .X64 false (r 9) (.Offset .sp 32)

theorem recover (ha : admitted e m a) (h : At e a s 8) :
    ∃ t, At e a t 9 ∧ Prefix e s t [frameEvent e 8 (pairAccess e false 16)] ∧
      t.mem = s.mem ∧ value t 0 = addr a.validators ∧ value t 1 = addr a.cache := by
  let mid := s.writeReg64 (r 0) (value e.state 0)
  let t := (mid.writeReg64 (r 1) (value e.state 1)).advancePC
  have keep (j : Nat) (lo : 18 ≤ j) (up : j < 29) : value t j = value e.state j :=
    (writeRegOther mid 1 j _ (by decide) (by omega) (by omega)).trans
      ((writeRegOther s 0 j _ (by decide) (by omega) (by omega)).trans (h.regs j lo up))
  have loc : s.sp + addr 16 = slot e 16 := by rw [h.sp,slotLow]
  have loc' : s.sp + addr 16 + addr 8 = slot e 24 := by rw [loc,slotAdd]
  have read₀ : s.mem.canRead (s.sp+addr 16) 8 = true := by
    rw [loc];exact h.memory.permissions.stackCanRead ha 16 (by decide)
  have read₁ : s.mem.canRead (s.sp+addr 16+8) 8 = true := by
    rw [← show addr 8 = (8 : BitVec 64) from rfl, loc']
    exact h.memory.permissions.stackCanRead ha 24 (by decide)
  have aligned := armSpAligned _ (h.sp ▸ lowAligned ha)
  have step : e.prog.evalInst reload s = t := by
    change execInstWithSvc (evalSvc e.prog.svc) (.ldp .W64 false (.gpr 0#5) (.gpr 1#5)
      (.Offset .sp (addr 16))) s = _
    rw [step_ldp_sp_off _ _ _ _ aligned read₀ read₁,loc,← show addr 8 = 8#64 from rfl,
      slotAdd,h.memory.saved 16 0 .count,h.memory.saved 24 1 .cache]
    rfl
  refine ⟨t,⟨pcNext h.pc,h.live,h.sp,h.fp,keep,h.memory⟩,
    stepAt ha.1 h.live h.memory.permissions.loaded h.pc (by decide) rfl rfl rfl ?_ step,rfl,
    (writeRegOther mid 1 0 _ (by decide) (by decide) (by decide)).trans
      ((writeRegSame s 0 (by decide) _).trans (ha.2.argRegs 0 (by simp [argsList]))),
    (writeRegSame mid 1 (by decide) _).trans (ha.2.argRegs 1 (by simp [argsList]))⟩
  change Event.mk s.pc s.sp [⟨false,s.sp+addr 16,8⟩,⟨false,s.sp+addr 16+addr 8,8⟩] none = _
  rw [loc',loc,h.sp,h.pc];rfl

theorem readTemp (ha : admitted e m a) (h : At e a s 9)
    (size : HoldsU64 s.mem.read8 (stackBase e + 32) a.need) :
    ∃ t, At e a t 10 ∧ Prefix e s t [frameEvent e 9 [⟨false,slot e 32,8⟩]] ∧
      t.mem = s.mem ∧ value t 9 = addr a.need ∧ ∀ k, k < 32 → k ≠ 9 → value t k = value s k := by
  have loc : s.sp + 32#64 = slot e 32 := by rw [h.sp];exact slotLow e 32
  have al := armSpAligned s (h.sp.symm ▸ lowAligned ha)
  have perm : s.mem.canRead (s.sp + 32#64) 8 = true := by
    rw [loc];exact h.memory.permissions.stackCanRead ha 32 (by decide)
  refine readReg ha h (by decide) readSize rfl rfl rfl _ ?_ 9 (by decide) _ ?_
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · have step : e.prog.evalInst readSize s = put s 9 (s.mem.read64 (s.sp + 32#64)) := by
      simp [Program.evalInst, execInstWithSvc, readSize, execLdr, checkAddrSPAligned,
        checkRegSPAligned,evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Arm64.Memory.readSized,
        State.readReg64,al,perm]
      <;> rfl
    rw [step,loc,slot,wordValue size.2]

def checkLog (e : Env) (a : Args) := [frameEvent e 8 (pairAccess e false 16),
  frameEvent e 9 [⟨false,slot e 32,8⟩],frameEvent e 10 [⟨false,addr a.cache,8⟩],
  frameEvent e 11 [],frameEvent e 12 []]

theorem check (ha : admitted e m a) (he : Entry m a) (h : At e a s 8)
    (size : HoldsU64 s.mem.read8 (stackBase e + 32) a.need)
    (cache : ∀ q, Writable a q → s.mem.read8 q = m q) :
    ∃ t, At e a t (if a.room < a.need then 23 else 13) ∧ Prefix e s t (checkLog e a) ∧
      value t 0 = addr a.validators ∧ value t 1 = addr a.cache ∧ t.mem = s.mem := by
  obtain ⟨b,hb,w8,mb,idx,ptr⟩ := recover ha h
  obtain ⟨c,hc,w9,mc,sz,k9⟩ := readTemp ha hb (mb.symm ▸ size)
  have fit : Fits a.cache 8 := he.input.sizeFit
  have copy : Lantern.Reference.SrLayout.Preserves m c.mem.read8 a.cache a.room := by
    rw [mc,mb];exact cache
  have := he.extent
  have eq := ((copy.sub (i:=a.cache) (j:=8) (by omega) (by omega)).word fit).trans he.roomEq.2
  obtain ⟨d,hd,w10,md,cap,k10⟩ := readAt ha hc (by decide) 10 1 (by decide) rfl fit
    ((k9 1 (by decide) (by decide)).trans ptr) (fun _ => Or.inr) eq
  let f := SrLayout.flags d (addr a.room) (addr a.need)
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 9)) d = f := by
    rw [Lantern.Proofs.ARM64.lantern_app_store_slot.cmpStep]
    change SrLayout.flags d (value d 10) (value d 9) = _
    rw [cap,k10 _ (by decide) (by decide),sz]
  have w11 : Prefix e d f [frameEvent e 11 []] := stepAt ha.1 hd.live hd.memory.permissions.loaded
    hd.pc (by decide) rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩) cmp
  have pc : f.pc = e.base + addr (4*12) := pcNext hd.pc
  let dest := if a.room < a.need then 23 else 13
  let t := f.setPC (e.base + addr (4*dest))
  have branch : e.prog.evalInst (.bCond .CC 44) f = t := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr a.room) (~~~addr a.need) true).2
      then f.setPC (f.pc+44) else f.advancePC) = _
    have := needBounds a
    simp only [SrLayout.condCC,decide_eq_true_eq,BitVec.lt_def,Lantern.Reference.SrLayout.addrNat he.roomEq.1,
      Lantern.Reference.SrLayout.addrNat (n:=a.need) (by omega)]
    unfold t dest State.advancePC
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    split <;> rfl
  have w12 : Prefix e f t [frameEvent e 12 []] := stepAt ha.1 (s:=f) hd.live hd.memory.permissions.loaded
    pc (by decide) rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨pc,hd.sp,rfl,rfl⟩) branch
  exact ⟨t,⟨rfl,hd.live,hd.sp,hd.fp,hd.regs,hd.memory⟩,
    (((w8.append w9).append w10).append w11).append w12,
    (k10 _ (by decide) (by decide)).trans ((k9 _ (by decide) (by decide)).trans idx),
    (k10 _ (by decide) (by decide)).trans ((k9 _ (by decide) (by decide)).trans ptr),
    md.trans (mc.trans mb)⟩

end Lantern.ARM64.StateCacheInit
