import LanternReference.Zero
import LanternModels.ARM64.lantern_zeroImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence, public-trace non-interference,
and non-vacuity proofs for `lantern_zero` (`common` object, 11 words / 44 bytes).
-/
namespace Lantern.ARM64.lantern_zero

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_zero
open Lantern.Reference
open Lantern.Reference.Zero
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.Zero.spec
abbrev argsList := Lantern.Reference.Zero.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  4 * a.n + 4

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

-- 0x00: 0xf100403f#32  cmp x1, #16
private abbrev i0  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 1#5) 16#12 false
-- 0x04: 0x540000a3#32  b.lo +20 (0x18)
private abbrev i1  : Arm64.Instr := .bCond .CC 20#64
-- 0x08: 0xa8817c1f#32  stp xzr, xzr, [x0], #16
private abbrev i2  : Arm64.Instr := .stp .W64 .xzr .xzr (.PostIndex (.gpr 0#5) 16#64)
-- 0x0c: 0xd1004021#32  sub x1, x1, #16
private abbrev i3  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 16#12 false
-- 0x10: 0xf100403f#32  cmp x1, #16
private abbrev i4  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 1#5) 16#12 false
-- 0x14: 0x54ffffa2#32  b.hs -12 (0x08)
private abbrev i5  : Arm64.Instr := .bCond .CS 0xfffffffffffffff4#64
-- 0x18: 0xb4000081#32  cbz x1, +16 (0x28)
private abbrev i6  : Arm64.Instr := .cbz .W64 false (.gpr 1#5) 16#64
-- 0x1c: 0x3800141f#32  strb wzr, [x0], #1
private abbrev i7  : Arm64.Instr := .str .B8 .xzr (.PostIndex (.gpr 0#5) 1#64)
-- 0x20: 0xf1000421#32  subs x1, x1, #1
private abbrev i8  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false
-- 0x24: 0x54ffffc1#32  b.ne -8 (0x1c)
private abbrev i9  : Arm64.Instr := .bCond .NE 0xfffffffffffffff8#64
-- 0x28: 0xd65f03c0#32  ret
private abbrev i10 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private theorem words0_size : words0.size = 11 := by decide

/-! ## State Projection & Instruction Execution Lemmas -/

private theorem advancePC_sp (s : Arm64.State) : s.advancePC.sp = s.sp := rfl
private theorem advancePC_mem (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem advancePC_status (s : Arm64.State) : s.advancePC.status = s.status := rfl
private theorem advancePC_readReg64 (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
private theorem setPState_sp (s : Arm64.State) (ps : PState) : (s.setPState ps).sp = s.sp := rfl
private theorem setPState_mem (s : Arm64.State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem setPState_status (s : Arm64.State) (ps : PState) : (s.setPState ps).status = s.status := rfl
private theorem setPState_readReg64 (s : Arm64.State) (ps : PState) (r : Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl
private theorem setPC_sp (s : Arm64.State) (v : BitVec 64) : (s.setPC v).sp = s.sp := rfl
private theorem setPC_mem (s : Arm64.State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl
private theorem setPC_status (s : Arm64.State) (v : BitVec 64) : (s.setPC v).status = s.status := rfl
private theorem setPC_readReg64 (s : Arm64.State) (v : BitVec 64) (r : Reg) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl
private theorem writeReg64_sp (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).sp = s.sp := rfl
private theorem writeReg64_mem (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl
private theorem writeReg64_status (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).status = s.status := rfl
private theorem setMem_sp (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).sp = s.sp := rfl
private theorem setMem_status (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).status = s.status := rfl
private theorem setMem_readReg64 (s : Arm64.State) (m : Arm64.Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl
private theorem bCond_status (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    (prog.evalInst (.bCond c off) s).status = s.status := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl
private theorem bCond_mem (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    (prog.evalInst (.bCond c off) s).mem = s.mem := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl
private theorem bCond_sp (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    (prog.evalInst (.bCond c off) s).sp = s.sp := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl
private theorem bCond_readReg64 (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) (r : Reg) :
    (prog.evalInst (.bCond c off) s).readReg64 r = s.readReg64 r := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl

private theorem adc_sub_carry (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  simp only [↓reduceIte, BitVec.msb_eq_decide, BitVec.zeroExtend, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_not, show (1#65).toNat = 1 from rfl]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65)]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem adc_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_sub, show (1#65).toNat = 1 from rfl]
  omega

private theorem adc_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x - y == 0#64) := by
  unfold AddWithCarry64
  simp only [↓reduceIte]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_sub, show (1#65).toNat = 1 from rfl]
  omega

private theorem evalInst_cmp16 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst i0 s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~16#64) true).2).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64,
    show (16#12 : BitVec 12).zeroExtend 64 = 16#64 from rfl]
  rfl

private theorem evalInst_sub16 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst i3 s =
      (s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 1#5) - 16#64)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, ite_true,
    show (16#12 : BitVec 12).zeroExtend 64 = 16#64 from rfl,
    adc_sub_res, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_subs1 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst i8 s =
      ((s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 1#5) - 1#64)).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~1#64) true).2).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, ite_true,
    show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl,
    adc_sub_res, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_bCond_cc (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .CC off) s =
      if !s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_bCond_cs (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .CS off) s =
      if s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_bCond_ne (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .NE off) s =
      if !s.pstate.z then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_cbz64 (prog : Arm64.Program) (rt : Reg) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.cbz .W64 false rt off) s =
      if s.readReg64 rt == 0#64 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Arm64.Program.evalInst, execInstWithSvc, Arm64.State.readReg]

private theorem evalInst_ret (prog : Arm64.Program) (rn : Reg) (s : Arm64.State) :
    prog.evalInst (.ret rn) s = s.setPC (s.readReg64 rn) := rfl

private theorem evalInst_stp_post16 (prog : Arm64.Program) (s : Arm64.State)
    (hW1 : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true)
    (hW2 : s.mem.canWrite (s.readReg64 (.gpr 0#5) + 8#64) 8 = true) :
    prog.evalInst i2 s =
      ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr 0#5)) 0#64).write64
          (s.readReg64 (.gpr 0#5) + 8#64) 0#64)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 16#64)).advancePC := by
  have hsp : checkAddrSPAligned s (.PostIndex (.gpr 0#5) 16#64) = true := rfl
  have hzr : s.readReg64 .xzr = 0#64 := rfl
  simp [Arm64.Program.evalInst, execInstWithSvc, execStp, hsp, evalAddrMode,
    hW1, hW2, hzr, Arm64.Memory.writeSized]

private theorem evalInst_strb_post1 (prog : Arm64.Program) (s : Arm64.State)
    (hW : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 1 = true) :
    prog.evalInst i7 s =
      ((s.setMem (s.mem.write8 (s.readReg64 (.gpr 0#5)) 0#8)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 1#64)).advancePC := by
  have hsp : checkAddrSPAligned s (.PostIndex (.gpr 0#5) 1#64) = true := rfl
  have hzr : s.readReg64 .xzr = 0#64 := rfl
  simp [Arm64.Program.evalInst, execInstWithSvc, execStr, hsp, evalAddrMode,
    hW, hzr, Arm64.Memory.writeSized]

private theorem dataAccesses_i2 (s : Arm64.State) :
    dataAccesses i2 s = [⟨true, s.readReg64 (.gpr 0#5), 8⟩, ⟨true, s.readReg64 (.gpr 0#5) + 8#64, 8⟩] := by
  simp [dataAccesses, evalAddrMode]

private theorem dataAccesses_i7 (s : Arm64.State) :
    dataAccesses i7 s = [⟨true, s.readReg64 (.gpr 0#5), 1⟩] := by
  simp [dataAccesses, evalAddrMode]

private theorem addr_add_succ (a k : Nat) (_hk : a + k + 1 ≤ 2 ^ 64) :
    addr (a + k) + 1#64 = addr (a + (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_add_8 (a k : Nat) (_hk : a + k + 8 ≤ 2 ^ 64) :
    addr (a + k) + 8#64 = addr (a + (k + 8)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_add_16 (a k : Nat) (_hk : a + k + 16 ≤ 2 ^ 64) :
    addr (a + k) + 16#64 = addr (a + (k + 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## Memory & CodeLoaded Preservation -/

private theorem codeLoaded_write64 (e : Env) (m : Arm64.Memory) (a : Args)
    (hText : e.textBytes = 4 * words0.size)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p)
    (off : Nat) (hoff : off + 8 ≤ a.n) (hFit : Fits a.dst a.n)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    (Arm64.Program.ofWords e.base words0.toList).CodeLoaded (m.write64 (addr (a.dst + off)) 0#64) := by
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  have hFitOff : Fits (a.dst + off) 8 := by unfold Fits at hFit ⊢; omega
  have hNotW : ¬Within (a.dst + off) 8 (e.base + BitVec.ofNat 64 i) := by
    intro hw
    have hwin : Within a.dst a.n (e.base + BitVec.ofNat 64 i) := by
      unfold Within at hw ⊢; omega
    apply hApart (e.base + BitVec.ofNat 64 i) hwin
    change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
    have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 44 := by
      rw [ofWords_code_length, Array.length_toList, words0_size]
    have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hcl] at hi
    have hfitb : e.base.toNat + 44 ≤ 2 ^ 64 := by simpa [hcl, hb] using hLoad.2.1
    simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
    omega
  have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
  rw [hb0] at hc ⊢
  exact ⟨by rw [read8_write64_outside _ _ hFitOff _ _ hNotW]; exact hc.1,
    by rw [perm_write64]; exact hc.2.1,
    isLazyFree_write64_false _ _ _ _ hc.2.2⟩

private theorem codeLoaded_write8 (e : Env) (m : Arm64.Memory) (a : Args)
    (hText : e.textBytes = 4 * words0.size)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p)
    (off : Nat) (hoff : off < a.n) (hFit : Fits a.dst a.n)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    (Arm64.Program.ofWords e.base words0.toList).CodeLoaded (m.write8 (addr (a.dst + off)) 0#8) := by
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  have hNotW : e.base + BitVec.ofNat 64 i ≠ addr (a.dst + off) := by
    intro heq
    have hwin : Within a.dst a.n (addr (a.dst + off)) := by
      unfold Within
      have hf : a.dst + off < 2 ^ 64 := by unfold Fits at hFit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
      omega
    apply hApart (e.base + BitVec.ofNat 64 i) (heq ▸ hwin)
    change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
    have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 44 := by
      rw [ofWords_code_length, Array.length_toList, words0_size]
    have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hcl] at hi
    have hfitb : e.base.toNat + 44 ≤ 2 ^ 64 := by simpa [hcl, hb] using hLoad.2.1
    simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
    omega
  have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
  rw [hb0] at hc ⊢
  exact ⟨by rw [read8_write8_ne _ _ hNotW]; exact hc.1,
    by rw [perm_write8]; exact hc.2.1,
    isLazyFree_write8_false _ _ _ _ hc.2.2⟩

private theorem canWrite_write64 (m : Arm64.Memory) (a v : BitVec 64) (p : BitVec 64) :
    (m.write64 a v).canWrite p 1 = m.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

private theorem canWrite_write8 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) (p : BitVec 64) :
    (m.write8 a v).canWrite p 1 = m.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write8]

/-! ## Canonical Event Traces (For `PublicTrace` Non-Interference) -/

private def tailEvents (base sp : BitVec 64) (dst : Nat) : Nat → Nat → List Event
  | _, 0 => [⟨base + 0x28#64, sp, [], none⟩]
  | written, rem + 1 =>
    [⟨base + 0x1c#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩,
     ⟨base + 0x20#64, sp, [], none⟩,
     ⟨base + 0x24#64, sp, [], none⟩] ++ tailEvents base sp dst (written + 1) rem

private def cbzEvents (base sp : BitVec 64) (dst written rem : Nat) : List Event :=
  ⟨base + 0x18#64, sp, [], none⟩ ::
    match rem with
    | 0 => [⟨base + 0x28#64, sp, [], none⟩]
    | rem' + 1 =>
      [⟨base + 0x1c#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩,
       ⟨base + 0x20#64, sp, [], none⟩,
       ⟨base + 0x24#64, sp, [], none⟩] ++ tailEvents base sp dst (written + 1) rem'

private def wideEvents (base sp : BitVec 64) (dst : Nat) : Nat → Nat → Nat → List Event
  | written, 0, r => cbzEvents base sp dst written r
  | written, q + 1, r =>
    [⟨base + 0x08#64, sp, [⟨true, addr (dst + written), 8⟩, ⟨true, addr (dst + written) + 8#64, 8⟩], none⟩,
     ⟨base + 0x0c#64, sp, [], none⟩,
     ⟨base + 0x10#64, sp, [], none⟩,
     ⟨base + 0x14#64, sp, [], none⟩] ++ wideEvents base sp dst (written + 16) q r

private def expectedEvents (base sp : BitVec 64) (dst n : Nat) : List Event :=
  [⟨base, sp, [], none⟩, ⟨base + 0x04#64, sp, [], none⟩] ++
    if n < 16 then cbzEvents base sp dst 0 n
    else wideEvents base sp dst 0 (n / 16) (n % 16)

private theorem tailEvents_length (base sp : BitVec 64) (dst : Nat) :
    ∀ rem written, (tailEvents base sp dst written rem).length = 3 * rem + 1
  | 0, _ => rfl
  | rem + 1, written => by
    simp [tailEvents, tailEvents_length base sp dst rem (written + 1)]
    omega

private theorem cbzEvents_length (base sp : BitVec 64) (dst written rem : Nat) :
    (cbzEvents base sp dst written rem).length = 3 * rem + 2 := by
  cases rem with
  | zero => rfl
  | succ rem' =>
    simp [cbzEvents, tailEvents_length]
    omega

private theorem wideEvents_length (base sp : BitVec 64) (dst : Nat) :
    ∀ q written r, (wideEvents base sp dst written q r).length = 4 * q + 3 * r + 2
  | 0, written, r => by simp [wideEvents, cbzEvents_length]
  | q + 1, written, r => by
    simp [wideEvents, wideEvents_length base sp dst q (written + 16) r]
    omega

private theorem expectedEvents_length (base sp : BitVec 64) (dst n : Nat) :
    (expectedEvents base sp dst n).length ≤ 4 * n + 4 := by
  unfold expectedEvents
  simp only [List.length_append, List.length_cons, List.length_nil]
  split
  · next hlt => rw [cbzEvents_length]; omega
  · next _ =>
    rw [wideEvents_length]
    have hdiv : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
    omega

/-! ## Loop State & Two-Loop Execution -/

private structure LoopInv (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (written rem : Nat) (s : Arm64.State) : Prop where
  running : s.status = .Running
  loaded : e.prog.CodeLoaded s.mem
  sp : s.sp = e.state.sp
  x0 : s.readReg64 (.gpr 0#5) = addr (a.dst + written)
  x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 rem
  lr : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
  preserved : ∀ i, 19 ≤ i → i ≤ 29 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  writePerm : ∀ p, Within a.dst a.n p → s.mem.canWrite p 1 = true
  zeroed : ∀ j < written, s.mem.read8 (addr (a.dst + j)) = 0#8
  unchanged : ∀ p, ¬Within a.dst a.n p → s.mem.read8 p = m p

private theorem tailLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p) :
    ∀ rem written s, written + rem = a.n →
      s.pc = e.base + 0x1c#64 → 0 < rem → LoopInv e m a written rem s →
      ∃ f,
        DWalk e.prog e.mkEvent 0 s f
          ([⟨e.base + 0x1c#64, e.state.sp, [⟨true, addr (a.dst + written), 1⟩], none⟩,
            ⟨e.base + 0x20#64, e.state.sp, [], none⟩,
            ⟨e.base + 0x24#64, e.state.sp, [], none⟩] ++
           tailEvents e.base e.state.sp a.dst (written + 1) (rem - 1)) ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ i, 19 ≤ i → i ≤ 29 → f.readReg64 (argReg i) = e.state.readReg64 (argReg i)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        (∀ j < a.n, f.mem.read8 (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read8 p = m p) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hpos _; omega
  | succ rem ih =>
    intro written s hsum hpc _ hs
    have hfetch7 : e.prog.fetchMem s.mem s.pc = some i7 := by
      rw [hfix.1, hpc]
      have := fetch_word_at e.base words0 s.mem (hfix.1 ▸ hs.loaded) ⟨7, by decide⟩
      simpa [dec7, show 4 * 7 = 0x1c from rfl] using this
    have hwin_cur : Within a.dst a.n (addr (a.dst + written)) := by
      unfold Within
      have hfit : a.dst + written < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; omega
    have hw7 : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 1 = true := by
      rw [hs.x0]; exact hs.writePerm _ hwin_cur
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i7 s := ⟨_, rfl⟩
    have hs1_eq : s1 = ((s.setMem (s.mem.write8 (s.readReg64 (.gpr 0#5)) 0#8)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 1#64)).advancePC := by
      rw [hs1_def]; exact evalInst_strb_post1 e.prog s hw7
    have hs1_run : s1.status = .Running := by
      rw [hs1_eq, advancePC_status, writeReg64_status, setMem_status]; exact hs.running
    have hs1_sp : s1.sp = e.state.sp := by
      rw [hs1_eq, advancePC_sp, writeReg64_sp, setMem_sp]; exact hs.sp
    have hs1_pc : s1.pc = e.base + 0x20#64 := by
      rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hs1_mem : s1.mem = s.mem.write8 (addr (a.dst + written)) 0#8 := by
      rw [hs1_eq, advancePC_mem, writeReg64_mem]; dsimp only [Arm64.State.setMem]; rw [hs.x0]
    have hs1_load : e.prog.CodeLoaded s1.mem := by
      rw [hs1_mem, hfix.1]
      exact codeLoaded_write8 e s.mem a hfix.2.1 hApart written (by omega) hent.2.2 (hfix.1 ▸ hs.loaded)
    have hfetch8 : e.prog.fetchMem s1.mem s1.pc = some i8 := by
      rw [hfix.1, hs1_pc]
      have := fetch_word_at e.base words0 s1.mem (hfix.1 ▸ hs1_load) ⟨8, by decide⟩
      simpa [dec8, show 4 * 8 = 0x20 from rfl] using this
    obtain ⟨s2, hs2_def⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i8 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = ((s1.writeReg64 (.gpr 1#5) (s1.readReg64 (.gpr 1#5) - 1#64)).setPState
        (AddWithCarry64 (s1.readReg64 (.gpr 1#5)) (~~~1#64) true).2).advancePC := by
      rw [hs2_def]; exact evalInst_subs1 e.prog s1
    have hs2_run : s2.status = .Running := by
      rw [hs2_eq, advancePC_status, setPState_status, writeReg64_status]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by
      rw [hs2_eq, advancePC_sp, setPState_sp, writeReg64_sp]; exact hs1_sp
    have hs2_pc : s2.pc = e.base + 0x24#64 := by
      rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc]; bv_omega
    have hs2_mem : s2.mem = s1.mem := by
      rw [hs2_eq, advancePC_mem, setPState_mem, writeReg64_mem]
    have hs2_load : e.prog.CodeLoaded s2.mem := by rw [hs2_mem]; exact hs1_load
    have hfetch9 : e.prog.fetchMem s2.mem s2.pc = some i9 := by
      rw [hfix.1, hs2_pc]
      have := fetch_word_at e.base words0 s2.mem (hfix.1 ▸ hs2_load) ⟨9, by decide⟩
      simpa [dec9, show 4 * 9 = 0x24 from rfl] using this
    obtain ⟨s3, hs3_def⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i9 s2 := ⟨_, rfl⟩
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (rem + 1) := by
      rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), setMem_readReg64]
      exact hs.x1
    have hs2_z : s2.pstate.z = decide (rem = 0) := by
      rw [hs2_eq]; change (AddWithCarry64 (s1.readReg64 (.gpr 1#5)) (~~~1#64) true).2.z = _
      rw [hs1_x1, adc_sub_z]
      have hlt : rem + 1 < 2 ^ 64 := by have := hent.2.1; omega
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        omega
      rw [hsub]
      cases rem with
      | zero => rfl
      | succ r' =>
        simp only [decide_eq_false (by omega : ¬(r' + 1 = 0))]
        rw [beq_eq_false_iff_ne]
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at this
    have hev7 : e.mkEvent i7 s = ⟨e.base + 0x1c#64, e.state.sp, [⟨true, addr (a.dst + written), 1⟩], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hpc, hs.sp, dataAccesses_i7, hs.x0, callTarget]
    have hev8 : e.mkEvent i8 s1 = ⟨e.base + 0x20#64, e.state.sp, [], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hs1_pc, hs1_sp, dataAccesses, callTarget]
    have hev9 : e.mkEvent i9 s2 = ⟨e.base + 0x24#64, e.state.sp, [], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hs2_pc, hs2_sp, dataAccesses, callTarget]
    have hfit_succ : a.dst + written + 1 ≤ 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr (a.dst + (written + 1)) := by
      have h0 : s2.readReg64 (.gpr 0#5) = addr (a.dst + (written + 1)) := by
        rw [hs2_eq, advancePC_readReg64, setPState_readReg64,
          writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
          hs1_eq, advancePC_readReg64, writeReg64_readReg64_same _ 0#5 (by decide), hs.x0]
        exact addr_add_succ a.dst written hfit_succ
      rw [hs3_def, bCond_readReg64]; exact h0
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 rem := by
      have h1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 rem := by
        rw [hs2_eq, advancePC_readReg64, setPState_readReg64,
          writeReg64_readReg64_same _ 1#5 (by decide), hs1_x1]
        apply BitVec.eq_of_toNat_eq
        have hlt : rem + 1 < 2 ^ 64 := by have := hent.2.1; omega
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        omega
      rw [hs3_def, bCond_readReg64]; exact h1
    have hs3_mem : s3.mem = s.mem.write8 (addr (a.dst + written)) 0#8 := by
      have hm2 : s2.mem = s.mem.write8 (addr (a.dst + written)) 0#8 := by
        rw [hs2_mem, hs1_mem]
      rw [hs3_def, bCond_mem]; exact hm2
    have hs3_inv : LoopInv e m a (written + 1) rem s3 :=
      { running := by rw [hs3_def, bCond_status]; exact hs2_run
        loaded := by rw [hs3_def, bCond_mem]; exact hs2_load
        sp := by rw [hs3_def, bCond_sp]; exact hs2_sp
        x0 := hs3_x0
        x1 := hs3_x1
        lr := by
          have hlr2 : s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
            rw [hs2_eq, advancePC_readReg64, setPState_readReg64,
              writeReg64_readReg64_diff _ 1#5 30#5 _ (by decide),
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 30#5 _ (by decide),
              setMem_readReg64]
            exact hs.lr
          rw [hs3_def, bCond_readReg64]; exact hlr2
        preserved := fun i hi1 hi2 => by
          have hp2 : s2.readReg64 (argReg i) = e.state.readReg64 (argReg i) := by
            have hne1 : BitVec.ofNat 5 i ≠ 1#5 := by
              intro heq; have := congrArg BitVec.toNat heq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega
            have hne0 : BitVec.ofNat 5 i ≠ 0#5 := by
              intro heq; have := congrArg BitVec.toNat heq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega
            have harg : argReg i = .gpr (BitVec.ofNat 5 i) := rfl
            rw [harg, hs2_eq, advancePC_readReg64, setPState_readReg64,
              writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 i) _ hne1,
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 (BitVec.ofNat 5 i) _ hne0,
              setMem_readReg64]
            exact hs.preserved i hi1 hi2
          rw [hs3_def, bCond_readReg64]; exact hp2
        x18 := by
          have hp18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
            have harg18 : argReg 18 = .gpr 18#5 := rfl
            rw [harg18, hs2_eq, advancePC_readReg64, setPState_readReg64,
              writeReg64_readReg64_diff _ 1#5 18#5 _ (by decide),
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide),
              setMem_readReg64]
            exact hs.x18
          rw [hs3_def, bCond_readReg64]; exact hp18
        writePerm := fun p hp => by
          rw [hs3_mem, canWrite_write8]; exact hs.writePerm p hp
        zeroed := fun j hj => by
          rw [hs3_mem]
          by_cases hjw : j = written
          · subst hjw; rw [read8_write8_eq]
          · have hne : addr (a.dst + j) ≠ addr (a.dst + written) := by
              intro heq; have := congrArg BitVec.toNat heq
              have hf1 : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
              have hf2 : a.dst + written < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
              simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at this; omega
            rw [read8_write8_ne _ _ hne]; exact hs.zeroed j (by omega)
        unchanged := fun p hp => by
          rw [hs3_mem]
          have hne : p ≠ addr (a.dst + written) := fun heq => hp (heq ▸ hwin_cur)
          rw [read8_write8_ne _ _ hne]; exact hs.unchanged p hp }
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = e.base + 0x28#64 := by
        rw [hs3_def, evalInst_bCond_ne, hs2_z]
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Arm64.State.advancePC]
        rw [hs2_pc]; bv_omega
      have hfetch10 : e.prog.fetchMem s3.mem s3.pc = some i10 := by
        rw [hfix.1, hs3_pc]
        have := fetch_word_at e.base words0 s3.mem (hfix.1 ▸ hs3_inv.loaded) ⟨10, by decide⟩
        simpa [dec10, show 4 * 10 = 0x28 from rfl] using this
      let f := e.prog.evalInst i10 s3
      have hf_eq : f = s3.setPC (s3.readReg64 (.gpr 30#5)) := evalInst_ret e.prog (.gpr 30#5) s3
      have hf_run : f.status = .Running := by rw [hf_eq]; exact hs3_inv.running
      have hev10 : e.mkEvent i10 s3 = ⟨e.base + 0x28#64, e.state.sp, [], none⟩ := by
        rw [hfix.2.2.1]; simp [mkEv, hs3_pc, hs3_inv.sp, dataAccesses, callTarget]
      have hwalk : DWalk e.prog e.mkEvent 0 s f
          ([e.mkEvent i7 s, e.mkEvent i8 s1, e.mkEvent i9 s2, e.mkEvent i10 s3]) := by
        refine .step hs.running hfetch7 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs1_def]
        refine .step hs1_run hfetch8 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs2_def]
        refine .step hs2_run hfetch9 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs3_def]
        exact .last hs3_inv.running hfetch10 (by decide) hf_run
      rw [hev7, hev8, hev9, hev10] at hwalk
      refine ⟨f, hwalk, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hf_eq]; dsimp only [Arm64.State.setPC]; exact hs3_inv.lr
      · rw [hf_eq]; exact hs3_inv.sp
      · intro i hi1 hi2; rw [hf_eq]; exact hs3_inv.preserved i hi1 hi2
      · rw [hf_eq]; exact hs3_inv.x18
      · intro j hj; rw [hf_eq]; exact hs3_inv.zeroed j (by omega)
      · intro p hp; rw [hf_eq]; exact hs3_inv.unchanged p hp
    | succ r' =>
      have hs3_pc : s3.pc = e.base + 0x1c#64 := by
        rw [hs3_def, evalInst_bCond_ne, hs2_z]
        simp only [decide_eq_false (by omega : ¬(r' + 1 = 0)), Bool.not_false, ↓reduceIte,
          Arm64.State.setPC]
        rw [hs2_pc]; bv_omega
      obtain ⟨f, hwalk_rec, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :=
        ih (written + 1) s3 (by omega) hs3_pc (by omega) hs3_inv
      have hwalk : DWalk e.prog e.mkEvent 0 s f
          ([e.mkEvent i7 s, e.mkEvent i8 s1, e.mkEvent i9 s2] ++
           ([⟨e.base + 0x1c#64, e.state.sp, [⟨true, addr (a.dst + (written + 1)), 1⟩], none⟩,
             ⟨e.base + 0x20#64, e.state.sp, [], none⟩,
             ⟨e.base + 0x24#64, e.state.sp, [], none⟩] ++
            tailEvents e.base e.state.sp a.dst (written + 1 + 1) r')) := by
        refine .step hs.running hfetch7 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs1_def]
        refine .step hs1_run hfetch8 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs2_def]
        refine .step hs2_run hfetch9 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs3_def]
        exact hwalk_rec
      rw [hev7, hev8, hev9] at hwalk
      simpa [tailEvents, Nat.add_sub_cancel, List.cons_append, List.nil_append] using
        ⟨f, hwalk, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩

private theorem cbzStep (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p)
    (written rem : Nat) (s : Arm64.State) (hsum : written + rem = a.n)
    (hpc : s.pc = e.base + 0x18#64) (hs : LoopInv e m a written rem s) :
    ∃ f,
      DWalk e.prog e.mkEvent 0 s f (cbzEvents e.base e.state.sp a.dst written rem) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ i, 19 ≤ i → i ≤ 29 → f.readReg64 (argReg i) = e.state.readReg64 (argReg i)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      (∀ j < a.n, f.mem.read8 (addr (a.dst + j)) = 0#8) ∧
      (∀ p, ¬Within a.dst a.n p → f.mem.read8 p = m p) := by
  have hfetch6 : e.prog.fetchMem s.mem s.pc = some i6 := by
    rw [hfix.1, hpc]
    have := fetch_word_at e.base words0 s.mem (hfix.1 ▸ hs.loaded) ⟨6, by decide⟩
    simpa [dec6, show 4 * 6 = 0x18 from rfl] using this
  have hev6 : e.mkEvent i6 s = ⟨e.base + 0x18#64, e.state.sp, [], none⟩ := by
    rw [hfix.2.2.1]; simp [mkEv, hpc, hs.sp, dataAccesses, callTarget]
  cases rem with
  | zero =>
    have hwn : written = a.n := by omega
    subst hwn
    let s1 := e.prog.evalInst i6 s
    have hcbz : (s.readReg64 (.gpr 1#5) == 0#64) = true := by rw [hs.x1]; rfl
    have hs1_eq : s1 = s.setPC (s.pc + 16#64) := by
      dsimp only [s1]; rw [evalInst_cbz64, hcbz]; rfl
    have hs1_pc : s1.pc = e.base + 0x28#64 := by
      rw [hs1_eq]; dsimp only [Arm64.State.setPC]; rw [hpc]; bv_omega
    have hs1_run : s1.status = .Running := by rw [hs1_eq, setPC_status]; exact hs.running
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_eq, setPC_sp]; exact hs.sp
    have hfetch10 : e.prog.fetchMem s1.mem s1.pc = some i10 := by
      rw [hfix.1, hs1_pc, hs1_eq, setPC_mem]
      have := fetch_word_at e.base words0 s.mem (hfix.1 ▸ hs.loaded) ⟨10, by decide⟩
      simpa [dec10, show 4 * 10 = 0x28 from rfl] using this
    let f := e.prog.evalInst i10 s1
    have hf_eq : f = s1.setPC (s1.readReg64 (.gpr 30#5)) := evalInst_ret e.prog (.gpr 30#5) s1
    have hf_run : f.status = .Running := by rw [hf_eq, setPC_status]; exact hs1_run
    have hev10 : e.mkEvent i10 s1 = ⟨e.base + 0x28#64, e.state.sp, [], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hs1_pc, hs1_sp, dataAccesses, callTarget]
    have hwalk : DWalk e.prog e.mkEvent 0 s f [e.mkEvent i6 s, e.mkEvent i10 s1] := by
      refine .step hs.running hfetch6 (by simp [isReturn]) ?_
      rw [depthAfter_flat 0 (by decide) (by decide)]
      exact .last hs1_run hfetch10 (by decide) hf_run
    rw [hev6, hev10] at hwalk
    refine ⟨f, hwalk, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf_eq]; dsimp only [Arm64.State.setPC]; rw [hs1_eq, setPC_readReg64]; exact hs.lr
    · rw [hf_eq, setPC_sp]; exact hs1_sp
    · intro i hi1 hi2; rw [hf_eq, setPC_readReg64, hs1_eq, setPC_readReg64]; exact hs.preserved i hi1 hi2
    · rw [hf_eq, setPC_readReg64, hs1_eq, setPC_readReg64]; exact hs.x18
    · intro j hj; rw [hf_eq, setPC_mem, hs1_eq, setPC_mem]; exact hs.zeroed j hj
    · intro p hp; rw [hf_eq, setPC_mem, hs1_eq, setPC_mem]; exact hs.unchanged p hp
  | succ rem' =>
    let s1 := e.prog.evalInst i6 s
    have hlt : rem' + 1 < 2 ^ 64 := by have := hent.2.1; omega
    have hcbz : (s.readReg64 (.gpr 1#5) == 0#64) = false := by
      rw [hs.x1, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    have hs1_eq : s1 = s.advancePC := by
      dsimp only [s1]; rw [evalInst_cbz64, hcbz]; rfl
    have hs1_pc : s1.pc = e.base + 0x1c#64 := by
      rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hs1_inv : LoopInv e m a written (rem' + 1) s1 :=
      { running := by rw [hs1_eq, advancePC_status]; exact hs.running
        loaded := by rw [hs1_eq, advancePC_mem]; exact hs.loaded
        sp := by rw [hs1_eq, advancePC_sp]; exact hs.sp
        x0 := by rw [hs1_eq, advancePC_readReg64]; exact hs.x0
        x1 := by rw [hs1_eq, advancePC_readReg64]; exact hs.x1
        lr := by rw [hs1_eq, advancePC_readReg64]; exact hs.lr
        preserved := fun i hi1 hi2 => by rw [hs1_eq, advancePC_readReg64]; exact hs.preserved i hi1 hi2
        x18 := by rw [hs1_eq, advancePC_readReg64]; exact hs.x18
        writePerm := by rw [hs1_eq, advancePC_mem]; exact hs.writePerm
        zeroed := by rw [hs1_eq, advancePC_mem]; exact hs.zeroed
        unchanged := by rw [hs1_eq, advancePC_mem]; exact hs.unchanged }
    obtain ⟨f, hwalk_tail, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :=
      tailLoop e m a hent hfix hApart (rem' + 1) written s1 hsum hs1_pc (by omega) hs1_inv
    have hwalk : DWalk e.prog e.mkEvent 0 s f
        (e.mkEvent i6 s ::
          ([⟨e.base + 0x1c#64, e.state.sp, [⟨true, addr (a.dst + written), 1⟩], none⟩,
            ⟨e.base + 0x20#64, e.state.sp, [], none⟩,
            ⟨e.base + 0x24#64, e.state.sp, [], none⟩] ++
           tailEvents e.base e.state.sp a.dst (written + 1) (rem' + 1 - 1))) := by
      refine .step hs.running hfetch6 (by simp [isReturn]) ?_
      rw [depthAfter_flat 0 (by decide) (by decide)]
      exact hwalk_tail
    rw [hev6] at hwalk
    simpa [cbzEvents, Nat.add_sub_cancel] using ⟨f, hwalk, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩

private theorem wideLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p) :
    ∀ q r written s, written + (16 * q + r) = a.n → r < 16 →
      0 < q → s.pc = e.base + 0x08#64 → LoopInv e m a written (16 * q + r) s →
      ∃ f,
        DWalk e.prog e.mkEvent 0 s f (wideEvents e.base e.state.sp a.dst written q r) ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ i, 19 ≤ i → i ≤ 29 → f.readReg64 (argReg i) = e.state.readReg64 (argReg i)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        (∀ j < a.n, f.mem.read8 (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read8 p = m p) := by
  intro q
  induction q with
  | zero => intro _ _ _ _ _ hq _; omega
  | succ q ih =>
    intro r written s hsum hr16 _ hpc hs
    have hfetch2 : e.prog.fetchMem s.mem s.pc = some i2 := by
      rw [hfix.1, hpc]
      have := fetch_word_at e.base words0 s.mem (hfix.1 ▸ hs.loaded) ⟨2, by decide⟩
      simpa [dec2, show 4 * 2 = 0x08 from rfl] using this
    have hw1 : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true := by
      rw [hs.x0]
      apply canWrite8_of_canWrite1
      intro j hj
      have hf : a.dst + written + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
      rw [addr_add_nat (a.dst + written) j hf, show a.dst + written + j = a.dst + (written + j) by omega]
      apply hs.writePerm
      unfold Within
      simp [addr, BitVec.toNat_ofNat]; omega
    have hw2 : s.mem.canWrite (s.readReg64 (.gpr 0#5) + 8#64) 8 = true := by
      have hf8 : a.dst + written + 8 ≤ 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
      rw [hs.x0, addr_add_8 a.dst written hf8]
      apply canWrite8_of_canWrite1
      intro j hj
      have hf : a.dst + (written + 8) + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
      rw [addr_add_nat (a.dst + (written + 8)) j hf, show a.dst + (written + 8) + j = a.dst + (written + 8 + j) by omega]
      apply hs.writePerm
      unfold Within
      simp [addr, BitVec.toNat_ofNat]; omega
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i2 s := ⟨_, rfl⟩
    have hs1_eq : s1 = ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr 0#5)) 0#64).write64
        (s.readReg64 (.gpr 0#5) + 8#64) 0#64)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 16#64)).advancePC := by
      rw [hs1_def]; exact evalInst_stp_post16 e.prog s hw1 hw2
    have hs1_run : s1.status = .Running := by
      rw [hs1_eq, advancePC_status, writeReg64_status, setMem_status]; exact hs.running
    have hs1_sp : s1.sp = e.state.sp := by
      rw [hs1_eq, advancePC_sp, writeReg64_sp, setMem_sp]; exact hs.sp
    have hs1_pc : s1.pc = e.base + 0x0c#64 := by
      rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hf8 : a.dst + written + 8 ≤ 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
    have hs1_mem : s1.mem = (s.mem.write64 (addr (a.dst + written)) 0#64).write64
        (addr (a.dst + (written + 8))) 0#64 := by
      rw [hs1_eq, advancePC_mem, writeReg64_mem]; dsimp only [Arm64.State.setMem]
      rw [hs.x0, addr_add_8 a.dst written hf8]
    have hs1_load : e.prog.CodeLoaded s1.mem := by
      rw [hs1_mem, hfix.1]
      apply codeLoaded_write64 e _ a hfix.2.1 hApart (written + 8) (by omega) hent.2.2
      exact codeLoaded_write64 e s.mem a hfix.2.1 hApart written (by omega) hent.2.2 (hfix.1 ▸ hs.loaded)
    have hfetch3 : e.prog.fetchMem s1.mem s1.pc = some i3 := by
      rw [hfix.1, hs1_pc]
      have := fetch_word_at e.base words0 s1.mem (hfix.1 ▸ hs1_load) ⟨3, by decide⟩
      simpa [dec3, show 4 * 3 = 0x0c from rfl] using this
    obtain ⟨s2, hs2_def⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i3 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = (s1.writeReg64 (.gpr 1#5) (s1.readReg64 (.gpr 1#5) - 16#64)).advancePC := by
      rw [hs2_def]; exact evalInst_sub16 e.prog s1
    have hs2_run : s2.status = .Running := by
      rw [hs2_eq, advancePC_status, writeReg64_status]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by
      rw [hs2_eq, advancePC_sp, writeReg64_sp]; exact hs1_sp
    have hs2_pc : s2.pc = e.base + 0x10#64 := by
      rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc]; bv_omega
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, advancePC_mem, writeReg64_mem]
    have hs2_load : e.prog.CodeLoaded s2.mem := by rw [hs2_mem]; exact hs1_load
    have hfetch4 : e.prog.fetchMem s2.mem s2.pc = some i4 := by
      rw [hfix.1, hs2_pc]
      have := fetch_word_at e.base words0 s2.mem (hfix.1 ▸ hs2_load) ⟨4, by decide⟩
      simpa [dec4, show 4 * 4 = 0x10 from rfl] using this
    obtain ⟨s3, hs3_def⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i4 s2 := ⟨_, rfl⟩
    have hs3_eq : s3 = (s2.setPState (AddWithCarry64 (s2.readReg64 (.gpr 1#5)) (~~~16#64) true).2).advancePC := by
      rw [hs3_def]; exact evalInst_cmp16 e.prog s2
    have hs3_run : s3.status = .Running := by
      rw [hs3_eq, advancePC_status, setPState_status]; exact hs2_run
    have hs3_sp : s3.sp = e.state.sp := by
      rw [hs3_eq, advancePC_sp, setPState_sp]; exact hs2_sp
    have hs3_pc : s3.pc = e.base + 0x14#64 := by
      rw [hs3_eq]; change s2.pc + 4#64 = _; rw [hs2_pc]; bv_omega
    have hs3_mem : s3.mem = s1.mem := by rw [hs3_eq, advancePC_mem, setPState_mem, hs2_mem]
    have hs3_load : e.prog.CodeLoaded s3.mem := by rw [hs3_mem]; exact hs1_load
    have hfetch5 : e.prog.fetchMem s3.mem s3.pc = some i5 := by
      rw [hfix.1, hs3_pc]
      have := fetch_word_at e.base words0 s3.mem (hfix.1 ▸ hs3_load) ⟨5, by decide⟩
      simpa [dec5, show 4 * 5 = 0x14 from rfl] using this
    obtain ⟨s4, hs4_def⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i5 s3 := ⟨_, rfl⟩
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16 * (q + 1) + r) := by
      rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), setMem_readReg64]
      exact hs.x1
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16 * q + r) := by
      rw [hs2_eq, advancePC_readReg64, writeReg64_readReg64_same _ 1#5 (by decide), hs1_x1]
      apply BitVec.eq_of_toNat_eq
      have hlt : 16 * (q + 1) + r < 2 ^ 64 := by have := hent.2.1; omega
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : 16 * q + r < 2 ^ 64)]
      omega
    have hs3_c : s3.pstate.c = decide (16 ≤ 16 * q + r) := by
      rw [hs3_eq]; change (AddWithCarry64 (s2.readReg64 (.gpr 1#5)) (~~~16#64) true).2.c = _
      rw [hs2_x1, adc_sub_carry]
      have hlt : 16 * q + r < 2 ^ 64 := by have := hent.2.1; omega
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hev2 : e.mkEvent i2 s =
        ⟨e.base + 0x08#64, e.state.sp,
          [⟨true, addr (a.dst + written), 8⟩, ⟨true, addr (a.dst + written) + 8#64, 8⟩], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hpc, hs.sp, dataAccesses_i2, hs.x0, callTarget]
    have hev3 : e.mkEvent i3 s1 = ⟨e.base + 0x0c#64, e.state.sp, [], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hs1_pc, hs1_sp, dataAccesses, callTarget]
    have hev4 : e.mkEvent i4 s2 = ⟨e.base + 0x10#64, e.state.sp, [], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hs2_pc, hs2_sp, dataAccesses, callTarget]
    have hev5 : e.mkEvent i5 s3 = ⟨e.base + 0x14#64, e.state.sp, [], none⟩ := by
      rw [hfix.2.2.1]; simp [mkEv, hs3_pc, hs3_sp, dataAccesses, callTarget]
    have hfit16 : a.dst + written + 16 ≤ 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
    have hs4_inv : LoopInv e m a (written + 16) (16 * q + r) s4 :=
      { running := by rw [hs4_def, bCond_status]; exact hs3_run
        loaded := by rw [hs4_def, bCond_mem]; exact hs3_load
        sp := by rw [hs4_def, bCond_sp]; exact hs3_sp
        x0 := by
          have h0 : s3.readReg64 (.gpr 0#5) = addr (a.dst + (written + 16)) := by
            rw [hs3_eq, advancePC_readReg64, setPState_readReg64,
              hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_same _ 0#5 (by decide), hs.x0]
            exact addr_add_16 a.dst written hfit16
          rw [hs4_def, bCond_readReg64]; exact h0
        x1 := by
          have h1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16 * q + r) := by
            rw [hs3_eq, advancePC_readReg64, setPState_readReg64]; exact hs2_x1
          rw [hs4_def, bCond_readReg64]; exact h1
        lr := by
          have hlr3 : s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
            rw [hs3_eq, advancePC_readReg64, setPState_readReg64,
              hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 1#5 30#5 _ (by decide),
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 30#5 _ (by decide),
              setMem_readReg64]
            exact hs.lr
          rw [hs4_def, bCond_readReg64]; exact hlr3
        preserved := fun i hi1 hi2 => by
          have hp3 : s3.readReg64 (argReg i) = e.state.readReg64 (argReg i) := by
            have hne1 : BitVec.ofNat 5 i ≠ 1#5 := by
              intro heq; have := congrArg BitVec.toNat heq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega
            have hne0 : BitVec.ofNat 5 i ≠ 0#5 := by
              intro heq; have := congrArg BitVec.toNat heq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega
            have harg : argReg i = .gpr (BitVec.ofNat 5 i) := rfl
            rw [harg, hs3_eq, advancePC_readReg64, setPState_readReg64,
              hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 i) _ hne1,
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 (BitVec.ofNat 5 i) _ hne0,
              setMem_readReg64]
            exact hs.preserved i hi1 hi2
          rw [hs4_def, bCond_readReg64]; exact hp3
        x18 := by
          have hp18 : s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
            have harg18 : argReg 18 = .gpr 18#5 := rfl
            rw [harg18, hs3_eq, advancePC_readReg64, setPState_readReg64,
              hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 1#5 18#5 _ (by decide),
              hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide),
              setMem_readReg64]
            exact hs.x18
          rw [hs4_def, bCond_readReg64]; exact hp18
        writePerm := fun p hp => by
          have hm4 : s4.mem = s1.mem := by rw [hs4_def, bCond_mem]; exact hs3_mem
          rw [hm4, hs1_mem, canWrite_write64, canWrite_write64]
          exact hs.writePerm p hp
        zeroed := fun j hj => by
          have hm4 : s4.mem = s1.mem := by rw [hs4_def, bCond_mem]; exact hs3_mem
          rw [hm4, hs1_mem]
          have hFit0 : Fits (a.dst + written) 8 := by have := hent.2.2; unfold Fits at this ⊢; omega
          have hFit8 : Fits (a.dst + (written + 8)) 8 := by have := hent.2.2; unfold Fits at this ⊢; omega
          by_cases hj8 : j < written
          · have hnot8 : ¬Within (a.dst + (written + 8)) 8 (addr (a.dst + j)) := by
              unfold Within
              have hf : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
              simp [addr, BitVec.toNat_ofNat]; omega
            have hnot0 : ¬Within (a.dst + written) 8 (addr (a.dst + j)) := by
              unfold Within
              have hf : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
              simp [addr, BitVec.toNat_ofNat]; omega
            rw [read8_write64_outside _ _ hFit8 _ _ hnot8, read8_write64_outside _ _ hFit0 _ _ hnot0]
            exact hs.zeroed j hj8
          · by_cases hj16 : j < written + 8
            · have hnot8 : ¬Within (a.dst + (written + 8)) 8 (addr (a.dst + j)) := by
                unfold Within
                have hf : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
                simp [addr, BitVec.toNat_ofNat]; omega
              rw [read8_write64_outside _ _ hFit8 _ _ hnot8]
              have heq_idx : a.dst + j = (a.dst + written) + (j - written) := by omega
              rw [heq_idx, read8_write64_byte _ _ hFit0 _ (j - written) (by omega)]
              apply BitVec.eq_of_toNat_eq; simp
            · have heq_idx : a.dst + j = (a.dst + (written + 8)) + (j - (written + 8)) := by omega
              rw [heq_idx, read8_write64_byte _ _ hFit8 _ (j - (written + 8)) (by omega)]
              apply BitVec.eq_of_toNat_eq; simp
        unchanged := fun p hp => by
          have hm4 : s4.mem = s1.mem := by rw [hs4_def, bCond_mem]; exact hs3_mem
          rw [hm4, hs1_mem]
          have hFit0 : Fits (a.dst + written) 8 := by have := hent.2.2; unfold Fits at this ⊢; omega
          have hFit8 : Fits (a.dst + (written + 8)) 8 := by have := hent.2.2; unfold Fits at this ⊢; omega
          have hnot8 : ¬Within (a.dst + (written + 8)) 8 p := fun hw => by
            apply hp; unfold Within at hw ⊢; omega
          have hnot0 : ¬Within (a.dst + written) 8 p := fun hw => by
            apply hp; unfold Within at hw ⊢; omega
          rw [read8_write64_outside _ _ hFit8 _ _ hnot8, read8_write64_outside _ _ hFit0 _ _ hnot0]
          exact hs.unchanged p hp }
    cases q with
    | zero =>
      have hs4_pc : s4.pc = e.base + 0x18#64 := by
        rw [hs4_def, evalInst_bCond_cs, hs3_c]
        have hd : decide (16 ≤ 16 * 0 + r) = false := decide_eq_false (by omega)
        rw [hd]
        change s3.pc + 4#64 = _
        rw [hs3_pc]; bv_omega
      obtain ⟨f, hwalk_cbz, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :=
        cbzStep e m a hent hfix hApart (written + 16) (16 * 0 + r) s4 (by omega) hs4_pc hs4_inv
      have hwalk : DWalk e.prog e.mkEvent 0 s f
          ([e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3] ++
           cbzEvents e.base e.state.sp a.dst (written + 16) r) := by
        refine .step hs.running hfetch2 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs1_def]
        refine .step hs1_run hfetch3 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs2_def]
        refine .step hs2_run hfetch4 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs3_def]
        refine .step hs3_run hfetch5 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs4_def]
        simpa using hwalk_cbz
      rw [hev2, hev3, hev4, hev5] at hwalk
      simpa [wideEvents] using ⟨f, hwalk, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩
    | succ q' =>
      have hs4_pc : s4.pc = e.base + 0x08#64 := by
        rw [hs4_def, evalInst_bCond_cs, hs3_c]
        have hd : decide (16 ≤ 16 * (q' + 1) + r) = true := decide_eq_true (by omega)
        rw [hd]
        change s3.pc + 0xfffffffffffffff4#64 = _
        rw [hs3_pc]; bv_omega
      obtain ⟨f, hwalk_rec, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :=
        ih r (written + 16) s4 (by omega) hr16 (by omega) hs4_pc hs4_inv
      have hwalk : DWalk e.prog e.mkEvent 0 s f
          ([e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3] ++
           wideEvents e.base e.state.sp a.dst (written + 16) (q' + 1) r) := by
        refine .step hs.running hfetch2 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs1_def]
        refine .step hs1_run hfetch3 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs2_def]
        refine .step hs2_run hfetch4 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs3_def]
        refine .step hs3_run hfetch5 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide), ← hs4_def]
        exact hwalk_rec
      rw [hev2, hev3, hev4, hev5] at hwalk
      simpa [wideEvents] using ⟨f, hwalk, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩

/-! ## Event Footprint Helpers -/

private theorem tailEvents_props (e : Env) (a : Args) (hFit : Fits a.dst a.n) :
    ∀ rem written, written + rem ≤ a.n →
      (∀ ev ∈ tailEvents e.base e.state.sp a.dst written rem,
        ev.low = e.state.sp ∧ ev.target = none ∧
        ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within a.dst a.n p)
  | 0, written, _ => by
    intro ev hev
    simp only [tailEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rw [hev]
    exact ⟨rfl, rfl, fun da hda => by cases hda⟩
  | rem + 1, written, hle => by
    intro ev hev
    simp only [tailEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
    rcases hev with hev | hev | hev | hev
    · rw [hev]
      refine ⟨rfl, rfl, fun da hda => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rw [hda]
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]
      unfold Within
      have hf : a.dst + written < 2 ^ 64 := by unfold Fits at hFit; omega
      simp [addr, BitVec.toNat_ofNat]; omega
    · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
    · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
    · exact tailEvents_props e a hFit rem (written + 1) (by omega) ev hev

private theorem cbzEvents_props (e : Env) (a : Args) (hFit : Fits a.dst a.n)
    (written rem : Nat) (hle : written + rem ≤ a.n) :
    ∀ ev ∈ cbzEvents e.base e.state.sp a.dst written rem,
      ev.low = e.state.sp ∧ ev.target = none ∧
      ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within a.dst a.n p := by
  intro ev hev
  unfold cbzEvents at hev
  simp only [List.mem_cons] at hev
  rcases hev with hev | hev
  · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
  · cases rem with
    | zero =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
    | succ rem' =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
      rcases hev with hev | hev | hev | hev
      · rw [hev]
        refine ⟨rfl, rfl, fun da hda => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
        rw [hda]
        refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]
        unfold Within
        have hf : a.dst + written < 2 ^ 64 := by unfold Fits at hFit; omega
        simp [addr, BitVec.toNat_ofNat]; omega
      · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
      · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
      · exact tailEvents_props e a hFit rem' (written + 1) (by omega) ev hev

private theorem wideEvents_props (e : Env) (a : Args) (hFit : Fits a.dst a.n) :
    ∀ q written r, written + (16 * q + r) ≤ a.n →
      (∀ ev ∈ wideEvents e.base e.state.sp a.dst written q r,
        ev.low = e.state.sp ∧ ev.target = none ∧
        ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within a.dst a.n p)
  | 0, written, r, hle => by
    intro ev hev
    exact cbzEvents_props e a hFit written r (by omega) ev hev
  | q + 1, written, r, hle => by
    intro ev hev
    simp only [wideEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
    rcases hev with hev | hev | hev | hev | hev
    · rw [hev]
      refine ⟨rfl, rfl, fun da hda => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact addr_within_sub hFit (by omega) hj
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hf8 : a.dst + written + 8 ≤ 2 ^ 64 := by unfold Fits at hFit; omega
        rw [addr_add_8 a.dst written hf8]
        exact addr_within_sub hFit (by omega) hj
    · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
    · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
    · rw [hev]; exact ⟨rfl, rfl, fun da hda => by cases hda⟩
    · exact wideEvents_props e a hFit q (written + 16) r (by omega) ev hev

private theorem expectedEvents_props (e : Env) (a : Args) (hFit : Fits a.dst a.n) :
    ∀ ev ∈ expectedEvents e.base e.state.sp a.dst a.n,
      ev.low = e.state.sp ∧ ev.target = none ∧
      ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within a.dst a.n p := by
  intro ev hev
  unfold expectedEvents at hev
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with (rfl | rfl) | hev
  · exact ⟨rfl, rfl, fun da hda => by cases hda⟩
  · exact ⟨rfl, rfl, fun da hda => by cases hda⟩
  · split at hev
    · exact cbzEvents_props e a hFit 0 a.n (by omega) ev hev
    · have hdiv : 0 + (16 * (a.n / 16) + a.n % 16) ≤ a.n := by
        have := Nat.div_add_mod a.n 16; omega
      exact wideEvents_props e a hFit (a.n / 16) 0 (a.n % 16) hdiv ev hev

/-! ## Top-Level Equivalence, PublicTrace & NonVacuity -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f,
      DWalk e.prog e.mkEvent 0 e.state f (expectedEvents e.base e.state.sp a.dst a.n) ∧
      spec.Guarantees .arm64 stepBound (stack e) m a
        (project e f (expectedEvents e.base e.state.sp a.dst a.n)) ∧
      Returned e f := by
  have hpc0 : e.state.pc = e.base := by rw [hadm.pc, hfix.2.2.2]; simp
  have hApart : ∀ p, Within a.dst a.n p → ¬image e p := hadm.dataApart
  have hfetch0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hfix.1, hpc0]
    have := fetch_word_at e.base words0 e.state.mem (hfix.1 ▸ hadm.loaded) ⟨0, by decide⟩
    simpa [dec0] using this
  let s1 := e.prog.evalInst i0 e.state
  have hlen : (argsList a).length = 2 := rfl
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.dst := hadm.argRegs 0 (by rw [hlen]; omega)
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := hadm.argRegs 1 (by rw [hlen]; omega)
  have hs1_eq : s1 = (e.state.setPState (AddWithCarry64 (e.state.readReg64 (.gpr 1#5)) (~~~16#64) true).2).advancePC :=
    evalInst_cmp16 e.prog e.state
  have hs1_run : s1.status = .Running := by
    rw [hs1_eq, advancePC_status, setPState_status]; exact hadm.running
  have hs1_sp : s1.sp = e.state.sp := by
    rw [hs1_eq, advancePC_sp, setPState_sp]
  have hs1_pc : s1.pc = e.base + 0x04#64 := by
    rw [hs1_eq]; change e.state.pc + 4#64 = _; rw [hpc0]
  have hs1_mem : s1.mem = e.state.mem := by
    rw [hs1_eq, advancePC_mem, setPState_mem]
  have hs1_load : e.prog.CodeLoaded s1.mem := by rw [hs1_mem]; exact hadm.loaded
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hfix.1, hs1_pc]
    have := fetch_word_at e.base words0 s1.mem (hfix.1 ▸ hs1_load) ⟨1, by decide⟩
    simpa [dec1, show 4 * 1 = 0x04 from rfl] using this
  let s2 := e.prog.evalInst i1 s1
  have hs1_c : s1.pstate.c = decide (16 ≤ a.n) := by
    rw [hs1_eq]; change (AddWithCarry64 (e.state.readReg64 (.gpr 1#5)) (~~~16#64) true).2.c = _
    rw [hx1_0, adc_sub_carry]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hent.2.1]
  have hev0 : e.mkEvent i0 e.state = ⟨e.base, e.state.sp, [], none⟩ := by
    rw [hfix.2.2.1]; simp [mkEv, hpc0, dataAccesses, callTarget]
  have hev1 : e.mkEvent i1 s1 = ⟨e.base + 0x04#64, e.state.sp, [], none⟩ := by
    rw [hfix.2.2.1]; simp [mkEv, hs1_pc, hs1_sp, dataAccesses, callTarget]
  have hs2_inv : LoopInv e m a 0 a.n s2 :=
    { running := by dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hs1_run
      loaded := by dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hs1_load
      sp := by dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hs1_sp
      x0 := by
        have hx0_1 : s1.readReg64 (.gpr 0#5) = addr (a.dst + 0) := by
          rw [hs1_eq, advancePC_readReg64, setPState_readReg64]
          simpa using hx0_0
        dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hx0_1
      x1 := by
        have hx1_1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := by
          rw [hs1_eq, advancePC_readReg64, setPState_readReg64]; exact hx1_0
        dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hx1_1
      lr := by
        have hlr1 : s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
          rw [hs1_eq, advancePC_readReg64, setPState_readReg64]
        dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hlr1
      preserved := fun i _ _ => by
        have hp1 : s1.readReg64 (argReg i) = e.state.readReg64 (argReg i) := by
          rw [hs1_eq, advancePC_readReg64, setPState_readReg64]
        dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hp1
      x18 := by
        have hp18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          rw [hs1_eq, advancePC_readReg64, setPState_readReg64]
        dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hp18
      writePerm := fun p hp => by
        have hm2 : s2.mem = e.state.mem := by
          dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hs1_mem
        rw [hm2]
        exact (hadm.writePerm p hp).2
      zeroed := fun j hj => by omega
      unchanged := fun p _ => by
        have hm2 : s2.mem = e.state.mem := by
          dsimp only [s2]; rw [evalInst_bCond_cc]; split <;> exact hs1_mem
        rw [hm2]
        exact hadm.memory p }
  obtain ⟨f, hwalk, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :
      ∃ f, DWalk e.prog e.mkEvent 0 e.state f (expectedEvents e.base e.state.sp a.dst a.n) ∧
        f.status = .Running ∧ f.pc = ret e ∧ f.sp = e.state.sp ∧
        (∀ i, 19 ≤ i → i ≤ 29 → f.readReg64 (argReg i) = e.state.readReg64 (argReg i)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        (∀ j < a.n, f.mem.read8 (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read8 p = m p) := by
    by_cases hlt16 : a.n < 16
    · have hs2_pc : s2.pc = e.base + 0x18#64 := by
        dsimp only [s2]; rw [evalInst_bCond_cc, hs1_c]
        have hd : decide (16 ≤ a.n) = false := decide_eq_false (by omega)
        rw [hd]
        change s1.pc + 20#64 = _
        rw [hs1_pc]; bv_omega
      obtain ⟨f, hwalk_cbz, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :=
        cbzStep e m a hent hfix hApart 0 a.n s2 (by omega) hs2_pc hs2_inv
      have hw : DWalk e.prog e.mkEvent 0 e.state f
          ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ cbzEvents e.base e.state.sp a.dst 0 a.n) := by
        refine .step hadm.running hfetch0 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide)]
        refine .step hs1_run hfetch1 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide)]
        exact hwalk_cbz
      rw [hev0, hev1] at hw
      refine ⟨f, ?_, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩
      simpa [expectedEvents, hlt16] using hw
    · have hs2_pc : s2.pc = e.base + 0x08#64 := by
        dsimp only [s2]; rw [evalInst_bCond_cc, hs1_c]
        have hd : decide (16 ≤ a.n) = true := decide_eq_true (by omega)
        rw [hd]
        change s1.pc + 4#64 = _
        rw [hs1_pc]; bv_omega
      have hdiv : 16 * (a.n / 16) + a.n % 16 = a.n := Nat.div_add_mod a.n 16
      have hs2_inv' : LoopInv e m a 0 (16 * (a.n / 16) + a.n % 16) s2 := by simpa [hdiv] using hs2_inv
      obtain ⟨f, hwalk_wide, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩ :=
        wideLoop e m a hent hfix hApart (a.n / 16) (a.n % 16) 0 s2 (by omega) (Nat.mod_lt _ (by decide))
          (Nat.div_pos (by omega) (by decide)) hs2_pc hs2_inv'
      have hw : DWalk e.prog e.mkEvent 0 e.state f
          ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ wideEvents e.base e.state.sp a.dst 0 (a.n / 16) (a.n % 16)) := by
        refine .step hadm.running hfetch0 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide)]
        refine .step hs1_run hfetch1 (by simp [isReturn]) ?_
        rw [depthAfter_flat 0 (by decide) (by decide)]
        exact hwalk_wide
      rw [hev0, hev1] at hw
      refine ⟨f, ?_, hf_run, hf_pc, hf_sp, hf_pres, hf_x18, hf_zero, hf_unch⟩
      simpa [expectedEvents, hlt16] using hw
  have hprops := expectedEvents_props e a hent.2.2
  have hreads_nil : (project e f (expectedEvents e.base e.state.sp a.dst a.n)).reads = [] := by
    change dataBytes e false (expectedEvents e.base e.state.sp a.dst a.n) = []
    unfold dataBytes
    have hempty : ((expectedEvents e.base e.state.sp a.dst a.n).flatMap Event.accesses).filter
        (fun a => a.write == false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro da hda
      rw [List.mem_flatMap] at hda
      obtain ⟨ev, hev, hda_ev⟩ := hda
      have hw := (hprops ev hev).2.2 da hda_ev
      simp [hw.1]
    rw [hempty]; rfl
  have hwrites_ok : ∀ p ∈ (project e f (expectedEvents e.base e.state.sp a.dst a.n)).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    change p ∈ dataBytes e true (expectedEvents e.base e.state.sp a.dst a.n) at hp
    unfold dataBytes at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨⟨da, ⟨⟨ev, hev, hda_ev⟩, _⟩, hda_addr⟩, _⟩ := hp
    have hda_w := ((hprops ev hev).2.2 da hda_ev).2 p hda_addr
    exact Or.inl hda_w
  have hcalls_nil : (project e f (expectedEvents e.base e.state.sp a.dst a.n)).calls = [] :=
    calls_eq_nil_of_all e _ fun ev hev => (hprops ev hev).2.1
  have hstack_zero : (project e f (expectedEvents e.base e.state.sp a.dst a.n)).stack = 0 :=
    stackUse_eq_zero_of_sp e _ fun ev hev => (hprops ev hev).1
  refine ⟨f, hwalk, ?_, ⟨hf_pc, hf_sp, hf_pres, hf_x18⟩⟩
  refine
    { result := hf_zero
      writes := hwrites_ok
      reads := fun p hp => by rw [hreads_nil] at hp; cases hp
      unchanged := fun p hnw _ _ => hf_unch p hnw
      rollback := fun _ _ hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcalls_nil] at hc; cases hc
      stack := by rw [hstack_zero]; exact Nat.zero_le _
      steps := expectedEvents_length e.base e.state.sp a.dst a.n
      effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, hwalk, hguar, hret⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f (expectedEvents e.base e.state.sp a.dst a.n),
    expectedEvents e.base e.state.sp a.dst a.n, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _hnonsec hex1 hex2
  change Env at e₁ e₂
  obtain ⟨f1', hw1, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', hw2, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1, hwalk1, hp1⟩
  rcases hex2 with ⟨evs2, hwalk2, hp2⟩
  obtain ⟨_, rfl⟩ := DWalk.unique hw1 hwalk1
  obtain ⟨_, rfl⟩ := DWalk.unique hw2 hwalk2
  obtain ⟨hbase, htext, _, hstk, _, hsp, _⟩ := hpub
  have hev_eq : expectedEvents e₁.base e₁.state.sp a.dst a.n =
      expectedEvents e₂.base e₂.state.sp a.dst a.n := by
    rw [show e₁.base = e₂.base from hbase, show e₁.state.sp = e₂.state.sp from hsp]
  have hdb_eq : ∀ b, dataBytes e₁ b (expectedEvents e₁.base e₁.state.sp a.dst a.n) =
      dataBytes e₂ b (expectedEvents e₂.base e₂.state.sp a.dst a.n) := by
    intro b
    rw [hev_eq]
    unfold dataBytes
    exact List.filter_congr fun p _ => by
      have hstk_eq : stack e₁ p ↔ stack e₂ p := by
        unfold stack
        rw [show e₁.state.sp = e₂.state.sp from hsp, show e₁.stackBytes = e₂.stackBytes from hstk]
      have himg_eq : image e₁ p ↔ image e₂ p := by
        unfold image
        rw [show e₁.base = e₂.base from hbase, show e₁.textBytes = e₂.textBytes from htext]
      have hdec_s : decide (stack e₁ p) = decide (stack e₂ p) := by
        by_cases h1 : stack e₁ p
        · simp [h1, hstk_eq.mp h1]
        · have h2 : ¬stack e₂ p := fun h => h1 (hstk_eq.mpr h)
          simp [h1, h2]
      have hdec_i : decide (image e₁ p) = decide (image e₂ p) := by
        by_cases h1 : image e₁ p
        · simp [h1, himg_eq.mp h1]
        · have h2 : ¬image e₂ p := fun h => h1 (himg_eq.mpr h)
          simp [h1, h2]
      rw [hdec_s, hdec_i]
  have hprops1 := expectedEvents_props e₁ a hent1.2.2
  have hprops2 := expectedEvents_props e₂ a hent2.2.2
  have hcalls1 : calls e₁ (expectedEvents e₁.base e₁.state.sp a.dst a.n) = [] :=
    calls_eq_nil_of_all e₁ _ fun ev hev => (hprops1 ev hev).2.1
  have hcalls2 : calls e₂ (expectedEvents e₂.base e₂.state.sp a.dst a.n) = [] :=
    calls_eq_nil_of_all e₂ _ fun ev hev => (hprops2 ev hev).2.1
  rw [hp1, hp2]
  refine ⟨hdb_eq false, hdb_eq true, hcalls1.trans hcalls2.symm, rfl, ?_⟩
  change (expectedEvents e₁.base e₁.state.sp a.dst a.n).length =
    (expectedEvents e₂.base e₂.state.sp a.dst a.n).length
  rw [hev_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x300000#64
  let a : Args := ⟨0x200000, 16⟩
  let prog : Arm64.Program := Arm64.Program.ofWords base words0.toList
  let codeMem : Arm64.Memory := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if 0x200000 ≤ p.toNat ∧ p.toNat < 0x200010 then
          some (some Perm.rw, 0#8)
        else
          codeMem.cells p }
  have hcode : prog.CodeLoaded mem := by
    have hcm : prog.CodeLoaded codeMem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
    unfold Arm64.Program.CodeLoaded at hcm ⊢
    refine ⟨hcm.1, hcm.2.1, fun i hi => ?_⟩
    have hc := hcm.2.2 i hi
    have hcl : prog.code.length = 44 := by
      dsimp only [prog]; rw [ofWords_code_length, Array.length_toList, words0_size]
    rw [hcl] at hi
    have hnot : ¬(0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200010) := by
      have hpn : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
        change (base + BitVec.ofNat 64 i).toNat = 0x400000 + i
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base]
        rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
      rw [hpn]; omega
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
      mem, hnot, ite_false] at hc ⊢
    exact hc
  let st : Arm64.State :=
    { pc := base
      sp := sp
      regs := ((RegFile.empty.write 0#5 (addr a.dst)).write 1#5 (BitVec.ofNat 64 a.n))
      mem := mem
      status := .Running }
  let e : Env :=
    { state := st
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  refine ⟨e, mem.read8, a, ⟨by decide, by decide, by unfold Fits a; decide⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := hcode
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => have hlen : (argsList a).length = 2 := rfl; omega
      argFit := fun x hx => by
        unfold argsList Zero.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        simp only [stack, e, st, sp] at hp
        have hsp0 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
        rw [hsp0] at hp; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        simp only [image, Within, e, base] at *
        have hb : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [hb]; dsimp [a] at h1 h2; omega
      stackPerm := fun p hp => by
        simp only [stack, e, st, sp] at hp
        have hsp0 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
        rw [hsp0] at hp; omega
      readPerm := fun _ h => False.elim h
      writePerm := fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        have hrange : 0x200000 ≤ p.toNat ∧ p.toNat < 0x200010 := by dsimp only [a] at h1 h2; exact ⟨h1, h2⟩
        have hm : mem.perm p = some Perm.rw ∧ mem.isLazyFree p = false := by
          simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, hrange]; exact ⟨rfl, rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, e, st, hm.1, hm.2, Perm.rw] }

end Lantern.ARM64.lantern_zero
