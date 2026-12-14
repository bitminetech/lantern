import LanternReference.GetBlockRootAtSlot
import LanternModels.ARM64.lantern_get_block_root_at_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_block_root_at_slot` (`fork` object, 72 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_get_block_root_at_slot

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_block_root_at_slot
open Lantern.Reference
open Lantern.Reference.GetBlockRootAtSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBlockRootAtSlot.spec

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def presetTextBytes : Preset → Nat
  | _ => 72

private def w0 : BitVec 32 := 0xf9400024#32
private def w1 : BitVec 32 := 0xf9401805#32
private def w2 : BitVec 32 := 0xeb05009f#32
private def w3 : BitVec 32 := 0x540001a2#32
private def w4 : BitVec 32 := 0xcb0400a6#32
private def w5m : BitVec 32 := 0xf14008df#32
private def w5n : BitVec 32 := 0xf10100df#32
private def w6 : BitVec 32 := 0x54000148#32
private def w7m : BitVec 32 := 0x92403084#32
private def w7n : BitVec 32 := 0x92401484#32
private def w8 : BitVec 32 := 0x9102e005#32
private def w9 : BitVec 32 := 0x8b0414a5#32
private def w10 : BitVec 32 := 0xa94044b0#32
private def w11 : BitVec 32 := 0xa9004450#32
private def w12 : BitVec 32 := 0xa94144b0#32
private def w13 : BitVec 32 := 0xa9014450#32
private def w14 : BitVec 32 := 0xd2800000#32
private def w15 : BitVec 32 := 0xd65f03c0#32
private def w16 : BitVec 32 := 0xd2800040#32
private def w17 : BitVec 32 := 0xd65f03c0#32

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
private def i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x30#64)
private def i2 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 5#5) .LSL 0
private def i3 : Arm64.Instr := .bCond .CS 0x34#64
private def i4 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 6#5) (.gpr 5#5) (.gpr 4#5) .LSL 0
private def i5m : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 6#5) 0x002#12 true
private def i5n : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 6#5) 0x040#12 false
private def i6 : Arm64.Instr := .bCond .HI 0x28#64
private def i7m : Arm64.Instr := .logicalImm .W64 .AND (.gpr 4#5) (.gpr 4#5) 0x1fff#64
private def i7n : Arm64.Instr := .logicalImm .W64 .AND (.gpr 4#5) (.gpr 4#5) 0x3f#64
private def i8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 0#5) 0x0b8#12 false
private def i9 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 4#5) .LSL 5
private def i10 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 5#5) 0#64)
private def i11 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0#64)
private def i12 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 5#5) 0x10#64)
private def i13 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0x10#64)
private def i14 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i15 : Arm64.Instr := .ret (.gpr 30#5)
private def i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 2#16 0
private def i17 : Arm64.Instr := .ret (.gpr 30#5)

private def i5 (p : Preset) : Arm64.Instr := match p with | .mainnet => i5m | .minimal => i5n
private def i7 (p : Preset) : Arm64.Instr := match p with | .mainnet => i7m | .minimal => i7n

private theorem dec0 : Arm64.decode w0 = some i0 := by decide
private theorem dec1 : Arm64.decode w1 = some i1 := by decide
private theorem dec2 : Arm64.decode w2 = some i2 := by decide
private theorem dec3 : Arm64.decode w3 = some i3 := by decide
private theorem dec4 : Arm64.decode w4 = some i4 := by decide
private theorem dec5m : Arm64.decode w5m = some i5m := by decide
private theorem dec5n : Arm64.decode w5n = some i5n := by decide
private theorem dec6 : Arm64.decode w6 = some i6 := by decide
private theorem dec7m : Arm64.decode w7m = some i7m := by decide
private theorem dec7n : Arm64.decode w7n = some i7n := by decide
private theorem dec8 : Arm64.decode w8 = some i8 := by decide
private theorem dec9 : Arm64.decode w9 = some i9 := by decide
private theorem dec10 : Arm64.decode w10 = some i10 := by decide
private theorem dec11 : Arm64.decode w11 = some i11 := by decide
private theorem dec12 : Arm64.decode w12 = some i12 := by decide
private theorem dec13 : Arm64.decode w13 = some i13 := by decide
private theorem dec14 : Arm64.decode w14 = some i14 := by decide
private theorem dec15 : Arm64.decode w15 = some i15 := by decide
private theorem dec16 : Arm64.decode w16 = some i16 := by decide
private theorem dec17 : Arm64.decode w17 = some i17 := by decide

private theorem dec5 (p : Preset) :
    Arm64.decode ((presetWords p)[5]'(by cases p <;> decide)) = some (i5 p) := by
  cases p
  · exact dec5m
  · exact dec5n

private theorem dec7 (p : Preset) :
    Arm64.decode ((presetWords p)[7]'(by cases p <;> decide)) = some (i7 p) := by
  cases p
  · exact dec7m
  · exact dec7n

private theorem presetWords_size (p : Preset) : (presetWords p).size = 18 := by
  cases p <;> decide

private theorem presetWord_common (p : Preset) (k : Nat) (hk : k < 18) :
    (presetWords p)[k]'(by rw [presetWords_size]; exact hk) =
      match k with
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
      | 4 => w4 | 5 => (presetWords p)[5]'(by cases p <;> decide)
      | 6 => w6 | 7 => (presetWords p)[7]'(by cases p <;> decide)
      | 8 => w8 | 9 => w9 | 10 => w10 | 11 => w11 | 12 => w12 | 13 => w13
      | 14 => w14 | 15 => w15 | 16 => w16 | _ => w17 := by
  cases p <;> match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | n + 18 => omega

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) (p : Preset) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧
  e.textBytes = presetTextBytes p ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .arm64 m a)
        (spec.readable m a) (spec.writable m a) e m }

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

private theorem block_bounds (p : Preset) :
    beaconStateBlockRootsOffset + 32 * slotsPerHistoricalRoot p ≤ beaconStateMinBytes p ∧
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private theorem dwalk_last_eq (prog : Arm64.Program)
    (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (halive : (prog.evalInst i s).status = .Running)
    (hs' : s' = prog.evalInst i s) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'
  exact DWalk.last hrun hfetch hret halive

private theorem dwalk_flat_step_eq {prog mkEv}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem bv64_and_mask_mod (n k : Nat) (_hn : n < 2 ^ 64) (_hk : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow]

  by_cases hik : i < k
  · have htb : (2 ^ k - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
    simp [hik, htb]
  · have htb : (2 ^ k - 1).testBit i = false := by
      rw [Nat.testBit_two_pow_sub_one]; simp [hik]
    simp [hik, htb]

private theorem mask_mod_eq (x : Nat) (p : Preset) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& (match p with | .mainnet => 0x1fff#64 | .minimal => 0x3f#64)) =
      BitVec.ofNat 64 (x % slotsPerHistoricalRoot p) := by
  cases p
  · exact bv64_and_mask_mod x 13 hx (by decide)
  · exact bv64_and_mask_mod x 6 hx (by decide)

private theorem readLE_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) :
    ∀ (w off : Nat),
      (∀ j < w, byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j)) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_eq_of_bytes m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readLE, Nat.add_assoc, h0, ih]

private theorem read64_extractLsb_byte (mem : Arm64.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (mem.read64 (addr s)).extractLsb' (8 * j) 8 = mem.read8 (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [Arm64.Memory.read64, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega),
    ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append,
    BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append,
    BitVec.getLsbD_append, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y = (x + y, none) := by
  simp only [evalAddSub, Bool.false_eq_true, ite_false, addWithCarry64_false_res]



private theorem evalLogical_W64_AND (x y : BitVec 64) (ps : PState) :
    evalLogical .W64 .AND x y ps = (x &&& y, none) := rfl

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = (x - y).toNat
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]

private theorem evalAddSub_W64_SUB (x y : BitVec 64) :
    evalAddSub .W64 .SUB x y = (x - y, none) := by
  simp only [evalAddSub, ite_true, ite_false, Bool.false_eq_true, sub_carry64_res]

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by
      have h0 : (x - y).toNat = 0 := by rw [heq]; rfl
      rw [BitVec.toNat_sub] at h0
      apply BitVec.eq_of_toNat_eq
      have := x.isLt; have := y.isLt; omega)
    simp [h, beq_false_of_ne hne]

private theorem fetch_common (e : Env) (p : Preset) (mem : Arm64.Memory)
    (hProg : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hL : (Arm64.Program.ofWords e.base (presetWords p).toList).CodeLoaded mem)
    (k : Nat) (hk : k < 18)
    (w : BitVec 32) (inst : Arm64.Instr)
    (hw : (presetWords p)[k]'(by rw [presetWords_size]; exact hk) = w)
    (hdec : Arm64.decode w = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
  rw [hProg, fetch_word_at e.base (presetWords p) mem hL ⟨k, by rw [presetWords_size]; exact hk⟩]
  change Arm64.decode ((presetWords p)[k]'(by rw [presetWords_size]; exact hk)) = some inst
  rw [hw, hdec]

private theorem run_err_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (sErr : Arm64.State)
    (hRun : sErr.status = .Running)
    (hPc : sErr.pc = e.base + BitVec.ofNat 64 (4 * 16))
    (hSp : sErr.sp = e.state.sp)
    (hMem : sErr.mem = e.state.mem)
    (hX19_29 : ∀ k, 18 ≤ k → k ≤ 29 → sErr.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k)))
    (hX30 : sErr.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sErr f evs ∧
      evs.length = 2 ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.INVALID_BLOCK_ROOT_SLOT ∧
      Returned e f ∧
      f.mem = e.state.mem ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] := by
  rcases hImg with ⟨hProg, _hText, hMkEv, _hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  -- Step 16: movz x0, #2
  have f16 : e.prog.fetchMem sErr.mem sErr.pc = some i16 := by
    rw [hMem, hPc]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 16 (by decide) w16 i16
      (presetWord_common a.preset 16 (by decide)) dec16
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i16 sErr := ⟨_, rfl⟩
  have s1_eq : s1 = { sErr with
      regs := sErr.regs.write 0#5 2#64
      pc := e.base + BitVec.ofNat 64 (4 * 17) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i16, execMoveWide, BitVec.zeroExtend, BitVec.setWidth, Arm64.State.writeReg,
      Arm64.State.writeReg64, show (0#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, hPc]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  -- Step 17: ret x30
  have f17 : e.prog.fetchMem s1.mem s1.pc = some i17 := by
    rw [show s1.mem = e.state.mem by rw [s1_eq, hMem],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 17) by rw [s1_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 17 (by decide) w17 i17
      (presetWord_common a.preset 17 (by decide)) dec17
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i17 s1 := ⟨_, rfl⟩
  have s1_x30 : s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 0#5)]
    exact hX30
  have s2_eq : s2 = { s1 with pc := e.state.readReg64 (.gpr 30#5) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i17, s1_x30, Arm64.State.setPC]
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hRun
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  let ev16 := e.mkEvent i16 sErr
  let ev17 := e.mkEvent i17 s1
  have hwalk : DWalk e.prog e.mkEvent 0 sErr s2 [ev16, ev17] := by
    refine dwalk_flat_step_eq hRun f16 rfl rfl hs1 ?_
    exact dwalk_last_eq e.prog e.mkEvent hs1_run f17 rfl (by rw [← hs2]; exact hs2_run) hs2
  have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq, hSp]
  have hev16 : ev16 = ⟨sErr.pc, e.state.sp, [], none⟩ := by
    simp [ev16, hMkEv, mkEv, dataAccesses, i16, hSp]
  have hev17 : ev17 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev17, hMkEv, mkEv, dataAccesses, i17, hs1_sp]
  refine ⟨[ev16, ev17], s2, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s2_eq, s1_eq]
    change (sErr.regs.write 0#5 2#64).read 0#5 = _
    rw [regFile_read_write_same]; rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s2_eq]; rfl
    · rw [s2_eq, hs1_sp]
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hmo := hX19_29 k (by omega) hk2
      dsimp only [argReg, Arm64.State.readReg64] at hmo ⊢
      simp only [beq_iff_eq, hk31, ite_false] at hmo ⊢
      rw [s2_eq, s1_eq, regFile_read_write_ne _ _ hk0]
      exact hmo
    · have hmo := hX19_29 18 (by omega) (by omega)
      dsimp only [argReg, Arm64.State.readReg64] at hmo ⊢
      simp only [beq_iff_eq, show (18#5 : BitVec 5) ≠ 31#5 by decide, ite_false] at hmo ⊢
      rw [s2_eq, s1_eq, regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 0#5)]
      exact hmo
  · rw [s2_eq, s1_eq, hMem]
  · intro ev hev
    rw [hev16, hev17] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp
  · simp [dataBytes, hev16, hev17]
  · simp [dataBytes, hev16, hev17]
  · rw [hev16, hev17]
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rfl

private theorem run_ok_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s7 : Arm64.State)
    (h7Run : s7.status = .Running)
    (h7Pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7))
    (h7Sp : s7.sp = e.state.sp)
    (h7Mem : s7.mem = e.state.mem)
    (h7X0 : s7.readReg64 (.gpr 0#5) = addr a.state)
    (h7X2 : s7.readReg64 (.gpr 2#5) = addr a.out)
    (h7X4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.slot))
    (h7X19_29 : ∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k)))
    (h7X30 : s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    let idx := u64At m a.slot % slotsPerHistoricalRoot a.preset
    let src := a.state + beaconStateBlockRootsOffset + 32 * idx
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 s7 f evs ∧
      evs.length = 9 ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsBytes (fun p => f.mem.read8 p) a.out (blockRootBytes m a) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      dataBytes e false evs =
        ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      calls e evs = [] := by
  have hEntCopy := hEnt
  obtain ⟨_, hSFits, _, _, _, hOFits, _, _⟩ := hEnt
  obtain ⟨hProg, hText, hMkEv, _hOff⟩ := hImg
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  let idx := u64At m a.slot % slotsPerHistoricalRoot a.preset
  have hidx_lt : idx < slotsPerHistoricalRoot a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  let src := a.state + beaconStateBlockRootsOffset + 32 * idx
  have hbb := (block_bounds a.preset).1
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have hmul : 32 * idx + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : idx + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt
      omega
    show a.state + beaconStateBlockRootsOffset + 32 * idx + 32 ≤ a.state + beaconStateMinBytes a.preset
    omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hSFits ⊢; omega
  have hsrc_fit0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit8 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit16 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit24 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit8 : Fits (a.out + 8) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit16 : Fits (a.out + 16) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit24 : Fits (a.out + 24) 8 := by unfold Fits at hOFits ⊢; omega
  have hSrcRead : ∀ k (hk : k < 32), spec.readable m a (addr (src + k)) := fun k hk => by
    apply Or.inl
    have hlt : src + k < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    show a.state ≤ a.state + beaconStateBlockRootsOffset + 32 * idx + k ∧
      a.state + beaconStateBlockRootsOffset + 32 * idx + k < a.state + beaconStateMinBytes a.preset
    omega
  have hOutWrite : ∀ k (hk : k < 32), spec.writable m a (addr (a.out + k)) := fun k hk => by
    have hlt : a.out + k < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp only [spec, GetBlockRootAtSlot.spec, writable, Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have hCanR_src0 : e.state.mem.canRead (addr src) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr src) fun j hj => by
      rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]
      exact hAdm.readPerm _ (hSrcRead j (by omega))
  have hCanR_src8 : e.state.mem.canRead (addr (src + 8)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (src + 8)) fun j hj => by
      rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]
      exact hAdm.readPerm _ (hSrcRead (8 + j) (by omega))
  have hCanR_src16 : e.state.mem.canRead (addr (src + 16)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (src + 16)) fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
      exact hAdm.readPerm _ (hSrcRead (16 + j) (by omega))
  have hCanR_src24 : e.state.mem.canRead (addr (src + 24)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (src + 24)) fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
      exact hAdm.readPerm _ (hSrcRead (24 + j) (by omega))
  have hCanW_out0 : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => by
      rw [addr_add_nat a.out j (by unfold Fits at hOFits; omega)]
      exact (hAdm.writePerm _ (hOutWrite j (by omega))).2
  have hCanW_out8 : e.state.mem.canWrite (addr (a.out + 8)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (a.out + 8)) fun j hj => by
      rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega), show a.out + 8 + j = a.out + (8 + j) by omega]
      exact (hAdm.writePerm _ (hOutWrite (8 + j) (by omega))).2
  have hCanW_out16 : e.state.mem.canWrite (addr (a.out + 16)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (a.out + 16)) fun j hj => by
      rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega), show a.out + 16 + j = a.out + (16 + j) by omega]
      exact (hAdm.writePerm _ (hOutWrite (16 + j) (by omega))).2
  have hCanW_out24 : e.state.mem.canWrite (addr (a.out + 24)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (a.out + 24)) fun j hj => by
      rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega), show a.out + 24 + j = a.out + (24 + j) by omega]
      exact (hAdm.writePerm _ (hOutWrite (24 + j) (by omega))).2
  have hNotImgW : ∀ (base_w : Nat) (hw_sub : ∀ p, Within base_w 8 p → spec.writable m a p) (i : Nat),
      i < (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length →
      ¬Within base_w 8 ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base + BitVec.ofNat 64 i) := by
    intro base_w hw_sub i hi hw
    apply hAdm.dataApart _ (hw_sub _ hw)
    change Within e.base.toNat e.textBytes _
    have hlen : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length = 72 := by
      rw [ofWords_code_length]; cases a.preset <;> decide
    unfold Arm64.Program.CodeLoaded at hLoaded
    obtain ⟨_, hfit, _⟩ := hLoaded
    have hb : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).base = e.base := rfl
    rw [hb] at hfit ⊢
    have hlt : e.base.toNat + i < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
    refine ⟨by rw [hnat]; omega, ?_⟩
    rw [hnat, hText]; change e.base.toNat + i < e.base.toNat + 72; rw [← hlen]; omega

  -- Step 7: and x4, x4, #(N-1)
  have f7 : e.prog.fetchMem s7.mem s7.pc = some (i7 a.preset) := by
    rw [h7Mem, h7Pc, hProg, fetch_word_at e.base (presetWords a.preset) e.state.mem hLoaded ⟨7, by rw [presetWords_size]; decide⟩]
    exact dec7 a.preset
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst (i7 a.preset) s7 := ⟨_, rfl⟩
  have hAnd : (BitVec.ofNat 64 (u64At m a.slot) &&&
      (match a.preset with | .mainnet => 0x1fff#64 | .minimal => 0x3f#64)) =
      BitVec.ofNat 64 idx := mask_mod_eq (u64At m a.slot) a.preset (u64At_lt m a.slot)
  have s8_eq : s8 = { s7 with
      regs := s7.regs.write 4#5 (BitVec.ofNat 64 idx)
      pc := e.base + BitVec.ofNat 64 (4 * 8) } := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i7]
    cases hp : a.preset
    · have hAndM : BitVec.ofNat 64 (u64At m a.slot) &&& 0x1fff#64 = BitVec.ofNat 64 idx := by
        simpa [hp] using hAnd
      simp only [i7m, Arm64.execLogicalImm, Arm64.State.readReg, h7X4, evalLogical_W64_AND,
        hAndM, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (4#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, h7Pc]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · have hAndN : BitVec.ofNat 64 (u64At m a.slot) &&& 0x3f#64 = BitVec.ofNat 64 idx := by
        simpa [hp] using hAnd
      simp only [i7n, Arm64.execLogicalImm, Arm64.State.readReg, h7X4, evalLogical_W64_AND,
        hAndN, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (4#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, h7Pc]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]

  -- Step 8: add x5, x0, #0xb8
  have f8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [show s8.mem = e.state.mem by rw [s8_eq, h7Mem],
      show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 8 (by decide) w8 i8
      (presetWord_common a.preset 8 (by decide)) dec8
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have s8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s8_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]
    exact h7X0
  have hSum8 : addr a.state + 0xb8#64 = addr (a.state + beaconStateBlockRootsOffset) :=
    addr_add_nat a.state beaconStateBlockRootsOffset (by unfold Fits at hSFits; omega)
  have s9_eq : s9 = { s8 with
      regs := s8.regs.write 5#5 (addr (a.state + beaconStateBlockRootsOffset))
      pc := e.base + BitVec.ofNat 64 (4 * 9) } := by
    rw [hs9]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i8]
    simp only [Arm64.execAddSubImm, Arm64.State.readReg, s8_x0, Bool.false_eq_true, ite_false,
      show BitVec.zeroExtend 64 0x0b8#12 = 0xb8#64 from by decide,
      evalAddSub_W64_ADD, hSum8, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (5#5 == 31#5) = false from rfl, Arm64.State.advancePC,
      show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

  -- Step 9: add x5, x5, x4, lsl #5
  have f9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [show s9.mem = e.state.mem by rw [s9_eq, s8_eq, h7Mem],
      show s9.pc = e.base + BitVec.ofNat 64 (4 * 9) by rw [s9_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 9 (by decide) w9 i9
      (presetWord_common a.preset 9 (by decide)) dec9
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have s9_x5 : s9.readReg64 (.gpr 5#5) = addr (a.state + beaconStateBlockRootsOffset) := by
    rw [s9_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 5#5 _
  have s9_x4 : s9.readReg64 (.gpr 4#5) = BitVec.ofNat 64 idx := by
    rw [s9_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s8_eq]
    exact regFile_read_write_same _ 4#5 _
  have hShift5 : BitVec.ofNat 64 idx <<< 5 = BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    have hidx64 : idx < 2 ^ 64 := Nat.lt_trans hidx_lt (by cases a.preset <;> decide)
    have hmul64 : 32 * idx < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul64]
    rw [show (2 ^ 5 : Nat) = 32 by decide, Nat.mul_comm, Nat.mod_eq_of_lt hmul64]
  have hSum9 : addr (a.state + beaconStateBlockRootsOffset) + BitVec.ofNat 64 (32 * idx) = addr src :=
    addr_add_nat (a.state + beaconStateBlockRootsOffset) (32 * idx) (by unfold Fits at hsrc_fit; omega)
  have s10_eq : s10 = { s9 with
      regs := s9.regs.write 5#5 (addr src)
      pc := e.base + BitVec.ofNat 64 (4 * 10) } := by
    rw [hs10]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i9, execAddSubShift, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64,
      show 5 % 64 = 5 from rfl, evalAddSub_W64_ADD, s9_x5, s9_x4, hShift5, hSum9,
      Arm64.State.writeReg, Arm64.State.writeReg64,
      show (5#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s9.pc = e.base + BitVec.ofNat 64 (4 * 9) by rw [s9_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

  -- Step 10: ldp x16, x17, [x5]
  let v0 := e.state.mem.read64 (addr src)
  let v1 := e.state.mem.read64 (addr (src + 8))
  let v2 := e.state.mem.read64 (addr (src + 16))
  let v3 := e.state.mem.read64 (addr (src + 24))
  have f10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [show s10.mem = e.state.mem by rw [s10_eq, s9_eq, s8_eq, h7Mem],
      show s10.pc = e.base + BitVec.ofNat 64 (4 * 10) by rw [s10_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 10 (by decide) w10 i10
      (presetWord_common a.preset 10 (by decide)) dec10
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have s10_x5 : s10.readReg64 (.gpr 5#5) = addr src := by
    rw [s10_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 5#5 _
  have s10_mem : s10.mem = e.state.mem := by rw [s10_eq, s9_eq, s8_eq, h7Mem]
  have hAddSrc8 : addr src + 8#64 = addr (src + 8) := addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
  have s11_eq : s11 = { s10 with
      regs := (s10.regs.write 16#5 v0).write 17#5 v1
      pc := e.base + BitVec.ofNat 64 (4 * 11) } := by
    rw [hs11]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i10, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s10_x5, BitVec.add_zero, MemWidth.bytes, s10_mem, hAddSrc8,
      hCanR_src0, hCanR_src8, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      show (16#5 == 31#5) = false from rfl, show (17#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s10.pc = e.base + BitVec.ofNat 64 (4 * 10) by rw [s10_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

  -- Step 11: stp x16, x17, [x2]
  have f11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [show s11.mem = e.state.mem by rw [s11_eq, s10_mem],
      show s11.pc = e.base + BitVec.ofNat 64 (4 * 11) by rw [s11_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 11 (by decide) w11 i11
      (presetWord_common a.preset 11 (by decide)) dec11
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have s11_x2 : s11.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s11_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5),
      s10_eq, regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5),
      s9_eq, regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5),
      s8_eq, regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]
    exact h7X2
  have s11_x16 : s11.readReg64 (.gpr 16#5) = v0 := by
    rw [s11_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
    exact regFile_read_write_same _ 16#5 _
  have s11_x17 : s11.readReg64 (.gpr 17#5) = v1 := by
    rw [s11_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (17#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 17#5 _
  have s11_mem : s11.mem = e.state.mem := by rw [s11_eq, s10_mem]
  have hAddOut8 : addr a.out + 8#64 = addr (a.out + 8) := addr_add_nat a.out 8 (by unfold Fits at hOFits; omega)
  let mem1 := (e.state.mem.write64 (addr a.out) v0).write64 (addr (a.out + 8)) v1
  have s12_eq : s12 = { s11 with
      mem := mem1
      pc := e.base + BitVec.ofNat 64 (4 * 12) } := by
    rw [hs12]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i11, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s11_x2, BitVec.add_zero, MemWidth.bytes, s11_mem, hAddOut8,
      hCanW_out0, hCanW_out8, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      s11_x16, s11_x17, Arm64.Memory.writeSized,
      Arm64.State.setMem, Arm64.State.advancePC,
      show s11.pc = e.base + BitVec.ofNat 64 (4 * 11) by rw [s11_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hLoaded1 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem1 := by
    unfold Arm64.Program.CodeLoaded at hLoaded ⊢
    obtain ⟨hal, hfit, hcells⟩ := hLoaded
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hnot0 := hNotImgW a.out (fun p hp => by show Within a.out 32 p; change Within a.out 8 p at hp; unfold Within at hp ⊢; omega) i hi
    have hnot8 := hNotImgW (a.out + 8) (fun p hp => by show Within a.out 32 p; change Within (a.out + 8) 8 p at hp; unfold Within at hp ⊢; omega) i hi
    dsimp only [mem1]
    exact ⟨by
        rw [read8_write64_outside _ (a.out + 8) hOutFit8 v1 _ hnot8,
          read8_write64_outside _ a.out hOutFit0 v0 _ hnot0]
        exact (hcells i hi).1,
      by rw [perm_write64, perm_write64]; exact (hcells i hi).2.1,
      isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2)⟩

  -- Step 12: ldp x16, x17, [x5, #0x10]
  have f12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [show s12.mem = mem1 by rw [s12_eq],
      show s12.pc = e.base + BitVec.ofNat 64 (4 * 12) by rw [s12_eq]]
    exact fetch_common e a.preset mem1 hProg hLoaded1 12 (by decide) w12 i12
      (presetWord_common a.preset 12 (by decide)) dec12
  obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have s12_x5 : s12.readReg64 (.gpr 5#5) = addr src := by
    rw [s12_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [s11_eq, regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 16#5)]
    exact s10_x5
  have hAddSrc16 : addr src + 0x10#64 = addr (src + 16) := addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
  have hAddSrc24 : addr (src + 16) + 8#64 = addr (src + 24) := addr_add_nat (src + 16) 8 (by unfold Fits at hsrc_fit; omega)
  have hApartSrc16 : ∀ j < 16, ¬Within a.out 32 (addr (src + 16 + j)) := fun j hj hw => by
    have hlt : src + 16 + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    have hwS : Within a.state (beaconStateMinBytes a.preset) (addr (src + 16 + j)) := by
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      show a.state ≤ a.state + beaconStateBlockRootsOffset + 32 * idx + 16 + j ∧
        a.state + beaconStateBlockRootsOffset + 32 * idx + 16 + j < a.state + beaconStateMinBytes a.preset
      omega
    rcases hEntCopy.2.2.2.2.2.2.1 with hdisj | hdisj <;> unfold Within at hw hwS <;> omega
  have hmem1_src : ∀ k (_hk16 : 16 ≤ k) (_hk32 : k < 32), mem1.read8 (addr (src + k)) = e.state.mem.read8 (addr (src + k)) := by
    intro k hk16 hk32
    have hnotW : ¬Within a.out 32 (addr (src + k)) := by
      have := hApartSrc16 (k - 16) (by omega)
      rwa [show src + 16 + (k - 16) = src + k by omega] at this
    have hnot0 : ¬Within a.out 8 (addr (src + k)) := fun h => hnotW (by unfold Within at h ⊢; omega)
    have hnot8 : ¬Within (a.out + 8) 8 (addr (src + k)) := fun h => hnotW (by unfold Within at h ⊢; omega)
    dsimp only [mem1]
    rw [read8_write64_outside _ (a.out + 8) hOutFit8 v1 _ hnot8,
      read8_write64_outside _ a.out hOutFit0 v0 _ hnot0]
  have hmem1_read64_16 : mem1.read64 (addr (src + 16)) = v2 := by
    dsimp only [v2, Arm64.Memory.read64]
    have ha : ∀ j < 8, addr (src + 16) + BitVec.ofNat 64 j = addr (src + (16 + j)) := fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega), hmem1_src 16 (by omega) (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega), hmem1_src 17 (by omega) (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega), hmem1_src 18 (by omega) (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega), hmem1_src 19 (by omega) (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega), hmem1_src 20 (by omega) (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega), hmem1_src 21 (by omega) (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega), hmem1_src 22 (by omega) (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega), hmem1_src 23 (by omega) (by omega)]
  have hmem1_read64_24 : mem1.read64 (addr (src + 24)) = v3 := by
    dsimp only [v3, Arm64.Memory.read64]
    have ha : ∀ j < 8, addr (src + 24) + BitVec.ofNat 64 j = addr (src + (24 + j)) := fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega), hmem1_src 24 (by omega) (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega), hmem1_src 25 (by omega) (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega), hmem1_src 26 (by omega) (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega), hmem1_src 27 (by omega) (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega), hmem1_src 28 (by omega) (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega), hmem1_src 29 (by omega) (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega), hmem1_src 30 (by omega) (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega), hmem1_src 31 (by omega) (by omega)]
  have hCanR_s12_16 : mem1.canRead (addr (src + 16)) 8 = true := by
    refine canRead8_of_canRead1 mem1 (addr (src + 16)) fun j hj => ?_
    have hp_r : spec.readable m a (addr (src + 16) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
      exact hSrcRead (16 + j) (by omega)
    have hj1 := hAdm.readPerm _ hp_r
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hj1 ⊢
    dsimp only [mem1]
    rw [perm_write64, perm_write64, isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hj1.2)]
    exact ⟨hj1.1, rfl⟩
  have hCanR_s12_24 : mem1.canRead (addr (src + 24)) 8 = true := by
    refine canRead8_of_canRead1 mem1 (addr (src + 24)) fun j hj => ?_
    have hp_r : spec.readable m a (addr (src + 24) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
      exact hSrcRead (24 + j) (by omega)
    have hj1 := hAdm.readPerm _ hp_r
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hj1 ⊢
    dsimp only [mem1]
    rw [perm_write64, perm_write64, isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hj1.2)]
    exact ⟨hj1.1, rfl⟩
  have s13_eq : s13 = { s12 with
      regs := (s12.regs.write 16#5 v2).write 17#5 v3
      pc := e.base + BitVec.ofNat 64 (4 * 13) } := by
    rw [hs13]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i12, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s12_x5, hAddSrc16, hAddSrc24, MemWidth.bytes,
      show s12.mem = mem1 by rw [s12_eq], hCanR_s12_16, hCanR_s12_24,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      show (16#5 == 31#5) = false from rfl, show (17#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, hmem1_read64_16, hmem1_read64_24,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s12.pc = e.base + BitVec.ofNat 64 (4 * 12) by rw [s12_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

  -- Step 13: stp x16, x17, [x2, #0x10]
  have f13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [show s13.mem = mem1 by rw [s13_eq, s12_eq],
      show s13.pc = e.base + BitVec.ofNat 64 (4 * 13) by rw [s13_eq]]
    exact fetch_common e a.preset mem1 hProg hLoaded1 13 (by decide) w13 i13
      (presetWord_common a.preset 13 (by decide)) dec13
  obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have s13_x2 : s13.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s13_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s12_eq]
    exact s11_x2
  have s13_x16 : s13.readReg64 (.gpr 16#5) = v2 := by
    rw [s13_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
    exact regFile_read_write_same _ 16#5 _
  have s13_x17 : s13.readReg64 (.gpr 17#5) = v3 := by
    rw [s13_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (17#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 17#5 _
  have hAddOut16 : addr a.out + 0x10#64 = addr (a.out + 16) := addr_add_nat a.out 16 (by unfold Fits at hOFits; omega)
  have hAddOut24 : addr (a.out + 16) + 8#64 = addr (a.out + 24) := addr_add_nat (a.out + 16) 8 (by unfold Fits at hOFits; omega)
  have hCanW_s13_16 : mem1.canWrite (addr (a.out + 16)) 8 = true := by
    simpa only [mem1, Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64] using hCanW_out16
  have hCanW_s13_24 : mem1.canWrite (addr (a.out + 24)) 8 = true := by
    simpa only [mem1, Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64] using hCanW_out24
  let mem2 := (mem1.write64 (addr (a.out + 16)) v2).write64 (addr (a.out + 24)) v3
  have s14_eq : s14 = { s13 with
      mem := mem2
      pc := e.base + BitVec.ofNat 64 (4 * 14) } := by
    rw [hs14]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i13, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s13_x2, hAddOut16, hAddOut24, MemWidth.bytes,
      show s13.mem = mem1 by rw [s13_eq, s12_eq], hCanW_s13_16, hCanW_s13_24,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      s13_x16, s13_x17, Arm64.Memory.writeSized,
      Arm64.State.setMem, Arm64.State.advancePC,
      show s13.pc = e.base + BitVec.ofNat 64 (4 * 13) by rw [s13_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hLoaded2 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem2 := by
    unfold Arm64.Program.CodeLoaded at hLoaded1 ⊢
    obtain ⟨hal, hfit, hcells⟩ := hLoaded1
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hnot16 := hNotImgW (a.out + 16) (fun p hp => by show Within a.out 32 p; change Within (a.out + 16) 8 p at hp; unfold Within at hp ⊢; omega) i hi
    have hnot24 := hNotImgW (a.out + 24) (fun p hp => by show Within a.out 32 p; change Within (a.out + 24) 8 p at hp; unfold Within at hp ⊢; omega) i hi
    dsimp only [mem2]
    exact ⟨by
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          read8_write64_outside _ (a.out + 16) hOutFit16 v2 _ hnot16]
        exact (hcells i hi).1,
      by rw [perm_write64, perm_write64]; exact (hcells i hi).2.1,
      isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2)⟩

  -- Step 14: movz x0, #0
  have f14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
    rw [show s14.mem = mem2 by rw [s14_eq],
      show s14.pc = e.base + BitVec.ofNat 64 (4 * 14) by rw [s14_eq]]
    exact fetch_common e a.preset mem2 hProg hLoaded2 14 (by decide) w14 i14
      (presetWord_common a.preset 14 (by decide)) dec14
  obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
  have s15_eq : s15 = { s14 with
      regs := s14.regs.write 0#5 0#64
      pc := e.base + BitVec.ofNat 64 (4 * 15) } := by
    rw [hs15]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i14, execMoveWide, BitVec.zeroExtend, BitVec.setWidth, Arm64.State.writeReg,
      Arm64.State.writeReg64, show (0#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s14.pc = e.base + BitVec.ofNat 64 (4 * 14) by rw [s14_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Step 15: ret x30
  have f15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [show s15.mem = mem2 by rw [s15_eq, s14_eq],
      show s15.pc = e.base + BitVec.ofNat 64 (4 * 15) by rw [s15_eq]]
    exact fetch_common e a.preset mem2 hProg hLoaded2 15 (by decide) w15 i15
      (presetWord_common a.preset 15 (by decide)) dec15
  obtain ⟨s16, hs16⟩ : ∃ s16, s16 = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have s15_x30 : s15.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s15_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 0#5), s14_eq, s13_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s12_eq, s11_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s10_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 5#5), s9_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 5#5), s8_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 4#5)]
    exact h7X30
  have s16_eq : s16 = { s15 with pc := e.state.readReg64 (.gpr 30#5) } := by
    rw [hs16]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i15, s15_x30, Arm64.State.setPC]

  have hs8_run : s8.status = .Running := by rw [s8_eq]; exact h7Run
  have hs9_run : s9.status = .Running := by rw [s9_eq]; exact hs8_run
  have hs10_run : s10.status = .Running := by rw [s10_eq]; exact hs9_run
  have hs11_run : s11.status = .Running := by rw [s11_eq]; exact hs10_run
  have hs12_run : s12.status = .Running := by rw [s12_eq]; exact hs11_run
  have hs13_run : s13.status = .Running := by rw [s13_eq]; exact hs12_run
  have hs14_run : s14.status = .Running := by rw [s14_eq]; exact hs13_run
  have hs15_run : s15.status = .Running := by rw [s15_eq]; exact hs14_run
  have hs16_run : s16.status = .Running := by rw [s16_eq]; exact hs15_run
  let ev7 := e.mkEvent (i7 a.preset) s7
  let ev8 := e.mkEvent i8 s8
  let ev9 := e.mkEvent i9 s9
  let ev10 := e.mkEvent i10 s10
  let ev11 := e.mkEvent i11 s11
  let ev12 := e.mkEvent i12 s12
  let ev13 := e.mkEvent i13 s13
  let ev14 := e.mkEvent i14 s14
  let ev15 := e.mkEvent i15 s15
  have hwalk : DWalk e.prog e.mkEvent 0 s7 s16 [ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15] := by
    have hr7 : isReturn (i7 a.preset) = false := by cases a.preset <;> rfl
    have hc7 : isCall (i7 a.preset) = false := by cases a.preset <;> rfl
    refine dwalk_flat_step_eq h7Run f7 hr7 hc7 hs8 ?_
    refine dwalk_flat_step_eq hs8_run f8 rfl rfl hs9 ?_
    refine dwalk_flat_step_eq hs9_run f9 rfl rfl hs10 ?_
    refine dwalk_flat_step_eq hs10_run f10 rfl rfl hs11 ?_
    refine dwalk_flat_step_eq hs11_run f11 rfl rfl hs12 ?_
    refine dwalk_flat_step_eq hs12_run f12 rfl rfl hs13 ?_
    refine dwalk_flat_step_eq hs13_run f13 rfl rfl hs14 ?_
    refine dwalk_flat_step_eq hs14_run f14 rfl rfl hs15 ?_
    exact dwalk_last_eq e.prog e.mkEvent hs15_run f15 rfl (by rw [← hs16]; exact hs16_run) hs16
  have hs8_sp : s8.sp = e.state.sp := by rw [s8_eq, h7Sp]
  have hs9_sp : s9.sp = e.state.sp := by rw [s9_eq, hs8_sp]
  have hs10_sp : s10.sp = e.state.sp := by rw [s10_eq, hs9_sp]
  have hs11_sp : s11.sp = e.state.sp := by rw [s11_eq, hs10_sp]
  have hs12_sp : s12.sp = e.state.sp := by rw [s12_eq, hs11_sp]
  have hs13_sp : s13.sp = e.state.sp := by rw [s13_eq, hs12_sp]
  have hs14_sp : s14.sp = e.state.sp := by rw [s14_eq, hs13_sp]
  have hs15_sp : s15.sp = e.state.sp := by rw [s15_eq, hs14_sp]
  have hev7 : ev7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
    cases hp : a.preset <;> simp [ev7, hMkEv, mkEv, dataAccesses, i7, i7m, i7n, h7Sp, hp]
  have hev8 : ev8 = ⟨s8.pc, e.state.sp, [], none⟩ := by simp [ev8, hMkEv, mkEv, dataAccesses, i8, hs8_sp]
  have hev9 : ev9 = ⟨s9.pc, e.state.sp, [], none⟩ := by simp [ev9, hMkEv, mkEv, dataAccesses, i9, hs9_sp]
  have hev10 : ev10 = ⟨s10.pc, e.state.sp, [⟨false, addr src, 8⟩, ⟨false, addr (src + 8), 8⟩], none⟩ := by
    simp [ev10, hMkEv, mkEv, dataAccesses, i10, evalAddrMode, s10_x5, hAddSrc8, hs10_sp]
  have hev11 : ev11 = ⟨s11.pc, e.state.sp, [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩], none⟩ := by
    simp [ev11, hMkEv, mkEv, dataAccesses, i11, evalAddrMode, s11_x2, hAddOut8, hs11_sp]
  have hev12 : ev12 = ⟨s12.pc, e.state.sp, [⟨false, addr (src + 16), 8⟩, ⟨false, addr (src + 24), 8⟩], none⟩ := by
    simp [ev12, hMkEv, mkEv, dataAccesses, i12, evalAddrMode, s12_x5, hAddSrc16, hAddSrc24, hs12_sp]
  have hev13 : ev13 = ⟨s13.pc, e.state.sp, [⟨true, addr (a.out + 16), 8⟩, ⟨true, addr (a.out + 24), 8⟩], none⟩ := by
    simp [ev13, hMkEv, mkEv, dataAccesses, i13, evalAddrMode, s13_x2, hAddOut16, hAddOut24, hs13_sp]
  have hev14 : ev14 = ⟨s14.pc, e.state.sp, [], none⟩ := by simp [ev14, hMkEv, mkEv, dataAccesses, i14, hs14_sp]
  have hev15 : ev15 = ⟨s15.pc, e.state.sp, [], none⟩ := by simp [ev15, hMkEv, mkEv, dataAccesses, i15, hs15_sp]
  refine ⟨[ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15], s16, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s16_eq, s15_eq]
    change (s14.regs.write 0#5 0#64).read 0#5 = _
    exact regFile_read_write_same _ 0#5 0#64
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s16_eq]; rfl
    · rw [s16_eq, hs15_sp]
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk5 : BitVec.ofNat 5 k ≠ 5#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk16 : BitVec.ofNat 5 k ≠ 16#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk17 : BitVec.ofNat 5 k ≠ 17#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s16_eq, s15_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk0, s14_eq, s13_eq,
        regFile_read_write_ne _ _ hk17, regFile_read_write_ne _ _ hk16, s12_eq, s11_eq,
        regFile_read_write_ne _ _ hk17, regFile_read_write_ne _ _ hk16, s10_eq,
        regFile_read_write_ne _ _ hk5, s9_eq, regFile_read_write_ne _ _ hk5, s8_eq,
        regFile_read_write_ne _ _ hk4]
      have hmo := h7X19_29 k (by omega) hk2
      dsimp only [Arm64.State.readReg64] at hmo
      simp only [beq_iff_eq, hk31, ite_false] at hmo
      exact hmo
    · have hmo := h7X19_29 18 (by omega) (by omega)
      dsimp only [argReg, Arm64.State.readReg64] at hmo ⊢
      simp only [beq_iff_eq, show (18#5 : BitVec 5) ≠ 31#5 by decide, ite_false] at hmo ⊢
      rw [s16_eq, s15_eq, regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 0#5),
        s14_eq, s13_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 17#5),
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 16#5), s12_eq, s11_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 17#5),
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 16#5), s10_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 5#5), s9_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 5#5), s8_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 4#5)]
      exact hmo
  · intro p hnw
    have hnot0 : ¬Within a.out 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    have hnot8 : ¬Within (a.out + 8) 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    have hnot16 : ¬Within (a.out + 16) 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    have hnot24 : ¬Within (a.out + 24) 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    rw [s16_eq, s15_eq, s14_eq]
    dsimp only [mem2, mem1]
    rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 p hnot24,
      read8_write64_outside _ (a.out + 16) hOutFit16 v2 p hnot16,
      read8_write64_outside _ (a.out + 8) hOutFit8 v1 p hnot8,
      read8_write64_outside _ a.out hOutFit0 v0 p hnot0,
      hAdm.memory p]
  · intro i
    have hi32 : i.val < 32 := Nat.lt_of_lt_of_eq i.isLt (blockRootBytes_size m a)
    rw [blockRootBytes_get_fin m a i]
    have hmem_s16 : s16.mem = mem2 := by rw [s16_eq, s15_eq, s14_eq]
    rw [hmem_s16]
    have hbyte_mem2 : mem2.read8 (addr (a.out + i.val)) = e.state.mem.read8 (addr (src + i.val)) := by
      rcases (by omega : i.val < 8 ∨ (8 ≤ i.val ∧ i.val < 16) ∨ (16 ≤ i.val ∧ i.val < 24) ∨ 24 ≤ i.val) with
        h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · have hnot24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hnot16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hnot8 : ¬Within (a.out + 8) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        dsimp only [mem2, mem1]
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          read8_write64_outside _ (a.out + 16) hOutFit16 v2 _ hnot16,
          read8_write64_outside _ (a.out + 8) hOutFit8 v1 _ hnot8,
          read8_write64_byte _ a.out hOutFit0 v0 i.val h]
        exact read64_extractLsb_byte e.state.mem src hsrc_fit0 i.val h
      · have hnot24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hnot16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have heq : a.out + i.val = (a.out + 8) + (i.val - 8) := by omega
        have heqs : src + i.val = (src + 8) + (i.val - 8) := by omega
        dsimp only [mem2, mem1]
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          read8_write64_outside _ (a.out + 16) hOutFit16 v2 _ hnot16,
          heq, read8_write64_byte _ (a.out + 8) hOutFit8 v1 (i.val - 8) (by omega), heqs]
        exact read64_extractLsb_byte e.state.mem (src + 8) hsrc_fit8 (i.val - 8) (by omega)
      · have hnot24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have heq : a.out + i.val = (a.out + 16) + (i.val - 16) := by omega
        have heqs : src + i.val = (src + 16) + (i.val - 16) := by omega
        dsimp only [mem2]
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          heq, read8_write64_byte _ (a.out + 16) hOutFit16 v2 (i.val - 16) (by omega), heqs]
        exact read64_extractLsb_byte e.state.mem (src + 16) hsrc_fit16 (i.val - 16) (by omega)
      · have heq : a.out + i.val = (a.out + 24) + (i.val - 24) := by omega
        have heqs : src + i.val = (src + 24) + (i.val - 24) := by omega
        dsimp only [mem2]
        rw [heq, read8_write64_byte _ (a.out + 24) hOutFit24 v3 (i.val - 24) (by omega), heqs]
        exact read64_extractLsb_byte e.state.mem (src + 24) hsrc_fit24 (i.val - 24) (by omega)
    rw [byteAt, hbyte_mem2, hAdm.memory]
    rfl
  · intro ev hev
    rw [hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15]
    simp [dataBytes, DataAccess.addresses, List.filter_append]
    dsimp only [src, idx]; unfold pubFilter; rfl
  · rw [hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15]
    simp [dataBytes, DataAccess.addresses, List.filter_append]; rfl
  · rw [hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15]
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem branch3_reads_perm (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hSlFits : Fits a.slot 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (_hbb : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes a.preset)
    (_hSFits : Fits a.state (beaconStateMinBytes a.preset))
    (s0 : Nat) (hs0_ge : a.state ≤ s0) (hs0_bound : s0 + 32 ≤ a.state + beaconStateMinBytes a.preset)
    (hs0_fit : Fits s0 32)
    (reads : List Lantern.Reference.Address)
    (hReads : reads =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
       ((List.range 8).map (fun j => addr s0 + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (s0 + 8) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (s0 + 16) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (s0 + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) :
    ∀ p ∈ reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
  have hSrcWithin : ∀ k < 32, Within a.state (beaconStateMinBytes a.preset) (addr (s0 + k)) := by
    intro k hk
    have hlt' : s0 + k < 2 ^ 64 := by unfold Fits at hs0_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
    omega
  intro p hp
  rw [hReads] at hp
  simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)), _⟩
  · exact Or.inl (Or.inr (by simpa using addr_within_sub hSlFits (off := 0) (by omega) hj))
  · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.state + beaconStateSlotOffset) j (by unfold Fits at hStateSlotFit; omega)]
      have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl (Or.inl hw)
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat s0 j (by unfold Fits at hs0_fit; omega)]
      exact hSrcWithin j (by omega)))
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat (s0 + 8) j (by unfold Fits at hs0_fit; omega), show s0 + 8 + j = s0 + (8 + j) by omega]
      exact hSrcWithin (8 + j) (by omega)))
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat (s0 + 16) j (by unfold Fits at hs0_fit; omega), show s0 + 16 + j = s0 + (16 + j) by omega]
      exact hSrcWithin (16 + j) (by omega)))
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat (s0 + 24) j (by unfold Fits at hs0_fit; omega), show s0 + 24 + j = s0 + (24 + j) by omega]
      exact hSrcWithin (24 + j) (by omega)))

private theorem branch3_writes_perm (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hOFits : Fits a.out 32)
    (writes : List Lantern.Reference.Address)
    (hWrites : writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)) :
    ∀ p ∈ writes, spec.writable m a p ∨ spec.resourceFootprint m a p := by
  intro p hp
  rw [hWrites] at hp
  simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
  · have hw : Within a.out 32 (addr a.out + BitVec.ofNat 64 j) := by
      simpa using addr_within_sub hOFits (off := 0) (by omega) hj
    exact Or.inl hw
  · have hw : Within a.out 32 (addr (a.out + 8) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega)]
      have hlt' : a.out + 8 + j < 2 ^ 64 := by unfold Fits at hOFits; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl hw
  · have hw : Within a.out 32 (addr (a.out + 16) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega)]
      have hlt' : a.out + 16 + j < 2 ^ 64 := by unfold Fits at hOFits; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl hw
  · have hw : Within a.out 32 (addr (a.out + 24) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega)]
      have hlt' : a.out + 24 + j < 2 ^ 64 := by unfold Fits at hOFits; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl hw

private theorem eval_err_branch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgCopy : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (_hSFits : Fits a.state (beaconStateMinBytes a.preset))
    (hbb : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes a.preset)
    (hSlFits : Fits a.slot 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (hout : ¬inWindow m a)
    (sErr : Arm64.State)
    (sErr_run : sErr.status = .Running)
    (sErr_pc : sErr.pc = e.base + BitVec.ofNat 64 (4 * 16))
    (sErr_sp : sErr.sp = e.state.sp)
    (sErr_mem : sErr.mem = e.state.mem)
    (sErr_x19_29 : ∀ k, 18 ≤ k → k ≤ 29 → sErr.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k)))
    (sErr_x30 : sErr.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5))
    (pfx : List Event)
    (hWalkErr : ∀ f tail, DWalk e.prog e.mkEvent 0 sErr f tail → DWalk e.prog e.mkEvent 0 e.state f (pfx ++ tail))
    (hpfxSp : ∀ ev ∈ pfx, (e.state.sp - ev.low).toNat ≤ spec.stackBound .arm64 m a)
    (hpfxR : dataBytes e false pfx =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hpfxW : dataBytes e true pfx = [])
    (hpfxC : calls e pfx = [])
    (nSteps : Nat)
    (hpfxLen : pfx.length + 2 = nSteps)
    (hBound : nSteps ≤ stepBound m a)
    (hReadsTgt : (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else
          (let src := a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
           (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) =
        ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hStepsTgt : (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 9
         else 16) = nSteps) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else
          (let src := a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
           (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) ∧
      (project e f evs).writes =
        (if inWindow m a then
          ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else []) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 9
         else 16) := by
  obtain ⟨tailEvs, f, hWalkTail, hTailLen, hRetX0, hRet, hMemEq, hTailSp, hTailR, hTailW, hTailC⟩ :=
    run_err_tail e m a hImgCopy hAdm sErr sErr_run sErr_pc sErr_sp sErr_mem sErr_x19_29 sErr_x30
  let evs := pfx ++ tailEvs
  have hWalk : DWalk e.prog e.mkEvent 0 e.state f evs := hWalkErr f tailEvs hWalkTail
  have hReads : (project e f evs).reads =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e false (pfx ++ tailEvs) = _
    rw [dataBytes_append, hTailR, List.append_nil, hpfxR]
  have hWrites : (project e f evs).writes = [] := by
    change dataBytes e true (pfx ++ tailEvs) = []
    rw [dataBytes_append, hTailW, List.append_nil, hpfxW]
  have hCalls : (project e f evs).calls = [] := by
    change calls e (pfx ++ tailEvs) = []
    rw [calls_append, hTailC, List.append_nil, hpfxC]
  have hSteps : (project e f evs).steps = nSteps := by
    change (pfx ++ tailEvs).length = nSteps
    rw [List.length_append, hTailLen, hpfxLen]
  have hStack : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
    apply stackUse_le_of_all
    intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hP | hT
    · exact hpfxSp ev hP
    · exact Nat.le_of_eq (hTailSp ev hT)
  have hResult : spec.result m a (project e f evs).status (project e f evs).after := by
    dsimp only [spec, GetBlockRootAtSlot.spec]
    rw [result_err_iff m a _ _ hout]
    refine ⟨by change (f.readReg64 (argReg 0)).toNat = Status.INVALID_BLOCK_ROOT_SLOT; rw [hRetX0]; rfl, ?_⟩
    intro i _
    change f.mem.read8 (addr (a.out + i)) = m (addr (a.out + i))
    rw [hMemEq]; exact hAdm.memory (addr (a.out + i))
  refine ⟨evs, f, hWalk, ?_, hRet, ?_, ?_, hCalls, rfl, ?_⟩
  · exact
      { result := hResult
        writes := fun p hp => by rw [hWrites] at hp; cases hp
        reads := fun p hp => by
          rw [hReads] at hp
          simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), _⟩
          · exact Or.inl (Or.inr (by simpa using addr_within_sub hSlFits (off := 0) (by omega) hj))
          · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) := by
              rw [addr_add_nat (a.state + beaconStateSlotOffset) j (by unfold Fits at hStateSlotFit; omega)]
              have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
              simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
            exact Or.inl (Or.inl hw)
        unchanged := fun p _ _ _ => by change f.mem.read8 p = m p; rw [hMemEq]; exact hAdm.memory p
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCalls] at hc; cases hc
        stack := hStack
        steps := by rw [hSteps]; exact hBound
        effects := rfl }
  · rw [hReads, hReadsTgt]
  · simp [hout, hWrites]
  · rw [hSteps, hStepsTgt]

private theorem eval_branch3 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEntCopy : spec.entry m a) (hImgCopy : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSFits : Fits a.state (beaconStateMinBytes a.preset))
    (hSlFits : Fits a.slot 8)
    (hOFits : Fits a.out 32)
    (hbb : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes a.preset)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))
    (hgt : ¬(slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot))
    (s7 : Arm64.State)
    (s7_run : s7.status = .Running)
    (s7_pc_eq : s7.pc = e.base + BitVec.ofNat 64 (4 * 7))
    (s7_sp : s7.sp = e.state.sp)
    (s7_mem : s7.mem = e.state.mem)
    (s7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state)
    (s7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out)
    (s7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.slot))
    (s7_x19_29 : ∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k)))
    (s7_x30 : s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5))
    (pfx : List Event)
    (hpfxLen : pfx.length = 7)
    (hWalk7 : ∀ f tail, DWalk e.prog e.mkEvent 0 s7 f tail → DWalk e.prog e.mkEvent 0 e.state f (pfx ++ tail))
    (hpfxSp : ∀ ev ∈ pfx, (e.state.sp - ev.low).toNat ≤ spec.stackBound .arm64 m a)
    (hpfxR : dataBytes e false pfx =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hpfxW : dataBytes e true pfx = [])
    (hpfxC : calls e pfx = []) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else
          (let src := a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
           (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) ∧
      (project e f evs).writes =
        (if inWindow m a then
          ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else []) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 9
         else 16) := by
  have hwin : inWindow m a := ⟨hlt, by omega⟩
  obtain ⟨tailEvs, f, hWalkTail, hTailLen, hRetX0, hRet, hUnchangedTail, hHoldsTail, hTailSp, hTailR, hTailW, hTailC⟩ :=
    run_ok_tail e m a hEntCopy hImgCopy hAdm s7 s7_run s7_pc_eq s7_sp s7_mem s7_x0 s7_x2 s7_x4 s7_x19_29 s7_x30
  let evs := pfx ++ tailEvs
  have hWalk : DWalk e.prog e.mkEvent 0 e.state f evs := hWalk7 f tailEvs hWalkTail
  have hReads : (project e f evs).reads =
      (let src := a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
       (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
       ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e) := by
    change dataBytes e false (pfx ++ tailEvs) = _
    rw [dataBytes_append, hTailR, hpfxR, ← List.filter_append]
  have hWrites : (project e f evs).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e true (pfx ++ tailEvs) = _
    rw [dataBytes_append, hTailW, hpfxW, List.nil_append]
  have hCalls : (project e f evs).calls = [] := by
    change calls e (pfx ++ tailEvs) = []
    rw [calls_append, hpfxC, hTailC]; rfl
  have hSteps : (project e f evs).steps = 16 := by
    change (pfx ++ tailEvs).length = 16
    rw [List.length_append, hpfxLen, hTailLen]
  have hStack : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
    apply stackUse_le_of_all
    intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hP | hT
    · exact hpfxSp ev hP
    · exact Nat.le_of_eq (hTailSp ev hT)
  have hResult : spec.result m a (project e f evs).status (project e f evs).after := by
    dsimp only [spec, GetBlockRootAtSlot.spec]
    rw [result_ok_iff m a _ _ hwin]
    exact ⟨by change (f.readReg64 (argReg 0)).toNat = Status.OK; rw [hRetX0]; rfl, hHoldsTail⟩
  let idx := u64At m a.slot % slotsPerHistoricalRoot a.preset
  have hidx_lt : idx < slotsPerHistoricalRoot a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  let src := a.state + beaconStateBlockRootsOffset + 32 * idx
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have := (block_bounds a.preset).1
    have hmul : 32 * idx + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : idx + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt; omega
    show a.state + beaconStateBlockRootsOffset + 32 * idx + 32 ≤ a.state + beaconStateMinBytes a.preset
    omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hSFits ⊢; omega
  have hsrc_ge : a.state ≤ src := by dsimp only [src]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hReadsPerm : ∀ p ∈ (project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p :=
    branch3_reads_perm e m a hSlFits hStateSlotFit hbb hSFits src hsrc_ge hsrc_bound hsrc_fit _ hReads
  have hWritesPerm : ∀ p ∈ (project e f evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p :=
    branch3_writes_perm e m a hOFits _ hWrites
  refine ⟨evs, f, hWalk, ?_, hRet, ?_, ?_, hCalls, rfl, ?_⟩
  · exact
      { result := hResult
        writes := hWritesPerm
        reads := hReadsPerm
        unchanged := fun p hnw _ _ => hUnchangedTail p hnw
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCalls] at hc; cases hc
        stack := hStack
        steps := by rw [hSteps]; dsimp only [stepBound]; decide
        effects := rfl }
  · rw [hReads]; simp only [hlt, not_true_eq_false, hgt, ↓reduceIte]
  · simp [hwin, hWrites]
  · rw [hSteps]; simp only [hlt, not_true_eq_false, hgt, ↓reduceIte]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a
        (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else
          (let src := a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
           (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) ∧
      (project e f evs).writes =
        (if inWindow m a then
          ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else []) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 9
         else 16) := by
  have hEntCopy := hEnt
  have hImgCopy := hImg
  rcases hEnt with ⟨_hSAl, hSFits, _hSlAl, hSlFits, _hOAl, hOFits, _hApartS, _hApartSl⟩
  rcases hImg with ⟨hProg, _hText, hMkEv, hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.slot := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have h := hAdm.argRegs 2 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hbb := (block_bounds a.preset).2
  have hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8 := by unfold Fits at hSFits ⊢; omega
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  have hSlotLt : slotVal < 2 ^ 64 := GetBlockRootAtSlot.u64At_lt m a.slot
  have hStateSlotLt : stateSlotVal < 2 ^ 64 := GetBlockRootAtSlot.u64At_lt m (a.state + beaconStateSlotOffset)
  have hCanR_slot : e.state.mem.canRead (addr a.slot) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.slot) fun j hj => by
      rw [addr_add_nat a.slot j (by unfold Fits at hSlFits; omega)]
      have hp : spec.readable m a (addr (a.slot + j)) := by
        apply Or.inr
        have hlt : a.slot + j < 2 ^ 64 := by unfold Fits at hSlFits; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      exact hAdm.readPerm _ hp
  have hCanR_sslot : e.state.mem.canRead (addr (a.state + beaconStateSlotOffset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + beaconStateSlotOffset)) fun j hj => by
      rw [addr_add_nat (a.state + beaconStateSlotOffset) j (by unfold Fits at hStateSlotFit; omega)]
      have hp : spec.readable m a (addr (a.state + beaconStateSlotOffset + j)) := by
        apply Or.inl
        have hlt : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      exact hAdm.readPerm _ hp
  have hSlot64 : e.state.mem.read64 (addr a.slot) = BitVec.ofNat 64 slotVal := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hAdm.memory a.slot, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSlotLt]
  have hStateSlot64 : e.state.mem.read64 (addr (a.state + beaconStateSlotOffset)) = BitVec.ofNat 64 stateSlotVal := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hAdm.memory (a.state + beaconStateSlotOffset), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hStateSlotLt]

  -- Step 0: ldr x4, [x1]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 0 (by decide) w0 i0
      (presetWord_common a.preset 0 (by decide)) dec0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.slot, none) := by
    simp only [evalAddrMode, hX1, BitVec.add_zero]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 4#5 (BitVec.ofNat 64 slotVal)
      pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanR_slot, Bool.not_true, Bool.false_eq_true, ite_false,
      show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hSlot64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl

  -- Step 1: ldr x5, [x0, #0x30]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [show s1.mem = e.state.mem by rw [s1_eq],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 1 (by decide) w1 i1
      (presetWord_common a.preset 1 (by decide)) dec1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]
    exact hX0
  have hAdd30 : addr a.state + 0x30#64 = addr (a.state + beaconStateSlotOffset) :=
    addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hStateSlotFit; omega)
  have hEa1 : evalAddrMode s1 (.Offset (.gpr 0#5) 0x30#64) = (addr (a.state + beaconStateSlotOffset), none) := by
    simp only [evalAddrMode, s1_x0, hAdd30]
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 5#5 (BitVec.ofNat 64 stateSlotVal)
      pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa1, MemWidth.bytes, show s1.mem = e.state.mem by rw [s1_eq],
      hCanR_sslot, Bool.not_true, Bool.false_eq_true, ite_false,
      show (5#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hStateSlot64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

  -- Step 2: cmp x4, x5
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq]]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 2 (by decide) w2 i2
      (presetWord_common a.preset 2 (by decide)) dec2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have s2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 slotVal := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s1_eq]
    exact regFile_read_write_same _ 4#5 _
  have s2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 stateSlotVal := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 5#5 _
  have s3_eq : s3 = ((s2.writeReg64 .xzr (AddWithCarry64 (BitVec.ofNat 64 slotVal) (~~~BitVec.ofNat 64 stateSlotVal) true).1).setPState
      (AddWithCarry64 (BitVec.ofNat 64 slotVal) (~~~BitVec.ofNat 64 stateSlotVal) true).2).advancePC := by
    rw [hs3]; unfold Arm64.Program.evalInst Arm64.execInstWithSvc i2 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg, s2_x4, s2_x5]
  have s3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [s3_eq]; simp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64,
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have s3_cs : ConditionHolds .CS s3.pstate = decide (stateSlotVal ≤ slotVal) := by
    rw [s3_eq]
    change (AddWithCarry64 (BitVec.ofNat 64 slotVal) (~~~BitVec.ofNat 64 stateSlotVal) true).2.c = _
    rw [sub_carry64_c, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hStateSlotLt]
  have s3_regs : ∀ k : BitVec 5, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
    intro k; rw [s3_eq]
    simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.readReg64]
  have s3_mem : s3.mem = e.state.mem := by rw [s3_eq, s2_eq, s1_eq]; rfl
  have s3_sp : s3.sp = e.state.sp := by rw [s3_eq, s2_eq, s1_eq]; rfl
  have s3_run : s3.status = .Running := by rw [s3_eq, s2_eq, s1_eq]; exact hAdm.running

  -- Step 3: b.hs +0x34 (target = 0x0c + 0x34 = 0x40 = 4 * 16)
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [s3_mem, s3_pc]
    exact fetch_common e a.preset e.state.mem hProg hLoaded 3 (by decide) w3 i3
      (presetWord_common a.preset 3 (by decide)) dec3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have s4_pc : s4.pc = (if ConditionHolds .CS s3.pstate then e.base + BitVec.ofNat 64 (4 * 16)
      else e.base + BitVec.ofNat 64 (4 * 4)) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3]
    split
    · simp only [Arm64.State.setPC, s3_pc, BitVec.add_assoc]; rfl
    · simp only [Arm64.State.advancePC, s3_pc, BitVec.add_assoc]; rfl
  have s4_mem : s4.mem = e.state.mem := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3]; split <;> exact s3_mem
  have s4_sp : s4.sp = e.state.sp := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3]; split <;> exact s3_sp
  have s4_run : s4.status = .Running := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3]; split <;> exact s3_run
  have s4_regs : ∀ k : BitVec 5, s4.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
    intro k; rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3]
    split <;> exact s3_regs k
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  let ev0 := e.mkEvent i0 e.state
  let ev1 := e.mkEvent i1 s1
  let ev2 := e.mkEvent i2 s2
  let ev3 := e.mkEvent i3 s3
  have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
  have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
  have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr a.slot, 8⟩], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, i0, hEa0]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, i1, hEa1, hs1_sp]
  have hev2 : ev2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    simp [ev2, hMkEv, mkEv, dataAccesses, i2, hs2_sp]
  have hev3 : ev3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
    simp [ev3, hMkEv, mkEv, dataAccesses, i3, s3_sp]
  have hPreReads : dataBytes e false [ev0, ev1, ev2, ev3] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    rw [hev0, hev1, hev2, hev3]
    simp [dataBytes, DataAccess.addresses, List.filter_append]
    unfold pubFilter; rfl
  have hPreWrites : dataBytes e true [ev0, ev1, ev2, ev3] = [] := by
    simp [dataBytes, hev0, hev1, hev2, hev3]
  have hPreCalls : calls e [ev0, ev1, ev2, ev3] = [] := by
    rw [hev0, hev1, hev2, hev3]
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> rfl
  have hPreSp : ∀ ev ∈ [ev0, ev1, ev2, ev3], (e.state.sp - ev.low).toNat = 0 := by
    intro ev hev
    rw [hev0, hev1, hev2, hev3] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> simp

  have s4_x19_29 : ∀ k, 18 ≤ k → k ≤ 29 → s4.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := by
    intro k hk1 hk2
    have hk4 : BitVec.ofNat 5 k ≠ 4#5 := fun h => by
      have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk5 : BitVec.ofNat 5 k ≠ 5#5 := fun h => by
      have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk31 : BitVec.ofNat 5 k ≠ 31#5 := fun h => by
      have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [s4_regs, s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    simp only [beq_iff_eq, hk31, ite_false]
    rw [regFile_read_write_ne _ _ hk5, s1_eq, regFile_read_write_ne _ _ hk4]
  have s4_x30 : s4.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s4_regs, s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 5#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 4#5)]

  by_cases hlt : slotVal < stateSlotVal
  · -- Branch 1 not taken (`slot < state.slot`)
    have hcs_f : ConditionHolds .CS s3.pstate = false := by rw [s3_cs]; exact decide_eq_false (by omega)
    have s4_pc_eq : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [s4_pc, hcs_f]; rfl

    -- Step 4: sub x6, x5, x4
    have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [s4_mem, s4_pc_eq]
      exact fetch_common e a.preset e.state.mem hProg hLoaded 4 (by decide) w4 i4
        (presetWord_common a.preset 4 (by decide)) dec4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have s4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 stateSlotVal := by rw [s4_regs, s2_x5]
    have s4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 slotVal := by rw [s4_regs, s2_x4]
    have hsub64 : BitVec.ofNat 64 stateSlotVal - BitVec.ofNat 64 slotVal =
        BitVec.ofNat 64 (stateSlotVal - slotVal) := by
      apply BitVec.eq_of_toNat_eq
      have hle : BitVec.ofNat 64 slotVal ≤ BitVec.ofNat 64 stateSlotVal := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hStateSlotLt]; omega
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hStateSlotLt,
        Nat.mod_eq_of_lt (by omega : stateSlotVal - slotVal < 2 ^ 64)]
    have s5_eq : s5 = { s4 with
        regs := s4.regs.write 6#5 (BitVec.ofNat 64 (stateSlotVal - slotVal))
        pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i4]
      simp only [Arm64.execAddSubShift, Arm64.State.readReg, s4_x5, s4_x4,
        shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
        evalAddSub_W64_SUB, hsub64, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (6#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, s4_pc_eq]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]

    -- Step 5: cmp x6, #N
    have f5 : e.prog.fetchMem s5.mem s5.pc = some (i5 a.preset) := by
      rw [show s5.mem = e.state.mem by rw [s5_eq, s4_mem],
        show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], hProg,
        fetch_word_at e.base (presetWords a.preset) e.state.mem hLoaded ⟨5, by rw [presetWords_size]; decide⟩]
      exact dec5 a.preset
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst (i5 a.preset) s5 := ⟨_, rfl⟩
    have s5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (stateSlotVal - slotVal) := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 6#5 _
    have hDiffLt : stateSlotVal - slotVal < 2 ^ 64 := by omega
    have hNLt : slotsPerHistoricalRoot a.preset < 2 ^ 64 := by cases a.preset <;> decide
    let immN : BitVec 64 := BitVec.ofNat 64 (slotsPerHistoricalRoot a.preset)
    have s6_eq : s6 = ((s5.writeReg64 .xzr (AddWithCarry64 (BitVec.ofNat 64 (stateSlotVal - slotVal)) (~~~immN) true).1).setPState
        (AddWithCarry64 (BitVec.ofNat 64 (stateSlotVal - slotVal)) (~~~immN) true).2).advancePC := by
      rw [hs6]; unfold Arm64.Program.evalInst Arm64.execInstWithSvc i5
      cases hp : a.preset
      · simp only [i5m, Arm64.execAddSubImm, Arm64.State.readReg, s5_x6,
          evalAddSub, ite_true, Arm64.State.writeReg]
        rw [show BitVec.zeroExtend 64 0x002#12 <<< 12 = immN from by simp [immN, hp]; decide]
      · simp only [i5n, Arm64.execAddSubImm, Arm64.State.readReg, s5_x6,
          evalAddSub, Bool.false_eq_true, ite_true, ite_false, Arm64.State.writeReg]
        rw [show BitVec.zeroExtend 64 0x040#12 = immN from by simp [immN, hp]; decide]
    have s6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [s6_eq]; simp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64,
        show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq]]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have s6_hi : ConditionHolds .HI s6.pstate = decide (slotsPerHistoricalRoot a.preset < stateSlotVal - slotVal) := by
      rw [s6_eq]
      change ((AddWithCarry64 (BitVec.ofNat 64 (stateSlotVal - slotVal)) (~~~immN) true).2.c &&
        !(AddWithCarry64 (BitVec.ofNat 64 (stateSlotVal - slotVal)) (~~~immN) true).2.z) = _
      rw [sub_carry64_c, sub_carry64_z]
      simp only [immN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDiffLt, Nat.mod_eq_of_lt hNLt]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · intro ⟨hle, hne⟩
        have hne' : stateSlotVal - slotVal ≠ slotsPerHistoricalRoot a.preset := fun heq => hne (by rw [heq])
        omega
      · intro hgt
        refine ⟨by omega, fun heq => ?_⟩
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDiffLt, Nat.mod_eq_of_lt hNLt] at this
        omega
    have s6_mem : s6.mem = e.state.mem := by rw [s6_eq, s5_eq, s4_mem]; rfl
    have s6_sp : s6.sp = e.state.sp := by rw [s6_eq, s5_eq, s4_sp]; rfl
    have s6_run : s6.status = .Running := by rw [s6_eq, s5_eq, s4_run]; rfl
    have s6_regs : ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := by
      intro k; rw [s6_eq]
      simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.readReg64]

    -- Step 6: b.hi +0x28 (target = 0x18 + 0x28 = 0x40 = 4 * 16)
    have f6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [s6_mem, s6_pc]
      exact fetch_common e a.preset e.state.mem hProg hLoaded 6 (by decide) w6 i6
        (presetWord_common a.preset 6 (by decide)) dec6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have s7_pc : s7.pc = (if ConditionHolds .HI s6.pstate then e.base + BitVec.ofNat 64 (4 * 16)
        else e.base + BitVec.ofNat 64 (4 * 7)) := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]
      split
      · simp only [Arm64.State.setPC, s6_pc, BitVec.add_assoc]; rfl
      · simp only [Arm64.State.advancePC, s6_pc, BitVec.add_assoc]; rfl
    have s7_mem : s7.mem = e.state.mem := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]; split <;> exact s6_mem
    have s7_sp : s7.sp = e.state.sp := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]; split <;> exact s6_sp
    have s7_run : s7.status = .Running := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]; split <;> exact s6_run
    have s7_regs : ∀ k : BitVec 5, s7.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := by
      intro k; rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]
      split <;> exact s6_regs k
    have s7_x19_29 : ∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := by
      intro k hk1 hk2
      have hk6 : BitVec.ofNat 5 k ≠ 6#5 := fun h => by
        have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := fun h => by
        have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s7_regs, s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk6]
      have hmo := s4_x19_29 k hk1 hk2
      dsimp only [Arm64.State.readReg64] at hmo
      simp only [beq_iff_eq, hk31, ite_false] at hmo
      exact hmo
    have s7_x30 : s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [s7_regs, s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 6#5)]
      exact s4_x30
    let ev4 := e.mkEvent i4 s4
    let ev5 := e.mkEvent (i5 a.preset) s5
    let ev6 := e.mkEvent i6 s6
    have hs5_sp : s5.sp = e.state.sp := by rw [s5_eq, s4_sp]
    have hev4 : ev4 = ⟨s4.pc, e.state.sp, [], none⟩ := by simp [ev4, hMkEv, mkEv, dataAccesses, i4, s4_sp]
    have hev5 : ev5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
      cases hp : a.preset <;> simp [ev5, hMkEv, mkEv, dataAccesses, i5, i5m, i5n, hs5_sp, hp]
    have hev6 : ev6 = ⟨s6.pc, e.state.sp, [], none⟩ := by simp [ev6, hMkEv, mkEv, dataAccesses, i6, s6_sp]
    have hMidSp : ∀ ev ∈ [ev4, ev5, ev6], (e.state.sp - ev.low).toNat = 0 := by
      intro ev hev; rw [hev4, hev5, hev6] at hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> simp
    have hMidR : dataBytes e false [ev4, ev5, ev6] = [] := by
      simp [dataBytes, hev4, hev5, hev6]
    have hMidW : dataBytes e true [ev4, ev5, ev6] = [] := by
      simp [dataBytes, hev4, hev5, hev6]
    have hMidC : calls e [ev4, ev5, ev6] = [] := by
      rw [hev4, hev5, hev6]
      apply calls_eq_nil_of_all
      intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> rfl

    by_cases hgt : slotsPerHistoricalRoot a.preset < stateSlotVal - slotVal
    · -- Branch 2 taken (`state.slot - slot > SLOTS_PER_HISTORICAL_ROOT`)
      have hout : ¬inWindow m a := by unfold inWindow; dsimp only [slotVal, stateSlotVal] at *; omega
      have hhi_t : ConditionHolds .HI s6.pstate = true := by rw [s6_hi]; exact decide_eq_true hgt
      have s7_pc_err : s7.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [s7_pc, hhi_t]; rfl
      let pfx : List Event := [ev0, ev1, ev2, ev3, ev4, ev5, ev6]
      have hWalk7 : ∀ f tail, DWalk e.prog e.mkEvent 0 s7 f tail → DWalk e.prog e.mkEvent 0 e.state f (pfx ++ tail) := by
        intro f tail hTail
        have hr5 : isReturn (i5 a.preset) = false := by cases a.preset <;> rfl
        have hc5 : isCall (i5 a.preset) = false := by cases a.preset <;> rfl
        refine dwalk_flat_step_eq hAdm.running f0 rfl rfl hs1 ?_
        refine dwalk_flat_step_eq hs1_run f1 rfl rfl hs2 ?_
        refine dwalk_flat_step_eq hs2_run f2 rfl rfl hs3 ?_
        refine dwalk_flat_step_eq s3_run f3 rfl rfl hs4 ?_
        refine dwalk_flat_step_eq s4_run f4 rfl rfl hs5 ?_
        refine dwalk_flat_step_eq (by rw [s5_eq]; exact s4_run) f5 hr5 hc5 hs6 ?_
        exact dwalk_flat_step_eq s6_run f6 rfl rfl hs7 hTail
      have hpfxSp : ∀ ev ∈ pfx, (e.state.sp - ev.low).toNat ≤ spec.stackBound .arm64 m a := by
        intro ev hev
        simp only [pfx, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_of_eq (hPreSp ev0 (by simp))
        · exact Nat.le_of_eq (hPreSp ev1 (by simp))
        · exact Nat.le_of_eq (hPreSp ev2 (by simp))
        · exact Nat.le_of_eq (hPreSp ev3 (by simp))
        · exact Nat.le_of_eq (hMidSp ev4 (by simp))
        · exact Nat.le_of_eq (hMidSp ev5 (by simp))
        · exact Nat.le_of_eq (hMidSp ev6 (by simp))
      have hpfxR : dataBytes e false pfx =
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false ([ev0, ev1, ev2, ev3] ++ [ev4, ev5, ev6]) = _
        rw [dataBytes_append, hPreReads, hMidR, List.append_nil]
      have hpfxW : dataBytes e true pfx = [] := by
        change dataBytes e true ([ev0, ev1, ev2, ev3] ++ [ev4, ev5, ev6]) = []
        rw [dataBytes_append, hPreWrites, hMidW]; rfl
      have hpfxC : calls e pfx = [] := by
        change calls e ([ev0, ev1, ev2, ev3] ++ [ev4, ev5, ev6]) = []
        rw [calls_append, hPreCalls, hMidC]; rfl
      have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
      have hgt' : slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot := hgt
      exact eval_err_branch e m a hImgCopy hAdm hSFits hbb hSlFits hStateSlotFit hout
        s7 s7_run s7_pc_err s7_sp s7_mem s7_x19_29 s7_x30
        pfx hWalk7 hpfxSp hpfxR hpfxW hpfxC 9 rfl (by dsimp only [stepBound]; decide)
        (by simp [hlt', hgt']) (by simp [hlt', hgt'])

    · -- Branch 3: OK path (`slot < state.slot ∧ state.slot - slot ≤ SLOTS_PER_HISTORICAL_ROOT`)
      have hhi_f : ConditionHolds .HI s6.pstate = false := by rw [s6_hi]; exact decide_eq_false hgt
      have s7_pc_eq : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [s7_pc, hhi_f]; rfl
      have s7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s7_regs, s5_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 6#5)]
        change s4.readReg64 (.gpr 0#5) = addr a.state
        rw [s4_regs, s2_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]
        exact s1_x0
      have s7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out := by
        rw [s7_regs, s5_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 6#5)]
        change s4.readReg64 (.gpr 2#5) = addr a.out
        rw [s4_regs, s2_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5), s1_eq,
          regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]
        exact hX2
      have s7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.slot) := by
        rw [s7_regs, s5_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5)]
        exact s4_x4
      let pfx : List Event := [ev0, ev1, ev2, ev3, ev4, ev5, ev6]
      have hWalk7 : ∀ f tail, DWalk e.prog e.mkEvent 0 s7 f tail → DWalk e.prog e.mkEvent 0 e.state f (pfx ++ tail) := by
        intro f tail hTail
        have hr5 : isReturn (i5 a.preset) = false := by cases a.preset <;> rfl
        have hc5 : isCall (i5 a.preset) = false := by cases a.preset <;> rfl
        refine dwalk_flat_step_eq hAdm.running f0 rfl rfl hs1 ?_
        refine dwalk_flat_step_eq hs1_run f1 rfl rfl hs2 ?_
        refine dwalk_flat_step_eq hs2_run f2 rfl rfl hs3 ?_
        refine dwalk_flat_step_eq s3_run f3 rfl rfl hs4 ?_
        refine dwalk_flat_step_eq s4_run f4 rfl rfl hs5 ?_
        refine dwalk_flat_step_eq (by rw [s5_eq]; exact s4_run) f5 hr5 hc5 hs6 ?_
        exact dwalk_flat_step_eq s6_run f6 rfl rfl hs7 hTail
      have hpfxSp : ∀ ev ∈ pfx, (e.state.sp - ev.low).toNat ≤ spec.stackBound .arm64 m a := by
        intro ev hev
        simp only [pfx, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_of_eq (hPreSp ev0 (by simp))
        · exact Nat.le_of_eq (hPreSp ev1 (by simp))
        · exact Nat.le_of_eq (hPreSp ev2 (by simp))
        · exact Nat.le_of_eq (hPreSp ev3 (by simp))
        · exact Nat.le_of_eq (hMidSp ev4 (by simp))
        · exact Nat.le_of_eq (hMidSp ev5 (by simp))
        · exact Nat.le_of_eq (hMidSp ev6 (by simp))
      have hpfxR : dataBytes e false pfx =
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false ([ev0, ev1, ev2, ev3] ++ [ev4, ev5, ev6]) = _
        rw [dataBytes_append, hPreReads, hMidR, List.append_nil]
      have hpfxW : dataBytes e true pfx = [] := by
        change dataBytes e true ([ev0, ev1, ev2, ev3] ++ [ev4, ev5, ev6]) = []
        rw [dataBytes_append, hPreWrites, hMidW]; rfl
      have hpfxC : calls e pfx = [] := by
        change calls e ([ev0, ev1, ev2, ev3] ++ [ev4, ev5, ev6]) = []
        rw [calls_append, hPreCalls, hMidC]; rfl
      exact eval_branch3 e m a hEntCopy hImgCopy hAdm hSFits hSlFits hOFits hbb hStateSlotFit
        hlt hgt s7 s7_run s7_pc_eq s7_sp s7_mem s7_x0 s7_x2 s7_x4 s7_x19_29 s7_x30
        pfx rfl hWalk7 hpfxSp hpfxR hpfxW hpfxC

  · -- Branch 1 taken (`slot >= state.slot`)
    have hout : ¬inWindow m a := by unfold inWindow; exact fun h => hlt h.1
    have hcs_t : ConditionHolds .CS s3.pstate = true := by rw [s3_cs]; exact decide_eq_true (by omega)
    have s4_pc_err : s4.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [s4_pc, hcs_t]; rfl
    let pfx : List Event := [ev0, ev1, ev2, ev3]
    have hWalk4 : ∀ f tail, DWalk e.prog e.mkEvent 0 s4 f tail → DWalk e.prog e.mkEvent 0 e.state f (pfx ++ tail) := by
      intro f tail hTail
      refine dwalk_flat_step_eq hAdm.running f0 rfl rfl hs1 ?_
      refine dwalk_flat_step_eq hs1_run f1 rfl rfl hs2 ?_
      refine dwalk_flat_step_eq hs2_run f2 rfl rfl hs3 ?_
      exact dwalk_flat_step_eq s3_run f3 rfl rfl hs4 hTail
    have hpfxSp : ∀ ev ∈ pfx, (e.state.sp - ev.low).toNat ≤ spec.stackBound .arm64 m a := by
      intro ev hev
      simp only [pfx, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · exact Nat.le_of_eq (hPreSp ev0 (by simp))
      · exact Nat.le_of_eq (hPreSp ev1 (by simp))
      · exact Nat.le_of_eq (hPreSp ev2 (by simp))
      · exact Nat.le_of_eq (hPreSp ev3 (by simp))
    have hlt' : ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) := hlt
    exact eval_err_branch e m a hImgCopy hAdm hSFits hbb hSlFits hStateSlotFit hout
      s4 s4_run s4_pc_err s4_sp s4_mem s4_x19_29 s4_x30
      pfx hWalk4 hpfxSp hPreReads hPreWrites hPreCalls 6 rfl (by dsimp only [stepBound]; decide)
      (by simp [hlt']) (by simp [hlt'])

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨himg, hadm⟩
  obtain ⟨evs, f, hwalk, hguar, hret, _⟩ := eval_fn e m a hent himg hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨himg1, hadm1⟩ ⟨himg2, hadm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨evs₁', f₁', hw₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ := eval_fn e₁ m₁ a hent1 himg1 hadm1
  obtain ⟨evs₂', f₂', hw₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ := eval_fn e₂ m₂ a hent2 himg2 hadm2
  rcases hex1 with ⟨evs₁, hw₁, hproj₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
  rw [hproj₁, hproj₂, hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂, heff₁, heff₂, hstp₁, hstp₂]
  have hpf := pubFilter_eq hpub
  have hslot : u64At m₁ a.slot = u64At m₂ a.slot := by
    have hns : ∀ j < 8, byteAt m₁ (a.slot + 0 + j) = byteAt m₂ (a.slot + 0 + j) := fun j hj => by
      have hp : spec.readable m₁ a (addr (a.slot + 0 + j)) := by
        apply Or.inr
        have hf : Fits a.slot 8 := hent1.2.2.2.1
        have hw := addr_within_sub hf (off := 0) (by omega) hj
        rwa [addr_add_nat (a.slot + 0) j (by unfold Fits at hf; omega)] at hw
      simp only [byteAt]
      exact congrArg UInt8.ofBitVec (hnonsec _ hp (fun hs => False.elim hs))
    have hle := readLE_eq_of_bytes m₁ m₂ a.slot 8 0 hns
    rw [Nat.add_zero] at hle
    dsimp only [u64At]
    rw [hle]
  have hsslot : u64At m₁ (a.state + beaconStateSlotOffset) = u64At m₂ (a.state + beaconStateSlotOffset) := by
    have hns : ∀ j < 8, byteAt m₁ (a.state + beaconStateSlotOffset + 0 + j) = byteAt m₂ (a.state + beaconStateSlotOffset + 0 + j) := fun j hj => by
      have hp : spec.readable m₁ a (addr (a.state + beaconStateSlotOffset + 0 + j)) := by
        apply Or.inl
        have hf : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
        have hbb := (block_bounds a.preset).2
        have hlt : a.state + beaconStateSlotOffset + 0 + j < 2 ^ 64 := by unfold Fits at hf; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      simp only [byteAt]
      exact congrArg UInt8.ofBitVec (hnonsec _ hp (fun hs => False.elim hs))
    have hle := readLE_eq_of_bytes m₁ m₂ (a.state + beaconStateSlotOffset) 8 0 hns
    rw [Nat.add_zero] at hle
    dsimp only [u64At]
    rw [hle]
  have hwinEq : inWindow m₁ a ↔ inWindow m₂ a := by
    simp only [inWindow, hslot, hsslot]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · rw [hpf, hslot, hsslot]
  · simp only [hwinEq, hpf]
  · rw [hslot, hsslot]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x180000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x300000#64
  let prog := Arm64.Program.ofWords base words1.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
           (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
           (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) then
          some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.slot)).write 2#5 (addr a.out))
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 72
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : prog.CodeLoaded codeMem :=
    mkCodeMem_codeLoaded base words1 (by decide) (by decide)
  have hLoaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : prog.code.length = 72 := by
      simpa [prog] using (ofWords_code_length base words1.toList).trans (by decide)
    have hi72 : i < 72 := by rw [hlen] at hi; exact hi
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x180000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x180008) ∨
        (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200020)) := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; rw [ite_eq_right hnotData]
    change mem.read8 _ = prog.code[i] ∧ mem.perm _ = some Perm.rx ∧ mem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide, by decide,
      by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      Or.inr (by unfold a beaconStateMinBytes; decide), Or.inr (by unfold a; decide)⟩
  · refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 72 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200020 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400048 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) := hp
          have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) :=
            hmem.elim Or.inl (fun h => Or.inr (Or.inl h))
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            simp only [mem, hcond, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200020 at hp
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_get_block_root_at_slot
