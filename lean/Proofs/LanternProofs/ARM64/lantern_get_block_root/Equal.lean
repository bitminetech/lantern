import LanternReference.ComputeStartSlotAtEpoch
import LanternReference.GetBlockRootAtSlot
import LanternReference.GetBlockRoot
import LanternModels.ARM64.lantern_compute_start_slot_at_epochImage
import LanternModels.ARM64.lantern_get_block_root_at_slotImage
import LanternModels.ARM64.lantern_get_block_rootImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_compute_start_slot_at_epoch.Equal
import LanternProofs.ARM64.lantern_get_block_root_at_slot.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_block_root` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_compute_start_slot_at_epoch.equal` and
`Lantern.ARM64.lantern_get_block_root_at_slot.equal` across the two `bl` call sites.
-/
namespace Lantern.Proofs.ARM64.lantern_get_block_root

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_block_root
open Lantern.Reference
open Lantern.Reference.GetBlockRoot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev c1Spec := Lantern.Reference.ComputeStartSlotAtEpoch.spec
abbrev c2Spec := Lantern.Reference.GetBlockRootAtSlot.spec

private abbrev c1Words (p : Preset) : Array (BitVec 32) :=
  Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.presetWords p

private abbrev c2Words (p : Preset) : Array (BitVec 32) :=
  Lantern.ARM64.lantern_get_block_root_at_slot.presetWords p

private theorem c1Words_size (p : Preset) : (c1Words p).size = 9 := by
  cases p <;> decide

private theorem c2Words_size (p : Preset) : (c2Words p).size = 18 := by
  cases p <;> decide

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let ov := (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0
  if ov then 14
  else
    let slotVal := (u64At m a.epoch) * (2 ^ ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset)
    let stSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let inWin := slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    if ¬(slotVal < stSlot) then 25
    else if inWin then 35
    else 28

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedArr (base c1Base c2Base : BitVec 64) : Array (BitVec 32) :=
  #[words0[0], words0[1], words0[2], words0[3], words0[4],
    blWord (callImm (base + 20#64) c1Base),
    words0[6], words0[7], words0[8],
    blWord (callImm (base + 36#64) c2Base),
    words0[10], words0[11]]

def linkedWords (base c1Base c2Base : BitVec 64) : List (BitVec 32) :=
  (linkedArr base c1Base c2Base).toList

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv ∧
  ∃ c1Base c2Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base) ∧
    CallReach (e.base + 20#64) c1Base ∧
    CallReach (e.base + 36#64) c2Base ∧
    e.calleeName c1Base = "lantern_compute_start_slot_at_epoch" ∧
    e.calleeName c2Base = "lantern_get_block_root_at_slot" ∧
    (Arm64.Program.ofWords c1Base (c1Words p).toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c2Base (c2Words p).toList).CodeLoaded e.state.mem ∧
    (∀ q, Within c1Base.toNat 36 q → ¬stack e q) ∧
    (∀ q, Within c2Base.toNat 72 q → ¬stack e q)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ## Caller Concrete Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 2#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0
private def i4 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 32#12 false
private def i6 : Arm64.Instr := .cbz .W64 true (.gpr 0#5) 16#64
private def i7 : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 2#5) (.Offset .sp 16#64)
private def i8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 32#12 false
private def i10 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def i11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide

/-! ## General ARM64 Helpers & Call Composition -/

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPState (s : Arm64.State) (ps : PState) (r : Arm64.Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setMem (s : Arm64.State) (mem : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem mem).readReg64 r = s.readReg64 r := rfl

private theorem writeReg64_sp_readReg64_gpr (s : Arm64.State) (v : BitVec 64) (r : BitVec 5) :
    (s.writeReg64 .sp v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem sp_sub40_eq (sp : BitVec 64) : sp - 40#64 = sp - 48#64 + 8#64 := by bv_omega

private theorem sp_sub48_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by bv_omega

private theorem sp_sub48_ne_sub40 (sp : BitVec 64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    sp - 48#64 + BitVec.ofNat 64 k ≠ sp - 40#64 + BitVec.ofNat 64 j := by bv_omega

private theorem sp_sub40_add_eq (sp : BitVec 64) (k : Nat) :
    sp - 40#64 + BitVec.ofNat 64 k = sp - 48#64 + BitVec.ofNat 64 (8 + k) := by bv_omega

private theorem sp_sub48_add48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega

private theorem sp_sub48_add16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega

private theorem sp_sub32_add8 (sp : BitVec 64) : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega

private theorem sp_sub48_add24 (sp : BitVec 64) : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega

private theorem sp_sub48_add_j_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) (j : Nat) (hj : j < 16) :
    (sp - 48#64 + BitVec.ofNat 64 j).toNat = sp.toNat - 48 + j := by bv_omega

private theorem sp_sub32_add_k_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) (k : Nat) (hk : k < 8) :
    (sp - 32#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 32 + k := by bv_omega

private theorem sp_sub24_add_k_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) (k : Nat) (hk : k < 8) :
    (sp - 24#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 24 + k := by bv_omega

private theorem sp_sub40_add_j_eq (sp : BitVec 64) (j : Nat) :
    sp - 40#64 + BitVec.ofNat 64 j = sp - 48#64 + BitVec.ofNat 64 (8 + j) := by bv_omega

private theorem sp_sub32_add_j_eq (sp : BitVec 64) (j : Nat) :
    sp - 32#64 + BitVec.ofNat 64 j = sp - 48#64 + BitVec.ofNat 64 (16 + j) := by bv_omega

private theorem sp_sub24_add_j_eq (sp : BitVec 64) (j : Nat) :
    sp - 24#64 + BitVec.ofNat 64 j = sp - 48#64 + BitVec.ofNat 64 (24 + j) := by bv_omega

private theorem sp_sub48_add_j_ne_sub32_k (sp : BitVec 64) (j k : Nat) (hj : j < 16) (hk : k < 8) :
    sp - 48#64 + BitVec.ofNat 64 j ≠ sp - 32#64 + BitVec.ofNat 64 k := by bv_omega

private theorem sp_sub48_add_j_ne_sub24_k (sp : BitVec 64) (j k : Nat) (hj : j < 16) (hk : k < 8) :
    sp - 48#64 + BitVec.ofNat 64 j ≠ sp - 24#64 + BitVec.ofNat 64 k := by bv_omega

private theorem sp_sub32_add_k_ne_sub24_j (sp : BitVec 64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    sp - 32#64 + BitVec.ofNat 64 k ≠ sp - 24#64 + BitVec.ofNat 64 j := by bv_omega

private theorem sp_sub48_add32_eq_sub16 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega

private theorem sp_sub48_add_32k_eq_sub16 (sp : BitVec 64) (k : Nat) :
    sp - 48#64 + BitVec.ofNat 64 (32 + k) = sp - 16#64 + BitVec.ofNat 64 k := by bv_omega

private theorem sp_add_neg48 (sp : BitVec 64) : sp + (-48#64 : BitVec 64) = sp - 48#64 := by bv_omega

private theorem add_24_16_eq (b : BitVec 64) : b + 24#64 + 16#64 = b + 40#64 := by bv_omega

private theorem add_24_4_eq (b : BitVec 64) : b + 24#64 + 4#64 = b + 28#64 := by bv_omega

private theorem add_28_4_eq (b : BitVec 64) : b + 28#64 + 4#64 = b + 32#64 := by bv_omega

private theorem add_32_4_eq (b : BitVec 64) : b + 32#64 + 4#64 = b + 36#64 := by bv_omega

private theorem add_36_4_eq (b : BitVec 64) : b + 36#64 + 4#64 = b + 40#64 := by bv_omega

private theorem add_56_4_eq (b : BitVec 64) : b + 56#64 + 4#64 = b + 60#64 := by bv_omega

private theorem callReach_add {pc target : BitVec 64} (h : CallReach pc target) :
    pc + ((callImm pc target).signExtend 64 <<< 2) = target := by
  rw [h]; bv_omega

private theorem sp_sub16_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) :
    (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega

private theorem add_40_4_eq (b : BitVec 64) : b + 40#64 + 4#64 = b + 44#64 := by bv_omega

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y = (x + y, none) := by
  simp only [evalAddSub, Bool.false_eq_true, ↓reduceIte, addWithCarry64_false_res]

private theorem eq_addr_add_of_within {b n : Nat} (hb : Fits b n) {q : BitVec 64} (hw : Within b n q) :
    q = addr b + BitVec.ofNat 64 (q.toNat - b) := by
  apply BitVec.eq_of_toNat_eq
  unfold Fits at hb; unfold Within at hw
  have hlt1 : b < 2 ^ 64 := by omega
  have hlt2 : q.toNat - b < 2 ^ 64 := by omega
  have hlt3 : b + (q.toNat - b) < 2 ^ 64 := by omega
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
  omega

private theorem and_1fff_eq_mod (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& 0x1fff#64 = BitVec.ofNat 64 (x % 8192) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (0x1fff#64 : BitVec 64).toNat = 2 ^ 13 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem and_3f_eq_mod (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& 0x3f#64 = BitVec.ofNat 64 (x % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (0x3f#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem blWord_top (imm : BitVec 26) :
    blWord imm &&& 0xfc000000#32 = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

private theorem blWord_mask_ne (imm : BitVec 26) (mask val : BitVec 32)
    (h : ((0x94000000#32 &&& (mask &&& 0xfc000000#32)) == (val &&& (mask &&& 0xfc000000#32))) = false) :
    (blWord imm &&& mask == val) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (mask &&& 0xfc000000#32)) (beq_iff_eq.mp heq)
  have h2 : (blWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
      (blWord imm &&& 0xfc000000#32) &&& (mask &&& 0xfc000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [h2, blWord_top] at h1
  exact Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr h1))

private theorem decode_blWord (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (blWord imm).getLsbD 31 = true := by
    simp only [blWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
  have htop : (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (blWord_top imm)
    have h2 : (blWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = blWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1; exact h1.trans (by decide)
  have h6 := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (blWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
    rw [h6] at this; exact Bool.false_ne_true this
  unfold decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem dwalk_compose_call_rel {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    (hmk_acc : ∀ i s, (mk2 i s).accesses = (mk1 i s).accesses)
    (hmk_low : ∀ i s, (mk2 i s).low = (mk1 i s).low)
    (hmk_tgt : ∀ i s, (mk1 i s).target = none → (mk2 i s).target = none)
    {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mk1 d s t evs →
      (∀ ev ∈ evs, ev.target = none) →
      DWalk (Arm64.Program.ofWords base2 w2) mk2 (k - 1) t f_final evs_after →
      ∃ evs',
        DWalk (Arm64.Program.ofWords base2 w2) mk2 (d + k) s f_final (evs' ++ evs_after) ∧
        evs'.length = evs.length ∧
        evs'.flatMap Event.accesses = evs.flatMap Event.accesses ∧
        (∀ ev ∈ evs', ev.target = none) ∧
        evs'.map Event.low = evs.map Event.low
  | _, s, _, _, k, hk, .last (i := inst) hrun hfetch hisret _, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    refine ⟨[mk2 inst s], ?_, rfl, ?_, ?_, ?_⟩
    · dsimp only [List.singleton_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_ret (0 + k) hisret, heval]
      simpa [Nat.zero_add] using hafter
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk_acc]
    · intro ev hev; simp only [List.mem_singleton] at hev; subst hev
      exact hmk_tgt _ _ (htgt _ (List.mem_singleton_self _))
    · simp only [List.map_cons, List.map_nil, hmk_low]
  | d, s, t, _, k, hk, .step (i := inst) hrun hfetch hinner hrest, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    have htgt_rest : ∀ ev : Event, ev ∈ _ → ev.target = none := fun ev hev => htgt ev (List.mem_cons_of_mem _ hev)
    obtain ⟨evs', hw', hlen', hacc', htgt', hlow'⟩ :=
      dwalk_compose_call_rel hmk_acc hmk_low hmk_tgt hk hrest htgt_rest hafter
    refine ⟨mk2 inst s :: evs', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [List.cons_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_shift _ d k hinner, heval]
      exact hw'
    · simp only [List.length_cons, hlen']
    · simp only [List.flatMap_cons, hmk_acc, hacc']
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact hmk_tgt _ _ (htgt _ List.mem_cons_self)
      · exact htgt' ev hev'
    · simp only [List.map_cons, hmk_low, hlow']

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  dsimp only [Within, addr, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem canRead_of_pointwise (mem : Arm64.Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ j < n, mem.canRead (a + BitVec.ofNat 64 j) 1 = true) :
    mem.canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, BitVec.add_zero, Bool.and_eq_true] at h0
    have htail : mem.canRead (a + 1#64) n = true := by
      apply ih
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      rw [hadd]
      exact hj'
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at htail
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true]
    exact ⟨⟨h0.1, htail.1⟩, ⟨h0.2, htail.2⟩⟩

private theorem canWrite_of_pointwise (mem : Arm64.Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ j < n, mem.canWrite (a + BitVec.ofNat 64 j) 1 = true) :
    mem.canWrite a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, BitVec.add_zero,
      Bool.and_eq_true] at h0
    have htail : mem.canWrite (a + 1#64) n = true := by
      apply ih
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      rw [hadd]
      exact hj'
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true] at htail ⊢
    exact ⟨h0, htail⟩

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) (h : m1.canRead a n = true) :
    m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(hall _ _ _).trans h.1, hallL a n h.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  simp [Arm64.Memory.canWrite, hall]

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (h : prog.CodeLoaded m1)
    (hr : ∀ (i : Nat), i < prog.code.length →
      m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hpt := h.2.2 i hi
  exact ⟨(hr i hi).trans hpt.1, (hp _).trans hpt.2.1, hl _ hpt.2.2⟩

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (h : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  have hb : ∀ (j : Nat), j < 8 → p ≠ a + BitVec.ofNat 64 j := h
  simp only [Arm64.Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ (hb 7 (by omega)), read8_write8_ne _ _ (hb 6 (by omega)),
    read8_write8_ne _ _ (hb 5 (by omega)), read8_write8_ne _ _ (hb 4 (by omega)),
    read8_write8_ne _ _ (hb 3 (by omega)), read8_write8_ne _ _ (hb 2 (by omega)),
    read8_write8_ne _ _ (hb 1 (by omega)), read8_write8_ne _ _ (by simpa using hb 0 (by omega))]

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  have hi64 : i < 64 := by omega
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi64]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb : ∀ (j : Nat), j < 8 →
      (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    intro j hj
    have hneq : ∀ k : Nat, k < 8 → k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
      intro k hk hne heq
      have hsub : BitVec.ofNat 64 j = BitVec.ofNat 64 k := by
        rw [← BitVec.add_sub_cancel (BitVec.ofNat 64 j) a, BitVec.add_comm (BitVec.ofNat 64 j) a, heq,
          BitVec.add_comm a (BitVec.ofNat 64 k), BitVec.add_sub_cancel]
      have hnat := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnat
      exact hne hnat.symm
    simp only [Arm64.Memory.write64, BitVec.add_zero]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [BitVec.add_zero,
        read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 2 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_eq]
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] using hb 0 (by omega)
  have h1 : (m.write64 a v).read8 (a + 1#64) = v.extractLsb' 8 8 := by
    simpa [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl] using hb 1 (by omega)
  have h2 : (m.write64 a v).read8 (a + 2#64) = v.extractLsb' 16 8 := by
    simpa [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl] using hb 2 (by omega)
  have h3 : (m.write64 a v).read8 (a + 3#64) = v.extractLsb' 24 8 := by
    simpa [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl] using hb 3 (by omega)
  have h4 : (m.write64 a v).read8 (a + 4#64) = v.extractLsb' 32 8 := by
    simpa [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl] using hb 4 (by omega)
  have h5 : (m.write64 a v).read8 (a + 5#64) = v.extractLsb' 40 8 := by
    simpa [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl] using hb 5 (by omega)
  have h6 : (m.write64 a v).read8 (a + 6#64) = v.extractLsb' 48 8 := by
    simpa [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl] using hb 6 (by omega)
  have h7 : (m.write64 a v).read8 (a + 7#64) = v.extractLsb' 56 8 := by
    simpa [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl] using hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 v

private theorem readLE_eq_of_pointwise (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by simpa [byteAt] using h 0 (by omega)
    have htail := ih (a + 1) fun j hj => by
      have ha : a + 1 + j = a + (j + 1) := by omega
      simpa [ha] using h (j + 1) (by omega)
    rw [hb, htail]

private theorem sub_self_toNat (x : BitVec 64) : (x - x).toNat = 0 := by
  rw [BitVec.sub_self]; rfl

private theorem sub_sub_48_toNat (x : BitVec 64) : (x - (x - 48#64)).toNat = 48 := by
  have hx : x - (x - 48#64) = 48#64 := by bv_omega
  rw [hx]; rfl

private theorem evalAddSub_W64_SUBS (x y : BitVec 64) :
    evalAddSub .W64 .SUBS x y = (x - y, some (AddWithCarry64 x (~~~y) true).2) := by
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    have hx := x.isLt; have hy := y.isLt
    have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
    have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
      rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
    have hx65 : (x.setWidth 65).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
      rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hinner, Nat.mod_eq_of_lt (by omega)]
    omega
  have hres : (AddWithCarry64 x (~~~y) true).1 = x - y := by
    unfold AddWithCarry64; dsimp only
    apply BitVec.eq_of_toNat_eq
    change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = (x - y).toNat
    dsimp only [BitVec.truncate]; rw [BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]
  simp only [evalAddSub, ite_true, hres]

private theorem evalAddSub_W64_SUB (x y : BitVec 64) :
    evalAddSub .W64 .SUB x y = (x - y, none) := by
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    have hx := x.isLt; have hy := y.isLt
    have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
    have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
      rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
    have hx65 : (x.setWidth 65).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
      rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hinner, Nat.mod_eq_of_lt (by omega)]
    omega
  have hres : (AddWithCarry64 x (~~~y) true).1 = x - y := by
    unfold AddWithCarry64; dsimp only
    apply BitVec.eq_of_toNat_eq
    change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = (x - y).toNat
    dsimp only [BitVec.truncate]; rw [BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]
  simp only [evalAddSub, ite_true, ite_false, Bool.false_eq_true, hres]

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hinner, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hsum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hx := x.isLt; have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hinner, Nat.mod_eq_of_lt (by omega)]
    omega
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]; rw [BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by
      have h0 : (x - y).toNat = 0 := by rw [heq]; rfl
      rw [BitVec.toNat_sub] at h0
      apply BitVec.eq_of_toNat_eq; omega)
    simp [h, beq_false_of_ne hne]

/-! ## Callee 1 Concrete Trace Characterization (`lantern_compute_start_slot_at_epoch`) -/

private def c1_i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
private def c1_i1 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 2#5) (ComputeStartSlotAtEpoch.shiftLimit p) 63
private def c1_i2 : Arm64.Instr := .cbz .W64 true (.gpr 3#5) 20#64
private def c1_i3 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) (ComputeStartSlotAtEpoch.shiftLimit p)
    (ComputeStartSlotAtEpoch.shiftLimit p - 1)
private def c1_i4 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def c1_i5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def c1_i6 : Arm64.Instr := .ret (.gpr 30#5)
private def c1_i7 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def c1_i8 : Arm64.Instr := .ret (.gpr 30#5)

private theorem c1_dec0 (p : Preset) :
    Arm64.decode ((c1Words p)[0]'(by rw [c1Words_size]; omega)) = some c1_i0 := by cases p <;> decide
private theorem c1_dec1 (p : Preset) :
    Arm64.decode ((c1Words p)[1]'(by rw [c1Words_size]; omega)) = some (c1_i1 p) := by cases p <;> decide
private theorem c1_dec2 (p : Preset) :
    Arm64.decode ((c1Words p)[2]'(by rw [c1Words_size]; omega)) = some c1_i2 := by cases p <;> decide
private theorem c1_dec3 (p : Preset) :
    Arm64.decode ((c1Words p)[3]'(by rw [c1Words_size]; omega)) = some (c1_i3 p) := by cases p <;> decide
private theorem c1_dec4 (p : Preset) :
    Arm64.decode ((c1Words p)[4]'(by rw [c1Words_size]; omega)) = some c1_i4 := by cases p <;> decide
private theorem c1_dec5 (p : Preset) :
    Arm64.decode ((c1Words p)[5]'(by rw [c1Words_size]; omega)) = some c1_i5 := by cases p <;> decide
private theorem c1_dec6 (p : Preset) :
    Arm64.decode ((c1Words p)[6]'(by rw [c1Words_size]; omega)) = some c1_i6 := by cases p <;> decide
private theorem c1_dec7 (p : Preset) :
    Arm64.decode ((c1Words p)[7]'(by rw [c1Words_size]; omega)) = some c1_i7 := by cases p <;> decide
private theorem c1_dec8 (p : Preset) :
    Arm64.decode ((c1Words p)[8]'(by rw [c1Words_size]; omega)) = some c1_i8 := by cases p <;> decide

private theorem c1_trace_info (eC : Contract.Env) (mC : Lantern.Reference.Memory)
    (aC : ComputeStartSlotAtEpoch.Args)
    (hEnt : c1Spec.entry mC aC)
    (hAdm : Lantern.ARM64.lantern_compute_start_slot_at_epoch.machine.admissible eC mC aC)
    {fc : Arm64.State} {evs : List Event}
    (hwalk : DWalk eC.prog eC.mkEvent 0 eC.state fc evs) :
    (∀ p, fc.mem.perm p = eC.state.mem.perm p) ∧
    (∀ p, eC.state.mem.isLazyFree p = false → fc.mem.isLazyFree p = false) ∧
    evs.length =
      (if (u64At mC aC.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset = 0 then 7 else 5) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr aC.epoch, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if (u64At mC aC.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset = 0 then
        [{ write := true, address := addr aC.out, bytes := 8 }]
       else []) ∧
    (∀ ev ∈ evs, ev.low = eC.state.sp) ∧
    (∀ ev ∈ evs, ev.target = none) := by
  rcases hAdm with ⟨⟨_, hadm⟩, v, _, hvp, hProg', htb', heoff', hmk'⟩
  rcases hEnt with ⟨_, _, hfit_ep, hfit_o, _⟩
  have hprog_eq : eC.prog = Arm64.Program.ofWords eC.base (c1Words aC.preset).toList := by
    rw [hProg', hvp]
  let s0 := eC.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = eC.base := by simpa [heoff'] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr aC.epoch := hadm.argRegs 0 (by simp [ComputeStartSlotAtEpoch.argList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr aC.out := hadm.argRegs 1 (by simp [ComputeStartSlotAtEpoch.argList])
  have hload := hadm.loaded
  have hcanR_ep : s0.mem.canRead (addr aC.epoch) 8 = true := by
    apply canRead_of_pointwise
    intro j hj; exact hadm.readPerm _ (within_of_add hfit_ep hj)
  have hcanW_o : s0.mem.canWrite (addr aC.out) 8 = true := by
    apply canWrite_of_pointwise
    intro j hj; exact (hadm.writePerm _ (within_of_add hfit_o hj)).2
  have hfetch_at : ∀ mem (hl : eC.prog.CodeLoaded mem) (k : Nat) (hk : k < 9) (ins : Arm64.Instr)
      (hdec : Arm64.decode ((c1Words aC.preset)[k]'(by rw [c1Words_size]; exact hk)) = some ins),
      eC.prog.fetchMem mem (eC.base + BitVec.ofNat 64 (4 * k)) = some ins := by
    intro mem hl k hk ins hdec
    rw [hprog_eq, fetch_word_at eC.base (c1Words aC.preset) mem (hprog_eq ▸ hl) ⟨k, by rw [c1Words_size]; exact hk⟩]
    exact hdec
  -- Step 0: ldr x2, [x0]
  have hf0 : eC.prog.fetchMem s0.mem s0.pc = some c1_i0 := by
    rw [hpc0]; simpa using hfetch_at s0.mem hload 0 (by decide) c1_i0 (c1_dec0 aC.preset)
  let s1 := eC.prog.evalInst c1_i0 s0
  have hs1_eq : s1 = (s0.writeReg64 (.gpr 2#5) (s0.mem.read64 (addr aC.epoch))).advancePC := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, c1_i0, execLdr]
    have hea : evalAddrMode s0 (.Offset (.gpr 0#5) 0#64) = (addr aC.epoch, none) := by
      simp only [evalAddrMode, hx0, BitVec.add_zero]
    simp only [hea, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hcanR_ep, MemWidth.bytes,
      Arm64.Memory.readSized, State.writeReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = eC.base + 4#64 := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq]; rfl
  have hs1_sp : s1.sp = s0.sp := by rw [hs1_eq]; rfl
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr aC.out := by
    rw [hs1_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide)).trans hx1
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At mC aC.epoch) := by
    rw [hs1_eq, readReg64_advancePC, writeReg64_readReg64_same _ 2#5 (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem mC hadm.memory aC.epoch, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeStartSlotAtEpoch.u64At_lt mC aC.epoch)]
  -- Step 1: ubfm x3, x2, #shiftLimit, #63
  have hf1 : eC.prog.fetchMem s1.mem s1.pc = some (c1_i1 aC.preset) := by
    rw [hs1_mem, hs1_pc]; exact hfetch_at s0.mem hload 1 (by decide) _ (c1_dec1 aC.preset)
  let s2 := eC.prog.evalInst (c1_i1 aC.preset) s1
  have heval1 : ∀ dst src,
      evalBitfield .W64 .UBFM dst src (ComputeStartSlotAtEpoch.shiftLimit aC.preset) 63 =
        src >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset := fun _ _ => by cases aC.preset <;> rfl
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 3#5) (s1.readReg64 (.gpr 2#5) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset)).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, c1_i1, execBitfield]
    simp only [State.readReg, heval1, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = eC.base + 8#64 := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_eq]; exact hs1_sp
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr aC.out := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide)).trans hs1_x1
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = s1.readReg64 (.gpr 2#5) := by
    rw [hs2_eq, readReg64_advancePC]; exact writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide)
  have hs2_x3 : s2.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 ((u64At mC aC.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset) := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide), hs1_x2]
    apply BitVec.eq_of_toNat_eq
    have hlt := ComputeStartSlotAtEpoch.u64At_lt mC aC.epoch
    have hlim : ComputeStartSlotAtEpoch.shiftLimit aC.preset < 64 := by cases aC.preset <;> decide
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
  -- Step 2: cbnz x3, +20
  have hf2 : eC.prog.fetchMem s2.mem s2.pc = some c1_i2 := by
    rw [hs2_mem, hs2_pc]; exact hfetch_at s0.mem hload 2 (by decide) c1_i2 (c1_dec2 aC.preset)
  have hev0 : eC.mkEvent c1_i0 s0 = ⟨s0.pc, s0.sp, [{ write := false, address := addr aC.epoch, bytes := 8 }], none⟩ := by
    rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i0, dataAccesses, evalAddrMode, hx0, MemWidth.bytes, isCall]
  have hev1 : eC.mkEvent (c1_i1 aC.preset) s1 = ⟨s1.pc, s0.sp, [], none⟩ := by
    rw [hmk']; cases aC.preset <;> simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i1, dataAccesses, hs1_sp, isCall]
  have hev2 : eC.mkEvent c1_i2 s2 = ⟨s2.pc, s0.sp, [], none⟩ := by
    rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i2, dataAccesses, hs2_sp, isCall]
  by_cases hov : (u64At mC aC.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset = 0
  · have hx3_0 : s2.readReg64 (.gpr 3#5) = 0#64 := by simp [hs2_x3, hov]
    have hcond : ((s2.readReg64 (.gpr 3#5) == 0#64) != true) = false := by simp [hx3_0]
    let s3 := eC.prog.evalInst c1_i2 s2
    have hs3_eq : s3 = s2.advancePC := by
      dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, c1_i2]
      simp only [State.readReg, hcond, Bool.false_eq_true, ↓reduceIte]
    have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
    have hs3_pc : s3.pc = eC.base + 12#64 := by rw [hs3_eq, State.advancePC, hs2_pc]; bv_omega
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq]; exact hs2_mem
    have hs3_sp : s3.sp = s0.sp := by rw [hs3_eq]; exact hs2_sp
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr aC.out := by rw [hs3_eq]; exact hs2_x1
    have hs3_x30 : s3.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      rw [hs3_eq, hs2_eq, hs1_eq]; rfl
    -- Step 3: ubfm x2, x2, #shiftLimit, #(shiftLimit-1)
    have hf3 : eC.prog.fetchMem s3.mem s3.pc = some (c1_i3 aC.preset) := by
      rw [hs3_mem, hs3_pc]; exact hfetch_at s0.mem hload 3 (by decide) _ (c1_dec3 aC.preset)
    let s4 := eC.prog.evalInst (c1_i3 aC.preset) s3
    have heval3 : ∀ dst src,
        evalBitfield .W64 .UBFM dst src (ComputeStartSlotAtEpoch.shiftLimit aC.preset)
          (ComputeStartSlotAtEpoch.shiftLimit aC.preset - 1) =
          src <<< ComputeStartSlotAtEpoch.log2SlotsPerEpoch aC.preset := fun _ _ => by cases aC.preset <;> rfl
    have hs4_eq : s4 = (s3.writeReg64 (.gpr 2#5) (s3.readReg64 (.gpr 2#5) <<< ComputeStartSlotAtEpoch.log2SlotsPerEpoch aC.preset)).advancePC := by
      dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, c1_i3, execBitfield]
      simp only [State.readReg, heval3, State.writeReg]
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    have hs4_pc : s4.pc = eC.base + 16#64 := by
      rw [hs4_eq]; simp only [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_eq]; exact hs3_sp
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr aC.out := by
      rw [hs4_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide)).trans hs3_x1
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      rw [hs4_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 2#5 30#5 _ (by decide)).trans hs3_x30
    -- Step 4: str x2, [x1]
    have hf4 : eC.prog.fetchMem s4.mem s4.pc = some c1_i4 := by
      rw [hs4_mem, hs4_pc]; exact hfetch_at s0.mem hload 4 (by decide) c1_i4 (c1_dec4 aC.preset)
    let s5 := eC.prog.evalInst c1_i4 s4
    have hs5_eq : s5 = (s4.setMem (s0.mem.write64 (addr aC.out) (s4.readReg64 (.gpr 2#5)))).advancePC := by
      dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, c1_i4, execStr]
      have hea : evalAddrMode s4 (.Offset (.gpr 1#5) 0#64) = (addr aC.out, none) := by
        simp [evalAddrMode, hs4_x1]
      simp only [hea, hs4_mem, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hcanW_o,
        MemWidth.bytes, Arm64.Memory.writeSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
    have hs5_pc : s5.pc = eC.base + 20#64 := by rw [hs5_eq, State.advancePC, State.setMem, hs4_pc]; bv_omega
    have hs5_mem : s5.mem = s0.mem.write64 (addr aC.out) (s4.readReg64 (.gpr 2#5)) := by rw [hs5_eq]; rfl
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_eq]; exact hs4_sp
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by rw [hs5_eq]; exact hs4_x30
    have hs5_load : eC.prog.CodeLoaded s5.mem := by
      refine codeLoaded_of_mem_eq hload ?_ ?_ ?_
      · intro i hi
        rw [hs5_mem]
        apply read8_write64_ne_of_forall
        intro k hk heq
        have himg : image eC (eC.prog.base + BitVec.ofNat 64 i) := by
          have hlen : eC.prog.code.length = 36 := by
            rw [hprog_eq, ofWords_code_length]; cases aC.preset <;> decide
          have htb : eC.textBytes = 36 := by
            rw [htb']; cases v.preset <;> decide
          have hpl : eC.base.toNat + 36 ≤ 2 ^ 64 := by
            have := hadm.placed; omega
          have hi36 : i < 36 := by rw [hlen] at hi; exact hi
          have h64 : eC.base.toNat + i < 2 ^ 64 := by omega
          have hbase : eC.prog.base = eC.base := by rw [hprog_eq]; rfl
          rw [hbase]; dsimp only [image, Within]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt h64, htb]
          omega
        exact hadm.dataApart _ (heq ▸ within_of_add hfit_o hk) himg
      · intro p; rw [hs5_mem, perm_write64]
      · intro p hp; rw [hs5_mem]; exact isLazyFree_write64_false _ _ _ _ hp
    -- Step 5: movz w0, #0
    have hf5 : eC.prog.fetchMem s5.mem s5.pc = some c1_i5 := by
      rw [hs5_pc]; exact hfetch_at s5.mem hs5_load 5 (by decide) c1_i5 (c1_dec5 aC.preset)
    let s6 := eC.prog.evalInst c1_i5 s5
    have hs6_eq : s6 = (s5.writeReg64 (.gpr 0#5) 0#64).advancePC := by
      dsimp only [s6, Arm64.Program.evalInst, execInstWithSvc, c1_i5, execMoveWide]; rfl
    have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
    have hs6_pc : s6.pc = eC.base + 24#64 := by
      rw [hs6_eq]; simp only [State.advancePC, State.writeReg64, hs5_pc]; bv_omega
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq]; rfl
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_eq]; exact hs5_sp
    -- Step 6: ret
    have hf6 : eC.prog.fetchMem s6.mem s6.pc = some c1_i6 := by
      rw [hs6_mem, hs6_pc]; exact hfetch_at s5.mem hs5_load 6 (by decide) c1_i6 (c1_dec6 aC.preset)
    let s7 := eC.prog.evalInst c1_i6 s6
    have hs7_run : s7.status = .Running := by
      dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, c1_i6]; exact hs6_run
    have hs7_mem : s7.mem = s5.mem := hs6_mem
    let evsOk : List Event :=
      [eC.mkEvent c1_i0 s0, eC.mkEvent (c1_i1 aC.preset) s1, eC.mkEvent c1_i2 s2,
       eC.mkEvent (c1_i3 aC.preset) s3, eC.mkEvent c1_i4 s4, eC.mkEvent c1_i5 s5, eC.mkEvent c1_i6 s6]
    have hwalkOk : DWalk eC.prog eC.mkEvent 0 eC.state s7 evsOk := by
      refine .step hrun0 hf0 (by decide) ?_
      refine .step hs1_run hf1 (by cases aC.preset <;> decide) ?_
      refine .step hs2_run hf2 (by cases aC.preset <;> decide) ?_
      refine .step hs3_run hf3 (by cases aC.preset <;> decide) ?_
      refine .step hs4_run hf4 (by cases aC.preset <;> decide) ?_
      refine .step hs5_run hf5 (by cases aC.preset <;> decide) ?_
      exact .last hs6_run hf6 rfl hs7_run
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalkOk
    have hev3 : eC.mkEvent (c1_i3 aC.preset) s3 = ⟨s3.pc, s0.sp, [], none⟩ := by
      rw [hmk']; cases aC.preset <;> simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i3, dataAccesses, hs3_sp, isCall]
    have hev4 : eC.mkEvent c1_i4 s4 = ⟨s4.pc, s0.sp, [{ write := true, address := addr aC.out, bytes := 8 }], none⟩ := by
      rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i4, dataAccesses, evalAddrMode, hs4_x1, hs4_sp, MemWidth.bytes, isCall]
    have hev5 : eC.mkEvent c1_i5 s5 = ⟨s5.pc, s0.sp, [], none⟩ := by
      rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i5, dataAccesses, hs5_sp, isCall]
    have hev6 : eC.mkEvent c1_i6 s6 = ⟨s6.pc, s0.sp, [], none⟩ := by
      rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i6, dataAccesses, hs6_sp, isCall]
    refine ⟨fun p => by rw [hs7_mem, hs5_mem, perm_write64],
      fun p hp => by rw [hs7_mem, hs5_mem]; exact isLazyFree_write64_false _ _ _ _ hp,
      by simp [evsOk, hov], ?_, ?_, ?_, ?_⟩
    · simp only [evsOk, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
        hev0, hev1, hev2, hev3, hev4, hev5, hev6, List.filter_cons, List.filter_nil,
        show (false == false) = true from rfl, show (true == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [evsOk, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
        hev0, hev1, hev2, hev3, hev4, hev5, hev6, List.filter_cons, List.filter_nil,
        show (false == true) = false from rfl, show (true == true) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, hov]
    · intro ev hev; simp only [evsOk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] | rw [hev5] | rw [hev6]
    · intro ev hev; simp only [evsOk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] | rw [hev5] | rw [hev6]
  · -- Overflow branch (5 steps)
    have hx3_ne : s2.readReg64 (.gpr 3#5) ≠ 0#64 := by
      rw [hs2_x3]; intro heq; apply hov
      have hlt : (u64At mC aC.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset < 2 ^ 64 := by
        have := ComputeStartSlotAtEpoch.u64At_lt mC aC.epoch; rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
      have := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using this
    have hcond : ((s2.readReg64 (.gpr 3#5) == 0#64) != true) = true := by simp [hx3_ne]
    let s3 := eC.prog.evalInst c1_i2 s2
    have hs3_eq : s3 = s2.setPC (s2.pc + 20#64) := by
      dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, c1_i2]
      simp only [State.readReg, hcond, ↓reduceIte]
    have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
    have hs3_pc : s3.pc = eC.base + 28#64 := by rw [hs3_eq, State.setPC, hs2_pc]; bv_omega
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq]; exact hs2_mem
    have hs3_sp : s3.sp = s0.sp := by rw [hs3_eq]; exact hs2_sp
    -- Step 3: movz w0, #4
    have hf3 : eC.prog.fetchMem s3.mem s3.pc = some c1_i7 := by
      rw [hs3_mem, hs3_pc]; exact hfetch_at s0.mem hload 7 (by decide) c1_i7 (c1_dec7 aC.preset)
    let s4 := eC.prog.evalInst c1_i7 s3
    have hs4_eq : s4 = (s3.writeReg64 (.gpr 0#5) 4#64).advancePC := by
      dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, c1_i7, execMoveWide]; rfl
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    have hs4_pc : s4.pc = eC.base + 32#64 := by rw [hs4_eq]; simp only [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_eq]; exact hs3_sp
    -- Step 4: ret
    have hf4 : eC.prog.fetchMem s4.mem s4.pc = some c1_i8 := by
      rw [hs4_mem, hs4_pc]; exact hfetch_at s0.mem hload 8 (by decide) c1_i8 (c1_dec8 aC.preset)
    let s5 := eC.prog.evalInst c1_i8 s4
    have hs5_run : s5.status = .Running := by
      dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, c1_i8]; exact hs4_run
    have hs5_mem : s5.mem = s0.mem := hs4_mem
    let evsOv : List Event :=
      [eC.mkEvent c1_i0 s0, eC.mkEvent (c1_i1 aC.preset) s1, eC.mkEvent c1_i2 s2,
       eC.mkEvent c1_i7 s3, eC.mkEvent c1_i8 s4]
    have hwalkOv : DWalk eC.prog eC.mkEvent 0 eC.state s5 evsOv := by
      refine .step hrun0 hf0 (by decide) ?_
      refine .step hs1_run hf1 (by cases aC.preset <;> decide) ?_
      refine .step hs2_run hf2 (by cases aC.preset <;> decide) ?_
      refine .step hs3_run hf3 (by cases aC.preset <;> decide) ?_
      exact .last hs4_run hf4 rfl hs5_run
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalkOv
    have hev7 : eC.mkEvent c1_i7 s3 = ⟨s3.pc, s0.sp, [], none⟩ := by
      rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i7, dataAccesses, hs3_sp, isCall]
    have hev8 : eC.mkEvent c1_i8 s4 = ⟨s4.pc, s0.sp, [], none⟩ := by
      rw [hmk']; simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, c1_i8, dataAccesses, hs4_sp, isCall]
    refine ⟨fun p => by rw [hs5_mem], fun p hp => by rw [hs5_mem]; exact hp,
      by simp [evsOv, hov], ?_, ?_, ?_, ?_⟩
    · simp only [evsOv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hev0, hev1, hev2, hev7, hev8, List.filter_cons, List.filter_nil,
        show (false == false) = true from rfl, ↓reduceIte]
    · simp only [evsOv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hev0, hev1, hev2, hev7, hev8, List.filter_cons, List.filter_nil,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, hov]
    · intro ev hev; simp only [evsOv, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev7] | rw [hev8]
    · intro ev hev; simp only [evsOv, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev7] | rw [hev8]

/-! ## Callee 2 Concrete Trace Characterization (`lantern_get_block_root_at_slot`) -/

private def c2_i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
private def c2_i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x30#64)
private def c2_i2 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 5#5) .LSL 0
private def c2_i3 : Arm64.Instr := .bCond .CS 0x34#64
private def c2_i4 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 6#5) (.gpr 5#5) (.gpr 4#5) .LSL 0
private def c2_i5 (p : Preset) : Arm64.Instr :=
  match p with
  | .mainnet => .addSubImm .W64 .SUBS .xzr (.gpr 6#5) 0x002#12 true
  | .minimal => .addSubImm .W64 .SUBS .xzr (.gpr 6#5) 0x040#12 false
private def c2_i6 : Arm64.Instr := .bCond .HI 0x28#64
private def c2_i7 (p : Preset) : Arm64.Instr :=
  match p with
  | .mainnet => .logicalImm .W64 .AND (.gpr 4#5) (.gpr 4#5) 0x1fff#64
  | .minimal => .logicalImm .W64 .AND (.gpr 4#5) (.gpr 4#5) 0x3f#64
private def c2_i8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 0#5) 0x0b8#12 false
private def c2_i9 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 4#5) .LSL 5
private def c2_i10 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 5#5) 0#64)
private def c2_i11 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0#64)
private def c2_i12 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 5#5) 0x10#64)
private def c2_i13 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0x10#64)
private def c2_i14 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def c2_i15 : Arm64.Instr := .ret (.gpr 30#5)
private def c2_i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 2#16 0
private def c2_i17 : Arm64.Instr := .ret (.gpr 30#5)

private theorem c2_dec0 (p : Preset) : Arm64.decode ((c2Words p)[0]'(by rw [c2Words_size]; omega)) = some c2_i0 := by cases p <;> decide
private theorem c2_dec1 (p : Preset) : Arm64.decode ((c2Words p)[1]'(by rw [c2Words_size]; omega)) = some c2_i1 := by cases p <;> decide
private theorem c2_dec2 (p : Preset) : Arm64.decode ((c2Words p)[2]'(by rw [c2Words_size]; omega)) = some c2_i2 := by cases p <;> decide
private theorem c2_dec3 (p : Preset) : Arm64.decode ((c2Words p)[3]'(by rw [c2Words_size]; omega)) = some c2_i3 := by cases p <;> decide
private theorem c2_dec4 (p : Preset) : Arm64.decode ((c2Words p)[4]'(by rw [c2Words_size]; omega)) = some c2_i4 := by cases p <;> decide
private theorem c2_dec5 (p : Preset) : Arm64.decode ((c2Words p)[5]'(by rw [c2Words_size]; omega)) = some (c2_i5 p) := by cases p <;> decide
private theorem c2_dec6 (p : Preset) : Arm64.decode ((c2Words p)[6]'(by rw [c2Words_size]; omega)) = some c2_i6 := by cases p <;> decide
private theorem c2_dec7 (p : Preset) : Arm64.decode ((c2Words p)[7]'(by rw [c2Words_size]; omega)) = some (c2_i7 p) := by cases p <;> decide
private theorem c2_dec8 (p : Preset) : Arm64.decode ((c2Words p)[8]'(by rw [c2Words_size]; omega)) = some c2_i8 := by cases p <;> decide
private theorem c2_dec9 (p : Preset) : Arm64.decode ((c2Words p)[9]'(by rw [c2Words_size]; omega)) = some c2_i9 := by cases p <;> decide
private theorem c2_dec10 (p : Preset) : Arm64.decode ((c2Words p)[10]'(by rw [c2Words_size]; omega)) = some c2_i10 := by cases p <;> decide
private theorem c2_dec11 (p : Preset) : Arm64.decode ((c2Words p)[11]'(by rw [c2Words_size]; omega)) = some c2_i11 := by cases p <;> decide
private theorem c2_dec12 (p : Preset) : Arm64.decode ((c2Words p)[12]'(by rw [c2Words_size]; omega)) = some c2_i12 := by cases p <;> decide
private theorem c2_dec13 (p : Preset) : Arm64.decode ((c2Words p)[13]'(by rw [c2Words_size]; omega)) = some c2_i13 := by cases p <;> decide
private theorem c2_dec14 (p : Preset) : Arm64.decode ((c2Words p)[14]'(by rw [c2Words_size]; omega)) = some c2_i14 := by cases p <;> decide
private theorem c2_dec15 (p : Preset) : Arm64.decode ((c2Words p)[15]'(by rw [c2Words_size]; omega)) = some c2_i15 := by cases p <;> decide
private theorem c2_dec16 (p : Preset) : Arm64.decode ((c2Words p)[16]'(by rw [c2Words_size]; omega)) = some c2_i16 := by cases p <;> decide
private theorem c2_dec17 (p : Preset) : Arm64.decode ((c2Words p)[17]'(by rw [c2Words_size]; omega)) = some c2_i17 := by cases p <;> decide

private theorem dwalk_not_ret_zero {i : Instr} {d : Nat} (h : isReturn i = false) :
    ¬(isReturn i = true ∧ d = 0) := by
  intro ⟨hr, _⟩; rw [h] at hr; cases hr

private theorem c2_not_ret_5 (p : Preset) : isReturn (c2_i5 p) = false := by cases p <;> rfl
private theorem c2_not_ret_6 : isReturn c2_i6 = false := rfl
private theorem c2_not_ret_7 (p : Preset) : isReturn (c2_i7 p) = false := by cases p <;> rfl
private theorem c2_not_ret_8 : isReturn c2_i8 = false := rfl
private theorem c2_not_ret_9 : isReturn c2_i9 = false := rfl
private theorem c2_not_ret_10 : isReturn c2_i10 = false := rfl
private theorem c2_not_ret_11 : isReturn c2_i11 = false := rfl
private theorem c2_not_ret_12 : isReturn c2_i12 = false := rfl
private theorem c2_not_ret_13 : isReturn c2_i13 = false := rfl
private theorem c2_not_ret_14 : isReturn c2_i14 = false := rfl
private theorem c2_depth_5 (p : Preset) (d : Nat) : depthAfter (c2_i5 p) d = d := by cases p <;> rfl
private theorem c2_depth_7 (p : Preset) (d : Nat) : depthAfter (c2_i7 p) d = d := by cases p <;> rfl

private theorem mkEv_c2_i10 (s : State) (src : Nat) (sp0 : BitVec 64)
    (hx5 : s.readReg64 (.gpr 5#5) = addr src) (hsp : s.sp = sp0)
    (h8 : addr src + 8#64 = addr (src + 8)) :
    Lantern.ARM64.lantern_get_block_root_at_slot.mkEv c2_i10 s =
      ⟨s.pc, sp0, [{ write := false, address := addr src, bytes := 8 },
        { write := false, address := addr (src + 8), bytes := 8 }], none⟩ := by
  dsimp only [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i10, dataAccesses, evalAddrMode]
  simp only [Bool.false_eq_true, ↓reduceIte, MemWidth.bytes]
  rw [hx5, hsp, BitVec.add_zero, h8]

private theorem mkEv_c2_i11 (s : State) (outA : Nat) (sp0 : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = addr outA) (hsp : s.sp = sp0)
    (h8 : addr outA + 8#64 = addr (outA + 8)) :
    Lantern.ARM64.lantern_get_block_root_at_slot.mkEv c2_i11 s =
      ⟨s.pc, sp0, [{ write := true, address := addr outA, bytes := 8 },
        { write := true, address := addr (outA + 8), bytes := 8 }], none⟩ := by
  dsimp only [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i11, dataAccesses, evalAddrMode]
  simp only [MemWidth.bytes]
  rw [hx2, hsp, BitVec.add_zero, h8]

private theorem mkEv_c2_i12 (s : State) (src : Nat) (sp0 : BitVec 64)
    (hx5 : s.readReg64 (.gpr 5#5) = addr src) (hsp : s.sp = sp0)
    (h16 : addr src + 16#64 = addr (src + 16)) (h24 : addr src + 24#64 = addr (src + 24)) :
    Lantern.ARM64.lantern_get_block_root_at_slot.mkEv c2_i12 s =
      ⟨s.pc, sp0, [{ write := false, address := addr (src + 16), bytes := 8 },
        { write := false, address := addr (src + 24), bytes := 8 }], none⟩ := by
  dsimp only [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i12, dataAccesses, evalAddrMode]
  simp only [Bool.false_eq_true, ↓reduceIte, MemWidth.bytes]
  rw [hx5, hsp, h16, ← h16, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl, h24]

private theorem mkEv_c2_i13 (s : State) (outA : Nat) (sp0 : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = addr outA) (hsp : s.sp = sp0)
    (h16 : addr outA + 16#64 = addr (outA + 16)) (h24 : addr outA + 24#64 = addr (outA + 24)) :
    Lantern.ARM64.lantern_get_block_root_at_slot.mkEv c2_i13 s =
      ⟨s.pc, sp0, [{ write := true, address := addr (outA + 16), bytes := 8 },
        { write := true, address := addr (outA + 24), bytes := 8 }], none⟩ := by
  dsimp only [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i13, dataAccesses, evalAddrMode]
  simp only [MemWidth.bytes]
  rw [hx2, hsp, h16, ← h16, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl, h24]

private theorem c2_trace_ok (eC : Contract.Env) (mC : Lantern.Reference.Memory)
    (aC : GetBlockRootAtSlot.Args)
    {fc : Arm64.State} {evs : List Event}
    (hwalk : DWalk eC.prog eC.mkEvent 0 eC.state fc evs)
    (hadm : Admissible (GetBlockRootAtSlot.argsList aC) (c2Spec.stackBound .arm64 mC aC)
      (c2Spec.readable mC aC) (c2Spec.writable mC aC) eC mC)
    (hProg : eC.prog = Arm64.Program.ofWords eC.base (c2Words aC.preset).toList)
    (htb : eC.textBytes = Lantern.ARM64.lantern_get_block_root_at_slot.presetTextBytes aC.preset)
    (hmk : eC.mkEvent = Lantern.ARM64.lantern_get_block_root_at_slot.mkEv)
    (hStateFit : Fits aC.state (GetBlockRootAtSlot.beaconStateMinBytes aC.preset))
    (hOutFit : Fits aC.out 32)
    (hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
        32 * GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset ≤ GetBlockRootAtSlot.beaconStateMinBytes aC.preset ∧
      GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes aC.preset)
    (hload : eC.prog.CodeLoaded eC.state.mem)
    (hfetch_at : ∀ mem (_hl : eC.prog.CodeLoaded mem) (k : Nat) (hk : k < 18) (ins : Arm64.Instr),
      Arm64.decode ((c2Words aC.preset)[k]'(by rw [c2Words_size]; omega)) = some ins →
      eC.prog.fetchMem mem (eC.base + BitVec.ofNat 64 (4 * k)) = some ins)
    (s1 s2 s3 s4 s5 s6 : Arm64.State)
    (hrun0 : eC.state.status = .Running) (hs1_run : s1.status = .Running) (hs2_run : s2.status = .Running)
    (hs3_run : s3.status = .Running) (hs4_run : s4.status = .Running) (hs5_run : s5.status = .Running)
    (hs6_run : s6.status = .Running)
    (hs6_pc : s6.pc = eC.base + 24#64) (hs6_mem : s6.mem = eC.state.mem) (hs6_sp : s6.sp = eC.state.sp)
    (hs6_x0 : s6.readReg64 (.gpr 0#5) = addr aC.state)
    (hs6_x2 : s6.readReg64 (.gpr 2#5) = addr aC.out)
    (hs6_x4 : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot))
    (hs6_hi : ConditionHolds .HI s6.pstate = decide (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
      u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot))
    (hf0 : eC.prog.fetchMem eC.state.mem eC.state.pc = some c2_i0)
    (hf1 : eC.prog.fetchMem s1.mem s1.pc = some c2_i1)
    (hf2 : eC.prog.fetchMem s2.mem s2.pc = some c2_i2)
    (hf3 : eC.prog.fetchMem s3.mem s3.pc = some c2_i3)
    (hf4 : eC.prog.fetchMem s4.mem s4.pc = some c2_i4)
    (hf5 : eC.prog.fetchMem s5.mem s5.pc = some (c2_i5 aC.preset))
    (hf6 : eC.prog.fetchMem s6.mem s6.pc = some c2_i6)
    (hs1_def : s1 = eC.prog.evalInst c2_i0 eC.state)
    (hs2_def : s2 = eC.prog.evalInst c2_i1 s1)
    (hs3_def : s3 = eC.prog.evalInst c2_i2 s2)
    (hs4_def : s4 = eC.prog.evalInst c2_i3 s3)
    (hs5_def : s5 = eC.prog.evalInst c2_i4 s4)
    (hs6_def : s6 = eC.prog.evalInst (c2_i5 aC.preset) s5)
    (hev0 : eC.mkEvent c2_i0 eC.state = ⟨eC.state.pc, eC.state.sp, [{ write := false, address := addr aC.slot, bytes := 8 }], none⟩)
    (hev1 : eC.mkEvent c2_i1 s1 = ⟨s1.pc, eC.state.sp, [{ write := false, address := addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset), bytes := 8 }], none⟩)
    (hev2 : eC.mkEvent c2_i2 s2 = ⟨s2.pc, eC.state.sp, [], none⟩)
    (hev3 : eC.mkEvent c2_i3 s3 = ⟨s3.pc, eC.state.sp, [], none⟩)
    (hev4 : eC.mkEvent c2_i4 s4 = ⟨s4.pc, eC.state.sp, [], none⟩)
    (hev5 : eC.mkEvent (c2_i5 aC.preset) s5 = ⟨s5.pc, eC.state.sp, [], none⟩)
    (hev6 : eC.mkEvent c2_i6 s6 = ⟨s6.pc, eC.state.sp, [], none⟩)
    (hlt : u64At mC aC.slot < u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset))
    (hle : u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot ≤
      GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) :
    let slotVal := u64At mC aC.slot
    let stSlot := u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    let src := aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
    let inWin := slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    (∀ p, fc.mem.perm p = eC.state.mem.perm p) ∧
    (∀ p, eC.state.mem.isLazyFree p = false → fc.mem.isLazyFree p = false) ∧
    evs.length = (if ¬(slotVal < stSlot) then 6 else if inWin then 16 else 9) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      ([{ write := false, address := addr aC.slot, bytes := 8 },
        { write := false, address := addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset), bytes := 8 }] ++
       if inWin then
         [{ write := false, address := addr src, bytes := 8 },
          { write := false, address := addr (src + 8), bytes := 8 },
          { write := false, address := addr (src + 16), bytes := 8 },
          { write := false, address := addr (src + 24), bytes := 8 }]
       else []) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if inWin then
        [{ write := true, address := addr aC.out, bytes := 8 },
         { write := true, address := addr (aC.out + 8), bytes := 8 },
         { write := true, address := addr (aC.out + 16), bytes := 8 },
         { write := true, address := addr (aC.out + 24), bytes := 8 }]
       else []) ∧
    (∀ ev ∈ evs, ev.low = eC.state.sp) ∧
    (∀ ev ∈ evs, ev.target = none) := by
  let s0 := eC.state
  have hd6 : depthAfter (c2_i5 aC.preset) (depthAfter c2_i4 (depthAfter c2_i3 (depthAfter c2_i2
      (depthAfter c2_i1 (depthAfter c2_i0 0))))) = 0 := by
    cases aC.preset <;> rfl
  have hwalkOk_lift : ∀ f evTail, DWalk eC.prog eC.mkEvent 0 s6 f evTail →
      DWalk eC.prog eC.mkEvent 0 eC.state f
        ([eC.mkEvent c2_i0 s0, eC.mkEvent c2_i1 s1, eC.mkEvent c2_i2 s2,
          eC.mkEvent c2_i3 s3, eC.mkEvent c2_i4 s4, eC.mkEvent (c2_i5 aC.preset) s5] ++ evTail) := by
    intro f evTail htail
    refine .step hrun0 hf0 (by decide) ?_
    rw [← hs1_def]; refine .step hs1_run hf1 (by decide) ?_
    rw [← hs2_def]; refine .step hs2_run hf2 (by decide) ?_
    rw [← hs3_def]; refine .step hs3_run hf3 (by decide) ?_
    rw [← hs4_def]; refine .step hs4_run hf4 (by decide) ?_
    rw [← hs5_def]; refine .step hs5_run hf5 (by cases aC.preset <;> decide) ?_
    rw [← hs6_def, hd6]; exact htail
  have hhi_f : ConditionHolds .HI s6.pstate = false := by rw [hs6_hi]; exact decide_eq_false (by omega)
  let s7 := eC.prog.evalInst c2_i6 s6
  have hs7_eq : s7 = s6.advancePC := by
    dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, c2_i6]
    simp only [hhi_f, Bool.false_eq_true, ↓reduceIte]
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_pc : s7.pc = eC.base + 28#64 := by rw [hs7_eq]; simp only [State.advancePC, hs6_pc, BitVec.add_assoc]; rfl
  have hs7_mem : s7.mem = s0.mem := by rw [hs7_eq]; exact hs6_mem
  have hs7_sp : s7.sp = s0.sp := by rw [hs7_eq]; exact hs6_sp
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr aC.state := by rw [hs7_eq]; exact hs6_x0
  have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr aC.out := by rw [hs7_eq]; exact hs6_x2
  have hs7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by rw [hs7_eq]; exact hs6_x4
  -- Step 7: and x4, x4, #mask
  have hf7 : eC.prog.fetchMem s7.mem s7.pc = some (c2_i7 aC.preset) := by
    rw [hs7_mem, hs7_pc]; exact hfetch_at s0.mem hload 7 (by decide) _ (c2_dec7 aC.preset)
  let idx := u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
  have hAnd_eq : BitVec.ofNat 64 (u64At mC aC.slot) &&&
      (match aC.preset with | .mainnet => 0x1fff#64 | .minimal => 0x3f#64) = BitVec.ofNat 64 idx := by
    have hsl_lt := GetBlockRootAtSlot.u64At_lt mC aC.slot
    cases hp : aC.preset
    · simpa [idx, GetBlockRootAtSlot.slotsPerHistoricalRoot, hp] using and_1fff_eq_mod (u64At mC aC.slot) hsl_lt
    · simpa [idx, GetBlockRootAtSlot.slotsPerHistoricalRoot, hp] using and_3f_eq_mod (u64At mC aC.slot) hsl_lt
  let s8 := eC.prog.evalInst (c2_i7 aC.preset) s7
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 idx)).advancePC := by
    dsimp only [s8, Arm64.Program.evalInst, execInstWithSvc, c2_i7]
    cases hp : aC.preset
    · have hA : BitVec.ofNat 64 (u64At mC aC.slot) &&& 0x1fff#64 = BitVec.ofNat 64 idx := by
        simpa [hp] using hAnd_eq
      simp only [execLogicalImm, State.readReg, hs7_x4, evalLogical, hA, State.writeReg]; rfl
    · have hA : BitVec.ofNat 64 (u64At mC aC.slot) &&& 0x3f#64 = BitVec.ofNat 64 idx := by
        simpa [hp] using hAnd_eq
      simp only [execLogicalImm, State.readReg, hs7_x4, evalLogical, hA, State.writeReg]; rfl
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = eC.base + 32#64 := by rw [hs8_eq]; simp only [State.advancePC, State.writeReg64, hs7_pc, BitVec.add_assoc]; rfl
  have hs8_mem : s8.mem = s0.mem := by rw [hs8_eq]; exact hs7_mem
  have hs8_sp : s8.sp = s0.sp := by rw [hs8_eq]; exact hs7_sp
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr aC.state := by
    rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hs7_x0
  have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 4#5 2#5 _ (by decide)).trans hs7_x2
  have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 idx := by
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
  -- Step 8: add x5, x0, #0xb8
  have hf8 : eC.prog.fetchMem s8.mem s8.pc = some c2_i8 := by
    rw [hs8_mem, hs8_pc]; exact hfetch_at s0.mem hload 8 (by decide) c2_i8 (c2_dec8 aC.preset)
  let s9 := eC.prog.evalInst c2_i8 s8
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 5#5) (addr aC.state + 0xb8#64)).advancePC := by
    dsimp only [s9, Arm64.Program.evalInst, execInstWithSvc, c2_i8, execAddSubImm]
    simp only [State.readReg, hs8_x0, Bool.false_eq_true, ↓reduceIte,
      show (0x0b8#12 : BitVec 12).zeroExtend 64 = 0xb8#64 from by decide,
      evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = eC.base + 36#64 := by rw [hs9_eq]; simp only [State.advancePC, State.writeReg64, hs8_pc, BitVec.add_assoc]; rfl
  have hs9_mem : s9.mem = s0.mem := by rw [hs9_eq]; exact hs8_mem
  have hs9_sp : s9.sp = s0.sp := by rw [hs9_eq]; exact hs8_sp
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 5#5 2#5 _ (by decide)).trans hs8_x2
  have hs9_x4 : s9.readReg64 (.gpr 4#5) = BitVec.ofNat 64 idx := by
    rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 5#5 4#5 _ (by decide)).trans hs8_x4
  have hs9_x5 : s9.readReg64 (.gpr 5#5) = addr aC.state + 0xb8#64 := by
    rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_same _ 5#5 (by decide)]
  -- Step 9: add x5, x5, x4, lsl #5
  have hf9 : eC.prog.fetchMem s9.mem s9.pc = some c2_i9 := by
    rw [hs9_mem, hs9_pc]; exact hfetch_at s0.mem hload 9 (by decide) c2_i9 (c2_dec9 aC.preset)
  let src := aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
  have hidx_lt : idx < GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset :=
    Nat.mod_lt _ (by cases aC.preset <;> decide)
  have hsrc_fit : Fits src 32 := by
    unfold Fits at hStateFit ⊢; dsimp only [src]; omega
  have hShift5 : shiftVal .W64 (BitVec.ofNat 64 idx) .LSL 5 = BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : idx < 2 ^ 64 := Nat.lt_trans hidx_lt (by cases aC.preset <;> decide)
    have h2 : 32 * idx < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    have h32 : (2 ^ 5 : Nat) = 32 := by decide
    have hmul_lt : idx * 32 < 2 ^ 64 := by omega
    simp only [shiftVal, shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, h32, Nat.mod_eq_of_lt h2, Nat.mul_comm]
  have hSumSrc : addr aC.state + 0xb8#64 + BitVec.ofNat 64 (32 * idx) = addr src := by
    unfold Fits at hStateFit hsrc_fit
    have hbo : GetBlockRootAtSlot.beaconStateBlockRootsOffset = 0xb8 := rfl
    have h1 : addr aC.state + 0xb8#64 = addr (aC.state + 0xb8) :=
      addr_add_nat aC.state 0xb8 (by rw [← hbo]; omega)
    have h2 : addr (aC.state + 0xb8) + BitVec.ofNat 64 (32 * idx) = addr src := by
      dsimp only [src]; rw [hbo]; exact addr_add_nat (aC.state + 0xb8) (32 * idx) (by omega)
    rw [h1, h2]
  let s10 := eC.prog.evalInst c2_i9 s9
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 5#5) (addr src)).advancePC := by
    dsimp only [s10, Arm64.Program.evalInst, execInstWithSvc, c2_i9, execAddSubShift]
    simp only [Arm64.State.readReg, hs9_x5, hs9_x4, hShift5, evalAddSub_W64_ADD, hSumSrc, State.writeReg]
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs9_run
  have hs10_pc : s10.pc = eC.base + 40#64 := by
    rw [hs10_eq]; simp only [State.advancePC, State.writeReg64, hs9_pc, BitVec.add_assoc]; rfl
  have hs10_mem : s10.mem = s0.mem := by rw [hs10_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs9_mem
  have hs10_sp : s10.sp = s0.sp := by rw [hs10_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs9_sp
  have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs10_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 5#5 2#5 _ (by decide)).trans hs9_x2
  have hs10_x5 : s10.readReg64 (.gpr 5#5) = addr src := by
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_same _ 5#5 (by decide)]
  -- Step 10: ldp x16, x17, [x5]
  have hsrc8 : addr src + 8#64 = addr (src + 8) := addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
  have hsrc16 : addr src + 16#64 = addr (src + 16) := addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
  have hsrc24 : addr src + 24#64 = addr (src + 24) := addr_add_nat src 24 (by unfold Fits at hsrc_fit; omega)
  have hout8 : addr aC.out + 8#64 = addr (aC.out + 8) := addr_add_nat aC.out 8 (by unfold Fits at hOutFit; omega)
  have hout16 : addr aC.out + 16#64 = addr (aC.out + 16) := addr_add_nat aC.out 16 (by unfold Fits at hOutFit; omega)
  have hout24 : addr aC.out + 24#64 = addr (aC.out + 24) := addr_add_nat aC.out 24 (by unfold Fits at hOutFit; omega)
  have hSrcPerm : ∀ off < 4, s0.mem.canRead (addr (src + 8 * off)) 8 = true := fun off hoff => by
    apply canRead_of_pointwise; intro j hj; apply hadm.readPerm; left
    have hlt : src + 8 * off + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    rw [addr_add_nat _ j hlt]; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; dsimp only [src]; omega
  have hOutPerm : ∀ off < 4, s0.mem.canWrite (addr (aC.out + 8 * off)) 8 = true := fun off hoff => by
    apply canWrite_of_pointwise; intro j hj; exact (hadm.writePerm _ (by
      have hlt : aC.out + 8 * off + j < 2 ^ 64 := by unfold Fits at hOutFit; omega
      rw [addr_add_nat _ j hlt]
      dsimp only [c2Spec, GetBlockRootAtSlot.spec, GetBlockRootAtSlot.writable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold Fits at hOutFit; omega)).2
  have hf10 : eC.prog.fetchMem s10.mem s10.pc = some c2_i10 := by
    rw [hs10_mem, hs10_pc]; exact hfetch_at s0.mem hload 10 (by decide) c2_i10 (c2_dec10 aC.preset)
  let s11 := eC.prog.evalInst c2_i10 s10
  have hcr0_s10 : s0.mem.canRead (addr src) 8 = true := by
    have h := hSrcPerm 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h; exact h
  have hcr8_s10 : s0.mem.canRead (addr (src + 8)) 8 = true := by
    have h := hSrcPerm 1 (by omega); simp only [Nat.mul_one] at h; exact h
  have hs11_eq : s11 = ((s10.writeReg64 (.gpr 16#5) (s0.mem.read64 (addr src))).writeReg64 (.gpr 17#5)
      (s0.mem.read64 (addr (src + 8)))).advancePC := by
    dsimp only [s11, Arm64.Program.evalInst, execInstWithSvc, c2_i10, execLdp]
    have hea : evalAddrMode s10 (.Offset (.gpr 5#5) 0#64) = (addr src, none) := by
      simp only [evalAddrMode, hs10_x5, BitVec.add_zero]
    simp only [hea, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsrc8, hs10_mem, hcr0_s10, hcr8_s10, Bool.and_self, Bool.not_true,
      Arm64.Memory.readSized, State.writeReg]
  have hs11_run : s11.status = .Running := by rw [hs11_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs10_run
  have hs11_pc : s11.pc = eC.base + 44#64 := by
    rw [hs11_eq]; simp only [State.advancePC, State.writeReg64, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_mem : s11.mem = s0.mem := by rw [hs11_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs10_mem
  have hs11_sp : s11.sp = s0.sp := by rw [hs11_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs10_sp
  have hs11_x2 : s11.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs11_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 17#5 2#5 _ (by decide)).trans
      ((writeReg64_readReg64_diff _ 16#5 2#5 _ (by decide)).trans hs10_x2)
  have hs11_x5 : s11.readReg64 (.gpr 5#5) = addr src := by
    rw [hs11_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 17#5 5#5 _ (by decide)).trans
      ((writeReg64_readReg64_diff _ 16#5 5#5 _ (by decide)).trans hs10_x5)
  -- Step 11: stp x16, x17, [x2]
  have hf11 : eC.prog.fetchMem s11.mem s11.pc = some c2_i11 := by
    rw [hs11_mem, hs11_pc]; exact hfetch_at s0.mem hload 11 (by decide) c2_i11 (c2_dec11 aC.preset)
  let s12 := eC.prog.evalInst c2_i11 s11
  have hcw0_s11 : s0.mem.canWrite (addr aC.out) 8 = true := by
    have h := hOutPerm 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h; exact h
  have hcw8_s11 : s0.mem.canWrite (addr (aC.out + 8)) 8 = true := by
    have h := hOutPerm 1 (by omega); simp only [Nat.mul_one] at h; exact h
  have hs12_eq : s12 = (s11.setMem ((s0.mem.write64 (addr aC.out) (s11.readReg64 (.gpr 16#5))).write64
      (addr (aC.out + 8)) (s11.readReg64 (.gpr 17#5)))).advancePC := by
    dsimp only [s12, Arm64.Program.evalInst, execInstWithSvc, c2_i11, execStp]
    have hea : evalAddrMode s11 (.Offset (.gpr 2#5) 0#64) = (addr aC.out, none) := by
      simp only [evalAddrMode, hs11_x2, BitVec.add_zero]
    simp only [hea, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hout8, hs11_mem, hcw0_s11, hcw8_s11, Bool.and_self, Bool.not_true,
      Arm64.Memory.writeSized]
  have hs12_run : s12.status = .Running := by rw [hs12_eq]; dsimp only [State.advancePC, State.setMem]; exact hs11_run
  have hs12_pc : s12.pc = eC.base + 48#64 := by
    rw [hs12_eq]; simp only [State.advancePC, State.setMem, hs11_pc, BitVec.add_assoc]; rfl
  have hs12_sp : s12.sp = s0.sp := by rw [hs12_eq]; dsimp only [State.advancePC, State.setMem]; exact hs11_sp
  have hs12_x2 : s12.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs12_eq, readReg64_advancePC, readReg64_setMem]; exact hs11_x2
  have hs12_x5 : s12.readReg64 (.gpr 5#5) = addr src := by
    rw [hs12_eq, readReg64_advancePC, readReg64_setMem]; exact hs11_x5
  have hs12_mem : s12.mem = (s0.mem.write64 (addr aC.out) (s11.readReg64 (.gpr 16#5))).write64
      (addr (aC.out + 8)) (s11.readReg64 (.gpr 17#5)) := by rw [hs12_eq]; rfl
  have hPerm12 : ∀ p, s12.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs12_mem, perm_write64, perm_write64]
  have hLazy12 : ∀ p, s0.mem.isLazyFree p = false → s12.mem.isLazyFree p = false := by
    intro p hp; rw [hs12_mem]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hDisjOutCode : ∀ (i : Nat) (hi : i < 72),
      ∀ j < 32, eC.base + BitVec.ofNat 64 i ≠ addr aC.out + BitVec.ofNat 64 j := by
    intro i hi j hj heq
    have himg : image eC (eC.base + BitVec.ofNat 64 i) := by
      have htb72 : eC.textBytes = 72 := by rw [htb]; cases aC.preset <;> rfl
      have hpl : eC.base.toNat + 72 ≤ 2 ^ 64 := by rw [← htb72]; exact hadm.placed
      dsimp only [image, Within]; rw [htb72]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : eC.base.toNat + i < 2 ^ 64)]; omega
    exact hadm.dataApart _ (heq ▸ within_of_add hOutFit hj) himg
  have hs12_load : eC.prog.CodeLoaded s12.mem := by
    refine codeLoaded_of_mem_eq hload ?_ hPerm12 hLazy12
    intro i hi
    have hlen : eC.prog.code.length = 72 := by
      rw [hProg, ofWords_code_length]; cases aC.preset <;> decide
    rw [hlen] at hi
    have hpb : eC.prog.base = eC.base := by rw [hProg]; rfl
    rw [hpb, hs12_mem]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk => by
        rw [addr_add_nat _ k (by unfold Fits at hOutFit; omega), Nat.add_assoc,
          ← addr_add_nat aC.out (8 + k) (by unfold Fits at hOutFit; omega)]
        exact hDisjOutCode i hi (8 + k) (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (fun k hk => hDisjOutCode i hi k (by omega))]
  -- Step 12: ldp x16, x17, [x5, #16]
  have hf12 : eC.prog.fetchMem s12.mem s12.pc = some c2_i12 := by
    rw [hs12_pc]; exact hfetch_at s12.mem hs12_load 12 (by decide) c2_i12 (c2_dec12 aC.preset)
  let s13 := eC.prog.evalInst c2_i12 s12
  have hcr12_16 : s12.mem.canRead (addr (src + 16)) 8 = true :=
    canRead_of_perm_mono hPerm12 hLazy12 _ 8 (hSrcPerm 2 (by omega))
  have hcr12_24 : s12.mem.canRead (addr (src + 24)) 8 = true :=
    canRead_of_perm_mono hPerm12 hLazy12 _ 8 (hSrcPerm 3 (by omega))
  have hs13_eq : s13 = ((s12.writeReg64 (.gpr 16#5) (s12.mem.read64 (addr (src + 16)))).writeReg64 (.gpr 17#5)
      (s12.mem.read64 (addr (src + 24)))).advancePC := by
    dsimp only [s13, Arm64.Program.evalInst, execInstWithSvc, c2_i12, execLdp]
    have hea : evalAddrMode s12 (.Offset (.gpr 5#5) 0x10#64) = (addr (src + 16), none) := by
      simp only [evalAddrMode, hs12_x5, hsrc16]
    have ha24 : addr (src + 16) + 8#64 = addr (src + 24) := by
      rw [← hsrc16, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl, hsrc24]
    simp only [hea, ha24, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.false_eq_true, ↓reduceIte,
      hcr12_16, hcr12_24, Bool.and_self, Bool.not_true,
      MemWidth.bytes, Arm64.Memory.readSized, State.writeReg]
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs12_run
  have hs13_pc : s13.pc = eC.base + 52#64 := by
    rw [hs13_eq]; simp only [State.advancePC, State.writeReg64, hs12_pc, BitVec.add_assoc]; rfl
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq]; rfl
  have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs12_sp
  have hs13_x2 : s13.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs13_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 17#5 2#5 _ (by decide)).trans
      ((writeReg64_readReg64_diff _ 16#5 2#5 _ (by decide)).trans hs12_x2)
  -- Step 13: stp x16, x17, [x2, #16]
  have hf13 : eC.prog.fetchMem s13.mem s13.pc = some c2_i13 := by
    rw [hs13_mem, hs13_pc]; exact hfetch_at s12.mem hs12_load 13 (by decide) c2_i13 (c2_dec13 aC.preset)
  let s14 := eC.prog.evalInst c2_i13 s13
  have hcw12_16 : s12.mem.canWrite (addr (aC.out + 16)) 8 = true := by
    rw [canWrite_of_perm_eq hPerm12]; exact hOutPerm 2 (by omega)
  have hcw12_24 : s12.mem.canWrite (addr (aC.out + 24)) 8 = true := by
    rw [canWrite_of_perm_eq hPerm12]; exact hOutPerm 3 (by omega)
  have hs14_eq : s14 = (s13.setMem ((s12.mem.write64 (addr (aC.out + 16)) (s13.readReg64 (.gpr 16#5))).write64
      (addr (aC.out + 24)) (s13.readReg64 (.gpr 17#5)))).advancePC := by
    dsimp only [s14, Arm64.Program.evalInst, execInstWithSvc, c2_i13, execStp]
    have hea : evalAddrMode s13 (.Offset (.gpr 2#5) 0x10#64) = (addr (aC.out + 16), none) := by
      simp only [evalAddrMode, hs13_x2, hout16]
    have ha24 : addr (aC.out + 16) + 8#64 = addr (aC.out + 24) := by
      rw [← hout16, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl, hout24]
    simp only [hea, ha24, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.false_eq_true, ↓reduceIte,
      hs13_mem, hcw12_16, hcw12_24, Bool.and_self, Bool.not_true,
      MemWidth.bytes, Arm64.Memory.writeSized]
  have hs14_run : s14.status = .Running := by rw [hs14_eq]; dsimp only [State.advancePC, State.setMem]; exact hs13_run
  have hs14_pc : s14.pc = eC.base + 56#64 := by
    rw [hs14_eq]; simp only [State.advancePC, State.setMem, hs13_pc, BitVec.add_assoc]; rfl
  have hs14_sp : s14.sp = s0.sp := by rw [hs14_eq]; dsimp only [State.advancePC, State.setMem]; exact hs13_sp
  have hs14_mem : s14.mem = (s12.mem.write64 (addr (aC.out + 16)) (s13.readReg64 (.gpr 16#5))).write64
      (addr (aC.out + 24)) (s13.readReg64 (.gpr 17#5)) := by rw [hs14_eq]; rfl
  have hPerm14 : ∀ p, s14.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs14_mem, perm_write64, perm_write64, hPerm12]
  have hLazy14 : ∀ p, s0.mem.isLazyFree p = false → s14.mem.isLazyFree p = false := by
    intro p hp; rw [hs14_mem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hLazy12 p hp))
  have hs14_load : eC.prog.CodeLoaded s14.mem := by
    refine codeLoaded_of_mem_eq hs12_load ?_ (fun p => by rw [hs14_mem, perm_write64, perm_write64])
      (fun p hp => by rw [hs14_mem]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp))
    intro i hi
    have hlen : eC.prog.code.length = 72 := by
      rw [hProg, ofWords_code_length]; cases aC.preset <;> decide
    rw [hlen] at hi
    have hpb : eC.prog.base = eC.base := by rw [hProg]; rfl
    rw [hpb, hs14_mem]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk => by
        rw [addr_add_nat _ k (by unfold Fits at hOutFit; omega), Nat.add_assoc,
          ← addr_add_nat aC.out (24 + k) (by unfold Fits at hOutFit; omega)]
        exact hDisjOutCode i hi (24 + k) (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (fun k hk => by
        rw [addr_add_nat _ k (by unfold Fits at hOutFit; omega), Nat.add_assoc,
          ← addr_add_nat aC.out (16 + k) (by unfold Fits at hOutFit; omega)]
        exact hDisjOutCode i hi (16 + k) (by omega))]
  -- Step 14 & 15: mov x0, #0; ret
  have hf14 : eC.prog.fetchMem s14.mem s14.pc = some c2_i14 := by
    rw [hs14_pc]; exact hfetch_at s14.mem hs14_load 14 (by decide) c2_i14 (c2_dec14 aC.preset)
  let s15 := eC.prog.evalInst c2_i14 s14
  have hs15_eq : s15 = (s14.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [s15, Arm64.Program.evalInst, execInstWithSvc, c2_i14, execMoveWide]; rfl
  have hs15_run : s15.status = .Running := by rw [hs15_eq]; exact hs14_run
  have hs15_pc : s15.pc = eC.base + 60#64 := by rw [hs15_eq]; simp only [State.advancePC, State.writeReg64, hs14_pc, add_56_4_eq]
  have hs15_mem : s15.mem = s14.mem := by rw [hs15_eq]; rfl
  have hs15_sp : s15.sp = s0.sp := by rw [hs15_eq]; dsimp only [State.advancePC, State.writeReg64]; exact hs14_sp
  have hf15 : eC.prog.fetchMem s15.mem s15.pc = some c2_i15 := by
    rw [hs15_mem, hs15_pc]; exact hfetch_at s14.mem hs14_load 15 (by decide) c2_i15 (c2_dec15 aC.preset)
  let s16 := eC.prog.evalInst c2_i15 s15
  have hs16_run : s16.status = .Running := by
    dsimp only [s16, Arm64.Program.evalInst, execInstWithSvc, c2_i15]; exact hs15_run
  have hs16_mem : s16.mem = s14.mem := hs15_mem
  let evsOk : List Event :=
    [eC.mkEvent c2_i0 eC.state, eC.mkEvent c2_i1 s1, eC.mkEvent c2_i2 s2, eC.mkEvent c2_i3 s3,
     eC.mkEvent c2_i4 s4, eC.mkEvent (c2_i5 aC.preset) s5, eC.mkEvent c2_i6 s6, eC.mkEvent (c2_i7 aC.preset) s7,
     eC.mkEvent c2_i8 s8, eC.mkEvent c2_i9 s9, eC.mkEvent c2_i10 s10, eC.mkEvent c2_i11 s11,
     eC.mkEvent c2_i12 s12, eC.mkEvent c2_i13 s13, eC.mkEvent c2_i14 s14, eC.mkEvent c2_i15 s15]
  have hd15 : depthAfter c2_i14 (depthAfter c2_i13 (depthAfter c2_i12 (depthAfter c2_i11
      (depthAfter c2_i10 (depthAfter c2_i9 (depthAfter c2_i8 (depthAfter (c2_i7 aC.preset)
        (depthAfter c2_i6 0)))))))) = 0 := by
    cases aC.preset <;> rfl
  have hwalkOk : DWalk eC.prog eC.mkEvent 0 eC.state s16 evsOk := by
    apply hwalkOk_lift s16
    refine .step hs6_run hf6 (dwalk_not_ret_zero c2_not_ret_6) ?_
    refine .step hs7_run hf7 (dwalk_not_ret_zero (c2_not_ret_7 aC.preset)) (.step hs8_run hf8 (dwalk_not_ret_zero c2_not_ret_8) (.step hs9_run hf9 (dwalk_not_ret_zero c2_not_ret_9) ?_))
    refine .step hs10_run hf10 (dwalk_not_ret_zero c2_not_ret_10) (.step hs11_run hf11 (dwalk_not_ret_zero c2_not_ret_11) (.step hs12_run hf12 (dwalk_not_ret_zero c2_not_ret_12) ?_))
    exact .step hs13_run hf13 (dwalk_not_ret_zero c2_not_ret_13) (.step hs14_run hf14 (dwalk_not_ret_zero c2_not_ret_14) (hd15.symm ▸ .last hs15_run hf15 rfl hs16_run))
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalkOk
  have hev7 : eC.mkEvent (c2_i7 aC.preset) s7 = ⟨s7.pc, s0.sp, [], none⟩ := by
    rw [hmk]; cases aC.preset <;> simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i7, dataAccesses, hs7_sp]
  have hev8 : eC.mkEvent c2_i8 s8 = ⟨s8.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i8, dataAccesses, hs8_sp]
  have hev9 : eC.mkEvent c2_i9 s9 = ⟨s9.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i9, dataAccesses, hs9_sp]
  have hev10 : eC.mkEvent c2_i10 s10 = ⟨s10.pc, s0.sp,
      [{ write := false, address := addr src, bytes := 8 },
       { write := false, address := addr (src + 8), bytes := 8 }], none⟩ :=
    hmk ▸ mkEv_c2_i10 s10 src s0.sp hs10_x5 hs10_sp hsrc8
  have hev11 : eC.mkEvent c2_i11 s11 = ⟨s11.pc, s0.sp,
      [{ write := true, address := addr aC.out, bytes := 8 },
       { write := true, address := addr (aC.out + 8), bytes := 8 }], none⟩ :=
    hmk ▸ mkEv_c2_i11 s11 aC.out s0.sp hs11_x2 hs11_sp hout8
  have hev12 : eC.mkEvent c2_i12 s12 = ⟨s12.pc, s0.sp,
      [{ write := false, address := addr (src + 16), bytes := 8 },
       { write := false, address := addr (src + 24), bytes := 8 }], none⟩ :=
    hmk ▸ mkEv_c2_i12 s12 src s0.sp hs12_x5 hs12_sp hsrc16 hsrc24
  have hev13 : eC.mkEvent c2_i13 s13 = ⟨s13.pc, s0.sp,
      [{ write := true, address := addr (aC.out + 16), bytes := 8 },
       { write := true, address := addr (aC.out + 24), bytes := 8 }], none⟩ :=
    hmk ▸ mkEv_c2_i13 s13 aC.out s0.sp hs13_x2 hs13_sp hout16 hout24
  have hev14 : eC.mkEvent c2_i14 s14 = ⟨s14.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i14, dataAccesses, hs14_sp]
  have hev15 : eC.mkEvent c2_i15 s15 = ⟨s15.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i15, dataAccesses, hs15_sp]
  have hWin : u64At mC aC.slot < u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
      u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot ≤
        GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset := ⟨hlt, hle⟩
  refine ⟨fun p => by rw [hs16_mem, hPerm14],
    fun p hp => by rw [hs16_mem]; exact hLazy14 p hp,
    by simp [evsOk, hlt, hle], ?_, ?_, ?_, ?_⟩
  · simp only [evsOk, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15,
      hWin]
    rfl
  · simp only [evsOk, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15,
      hWin]
    rfl
  · intro ev hev; simp only [evsOk, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] | rw [hev5] | rw [hev6] | rw [hev7] |
        rw [hev8] | rw [hev9] | rw [hev10] | rw [hev11] | rw [hev12] | rw [hev13] | rw [hev14] | rw [hev15]
  · intro ev hev; simp only [evsOk, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] | rw [hev5] | rw [hev6] | rw [hev7] |
        rw [hev8] | rw [hev9] | rw [hev10] | rw [hev11] | rw [hev12] | rw [hev13] | rw [hev14] | rw [hev15]

private theorem c2_trace_info (eC : Contract.Env) (mC : Lantern.Reference.Memory)
    (aC : GetBlockRootAtSlot.Args)
    (hEnt : c2Spec.entry mC aC)
    (hAdm : Lantern.ARM64.lantern_get_block_root_at_slot.machine.admissible eC mC aC)
    {fc : Arm64.State} {evs : List Event}
    (hwalk : DWalk eC.prog eC.mkEvent 0 eC.state fc evs) :
    let slotVal := u64At mC aC.slot
    let stSlot := u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    let src := aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
    let inWin := slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    (∀ p, fc.mem.perm p = eC.state.mem.perm p) ∧
    (∀ p, eC.state.mem.isLazyFree p = false → fc.mem.isLazyFree p = false) ∧
    evs.length = (if ¬(slotVal < stSlot) then 6 else if inWin then 16 else 9) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      ([{ write := false, address := addr aC.slot, bytes := 8 },
        { write := false, address := addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset), bytes := 8 }] ++
       if inWin then
         [{ write := false, address := addr src, bytes := 8 },
          { write := false, address := addr (src + 8), bytes := 8 },
          { write := false, address := addr (src + 16), bytes := 8 },
          { write := false, address := addr (src + 24), bytes := 8 }]
       else []) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if inWin then
        [{ write := true, address := addr aC.out, bytes := 8 },
         { write := true, address := addr (aC.out + 8), bytes := 8 },
         { write := true, address := addr (aC.out + 16), bytes := 8 },
         { write := true, address := addr (aC.out + 24), bytes := 8 }]
       else []) ∧
    (∀ ev ∈ evs, ev.low = eC.state.sp) ∧
    (∀ ev ∈ evs, ev.target = none) := by
  rcases hAdm with ⟨⟨hProg, htb, hmk, heoff⟩, hadm⟩
  rcases hEnt with ⟨_, hStateFit, _, hSlotFit, _, hOutFit, _, _⟩
  have hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset ≤ GetBlockRootAtSlot.beaconStateMinBytes aC.preset ∧
      GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes aC.preset := by
    cases aC.preset <;> decide
  have hStSlotFit : Fits (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) 8 := by
    unfold Fits at hStateFit ⊢; omega
  let s0 := eC.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = eC.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr aC.state := hadm.argRegs 0 (by simp [GetBlockRootAtSlot.argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr aC.slot := hadm.argRegs 1 (by simp [GetBlockRootAtSlot.argsList])
  have hx2 : s0.readReg64 (.gpr 2#5) = addr aC.out := hadm.argRegs 2 (by simp [GetBlockRootAtSlot.argsList])
  have hload := hadm.loaded
  have hcanR_slot : s0.mem.canRead (addr aC.slot) 8 = true := by
    apply canRead_of_pointwise; intro j hj; exact hadm.readPerm _ (Or.inr (within_of_add hSlotFit hj))
  have hcanR_sslot : s0.mem.canRead (addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)) 8 = true := by
    apply canRead_of_pointwise; intro j hj; apply hadm.readPerm; left
    have hlt : aC.state + GetBlockRootAtSlot.beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStSlotFit; omega
    rw [addr_add_nat _ j hlt]; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hfetch_at : ∀ mem (hl : eC.prog.CodeLoaded mem) (k : Nat) (hk : k < 18) (ins : Arm64.Instr)
      (hdec : Arm64.decode ((c2Words aC.preset)[k]'(by rw [c2Words_size]; exact hk)) = some ins),
      eC.prog.fetchMem mem (eC.base + BitVec.ofNat 64 (4 * k)) = some ins := by
    intro mem hl k hk ins hdec
    rw [hProg, fetch_word_at eC.base (c2Words aC.preset) mem (hProg ▸ hl) ⟨k, by rw [c2Words_size]; exact hk⟩]
    exact hdec
  -- Step 0: ldr x4, [x1]
  have hf0 : eC.prog.fetchMem s0.mem s0.pc = some c2_i0 := by
    rw [hpc0]; simpa using hfetch_at s0.mem hload 0 (by decide) c2_i0 (c2_dec0 aC.preset)
  let s1 := eC.prog.evalInst c2_i0 s0
  have hs1_eq : s1 = (s0.writeReg64 (.gpr 4#5) (s0.mem.read64 (addr aC.slot))).advancePC := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, c2_i0, execLdr]
    have hea : evalAddrMode s0 (.Offset (.gpr 1#5) 0#64) = (addr aC.slot, none) := by
      simp only [evalAddrMode, hx1, BitVec.add_zero]
    simp only [hea, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hcanR_slot, MemWidth.bytes,
      Arm64.Memory.readSized, State.writeReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = eC.base + 4#64 := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq]; rfl
  have hs1_sp : s1.sp = s0.sp := by rw [hs1_eq]; rfl
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr aC.state := by
    rw [hs1_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs1_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 4#5 2#5 _ (by decide)).trans hx2
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by
    rw [hs1_eq, readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem mC hadm.memory aC.slot, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC aC.slot)]
  -- Step 1: ldr x5, [x0, #0x30]
  have hf1 : eC.prog.fetchMem s1.mem s1.pc = some c2_i1 := by
    rw [hs1_mem, hs1_pc]; exact hfetch_at s0.mem hload 1 (by decide) c2_i1 (c2_dec1 aC.preset)
  let s2 := eC.prog.evalInst c2_i1 s1
  have hEa1 : addr aC.state + 0x30#64 = addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
    unfold Fits at hStSlotFit
    exact addr_add_nat aC.state 0x30 (by
      change aC.state + GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ 2 ^ 64 at hStSlotFit
      unfold GetBlockRootAtSlot.beaconStateSlotOffset at hStSlotFit; omega)
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 5#5) (s0.mem.read64 (addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)))).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, c2_i1, execLdr]
    have hea : evalAddrMode s1 (.Offset (.gpr 0#5) 0x30#64) =
        (addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset), none) := by
      simp only [evalAddrMode, hs1_x0, hEa1]
    simp only [hea, hs1_mem, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hcanR_sslot,
      MemWidth.bytes, Arm64.Memory.readSized, State.writeReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = eC.base + 8#64 := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_eq]; exact hs1_sp
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr aC.state := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 5#5 0#5 _ (by decide)).trans hs1_x0
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr aC.out := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 5#5 2#5 _ (by decide)).trans hs1_x2
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 5#5 4#5 _ (by decide)).trans hs1_x4
  have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)) := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_same _ 5#5 (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem mC hadm.memory _, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC _)]
  -- Step 2: cmp x4, x5
  have hf2 : eC.prog.fetchMem s2.mem s2.pc = some c2_i2 := by
    rw [hs2_mem, hs2_pc]; exact hfetch_at s0.mem hload 2 (by decide) c2_i2 (c2_dec2 aC.preset)
  let s3 := eC.prog.evalInst c2_i2 s2
  have hs3_eq : s3 = (s2.setPState
      (AddWithCarry64 (s2.readReg64 (.gpr 4#5)) (~~~(s2.readReg64 (.gpr 5#5))) true).2).advancePC := by
    dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, c2_i2, execAddSubShift]
    have hsh : shiftVal .W64 (s2.readReg64 (.gpr 5#5)) .LSL 0 = s2.readReg64 (.gpr 5#5) := by
      simp [shiftVal, shift64]
    simp only [Arm64.State.readReg, hsh, evalAddSub_W64_SUBS, Arm64.State.writeReg, Arm64.State.writeReg64]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = eC.base + 12#64 := by rw [hs3_eq, State.advancePC, State.setPState, hs2_pc]; bv_omega
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_eq]; exact hs2_sp
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr aC.state := by rw [hs3_eq, readReg64_advancePC, readReg64_setPState]; exact hs2_x0
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr aC.out := by rw [hs3_eq, readReg64_advancePC, readReg64_setPState]; exact hs2_x2
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by rw [hs3_eq, readReg64_advancePC, readReg64_setPState]; exact hs2_x4
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)) := by
    rw [hs3_eq, readReg64_advancePC, readReg64_setPState]; exact hs2_x5
  have hs3_cs : ConditionHolds .CS s3.pstate =
      decide (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) ≤ u64At mC aC.slot) := by
    rw [hs3_eq]
    dsimp only [ConditionHolds, State.advancePC, State.setPState]
    rw [sub_carry64_c, hs2_x4, hs2_x5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC aC.slot), Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC _)]
  -- Step 3: b.cs +0x34
  have hf3 : eC.prog.fetchMem s3.mem s3.pc = some c2_i3 := by
    rw [hs3_mem, hs3_pc]; exact hfetch_at s0.mem hload 3 (by decide) c2_i3 (c2_dec3 aC.preset)
  have hev0 : eC.mkEvent c2_i0 s0 = ⟨s0.pc, s0.sp, [{ write := false, address := addr aC.slot, bytes := 8 }], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i0, dataAccesses, evalAddrMode, hx1, MemWidth.bytes]
  have hev1 : eC.mkEvent c2_i1 s1 = ⟨s1.pc, s0.sp, [{ write := false, address := addr (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset), bytes := 8 }], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i1, dataAccesses, evalAddrMode, hs1_x0, hEa1, hs1_sp, MemWidth.bytes]
  have hev2 : eC.mkEvent c2_i2 s2 = ⟨s2.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i2, dataAccesses, hs2_sp]
  have hev3 : eC.mkEvent c2_i3 s3 = ⟨s3.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i3, dataAccesses, hs3_sp]
  let run_err_tail (sErr : Arm64.State) (hR : sErr.status = .Running)
      (hPc : sErr.pc = eC.base + 64#64) (hMem : sErr.mem = s0.mem) (hSp : sErr.sp = s0.sp) :
      ∃ fE evE, DWalk eC.prog eC.mkEvent 0 sErr fE evE ∧
        fE.mem = s0.mem ∧ evE.length = 2 ∧
        (evE.flatMap Event.accesses) = [] ∧
        (∀ ev ∈ evE, ev.low = s0.sp) ∧ (∀ ev ∈ evE, ev.target = none) := by
    have hf16 : eC.prog.fetchMem sErr.mem sErr.pc = some c2_i16 := by
      rw [hMem, hPc]; exact hfetch_at s0.mem hload 16 (by decide) c2_i16 (c2_dec16 aC.preset)
    let sE1 := eC.prog.evalInst c2_i16 sErr
    have hsE1_eq : sE1 = (sErr.writeReg64 (.gpr 0#5) 2#64).advancePC := by
      dsimp only [sE1, Arm64.Program.evalInst, execInstWithSvc, c2_i16, execMoveWide]; rfl
    have hsE1_run : sE1.status = .Running := by rw [hsE1_eq]; exact hR
    have hsE1_pc : sE1.pc = eC.base + 68#64 := by
      rw [hsE1_eq]; simp only [State.advancePC, State.writeReg64, hPc]; bv_omega
    have hsE1_mem : sE1.mem = s0.mem := by rw [hsE1_eq]; exact hMem
    have hsE1_sp : sE1.sp = s0.sp := by rw [hsE1_eq]; exact hSp
    have hf17 : eC.prog.fetchMem sE1.mem sE1.pc = some c2_i17 := by
      rw [hsE1_mem, hsE1_pc]; exact hfetch_at s0.mem hload 17 (by decide) c2_i17 (c2_dec17 aC.preset)
    let sE2 := eC.prog.evalInst c2_i17 sE1
    have hsE2_run : sE2.status = .Running := by
      dsimp only [sE2, Arm64.Program.evalInst, execInstWithSvc, c2_i17]; exact hsE1_run
    have hsE2_mem : sE2.mem = s0.mem := hsE1_mem
    have hev16 : eC.mkEvent c2_i16 sErr = ⟨sErr.pc, s0.sp, [], none⟩ := by
      rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i16, dataAccesses, hSp]
    have hev17 : eC.mkEvent c2_i17 sE1 = ⟨sE1.pc, s0.sp, [], none⟩ := by
      rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i17, dataAccesses, hsE1_sp]
    refine ⟨sE2, [eC.mkEvent c2_i16 sErr, eC.mkEvent c2_i17 sE1],
      .step hR hf16 (by decide) (.last hsE1_run hf17 rfl hsE2_run),
      hsE2_mem, rfl, by simp [hev16, hev17], ?_, ?_⟩
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> first | rw [hev16] | rw [hev17]
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> first | rw [hev16] | rw [hev17]
  by_cases hlt : u64At mC aC.slot < u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)
  · have hcs_f : ConditionHolds .CS s3.pstate = false := by rw [hs3_cs]; exact decide_eq_false (by omega)
    let s4 := eC.prog.evalInst c2_i3 s3
    have hs4_eq : s4 = s3.advancePC := by
      dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, c2_i3]
      simp only [hcs_f, Bool.false_eq_true, ↓reduceIte]
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    have hs4_pc : s4.pc = eC.base + 16#64 := by rw [hs4_eq, State.advancePC, hs3_pc]; bv_omega
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_eq]; exact hs3_sp
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr aC.state := by rw [hs4_eq, readReg64_advancePC]; exact hs3_x0
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr aC.out := by rw [hs4_eq, readReg64_advancePC]; exact hs3_x2
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by rw [hs4_eq, readReg64_advancePC]; exact hs3_x4
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)) := by
      rw [hs4_eq, readReg64_advancePC]; exact hs3_x5
    -- Step 4: sub x6, x5, x4
    have hf4 : eC.prog.fetchMem s4.mem s4.pc = some c2_i4 := by
      rw [hs4_mem, hs4_pc]; exact hfetch_at s0.mem hload 4 (by decide) c2_i4 (c2_dec4 aC.preset)
    let s5 := eC.prog.evalInst c2_i4 s4
    have hs5_eq : s5 = (s4.writeReg64 (.gpr 6#5) (s4.readReg64 (.gpr 5#5) - s4.readReg64 (.gpr 4#5))).advancePC := by
      dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, c2_i4, execAddSubShift]
      have hsh : shiftVal .W64 (s4.readReg64 (.gpr 4#5)) .LSL 0 = s4.readReg64 (.gpr 4#5) := by
        simp [shiftVal, shift64]
      simp only [Arm64.State.readReg, hsh, evalAddSub_W64_SUB, State.writeReg]
    have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
    have hs5_pc : s5.pc = eC.base + 20#64 := by rw [hs5_eq]; simp only [State.advancePC, State.writeReg64, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_eq]; exact hs4_mem
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_eq]; exact hs4_sp
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr aC.state := by
      rw [hs5_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 6#5 0#5 _ (by decide)).trans hs4_x0
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr aC.out := by
      rw [hs5_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 6#5 2#5 _ (by decide)).trans hs4_x2
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by
      rw [hs5_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 6#5 4#5 _ (by decide)).trans hs4_x4
    have hs5_x6 : s5.readReg64 (.gpr 6#5) =
        BitVec.ofNat 64 (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot) := by
      rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_same _ 6#5 (by decide), hs4_x5, hs4_x4]
      apply BitVec.eq_of_toNat_eq
      have hst_lt := GetBlockRootAtSlot.u64At_lt mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)
      have hsl_lt := GetBlockRootAtSlot.u64At_lt mC aC.slot
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl_lt, Nat.mod_eq_of_lt hst_lt]
      rw [Nat.mod_eq_of_lt (by omega : u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot < 2 ^ 64)]
      omega
    -- Step 5: cmp x6, #rootsLen
    have hf5 : eC.prog.fetchMem s5.mem s5.pc = some (c2_i5 aC.preset) := by
      rw [hs5_mem, hs5_pc]; exact hfetch_at s0.mem hload 5 (by decide) _ (c2_dec5 aC.preset)
    let s6 := eC.prog.evalInst (c2_i5 aC.preset) s5
    have himm5 : (match aC.preset with
        | .mainnet => (0x002#12 : BitVec 12).zeroExtend 64 <<< 12
        | .minimal => (0x040#12 : BitVec 12).zeroExtend 64) =
        BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by
      cases aC.preset <;> decide
    have hs6_eq : s6 = (s5.setPState (AddWithCarry64 (s5.readReg64 (.gpr 6#5))
        (~~~(BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset))) true).2).advancePC := by
      dsimp only [s6, Arm64.Program.evalInst, execInstWithSvc, c2_i5]
      cases hp : aC.preset
      · have h2 : (0x002#12 : BitVec 12).zeroExtend 64 <<< 12 =
            BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot .mainnet) := by decide
        simp only [execAddSubImm, Arm64.State.readReg, ↓reduceIte, h2, evalAddSub_W64_SUBS, State.writeReg, State.writeReg64]
      · have h40 : (0x040#12 : BitVec 12).zeroExtend 64 =
            BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot .minimal) := by decide
        simp only [execAddSubImm, Arm64.State.readReg, Bool.false_eq_true, ↓reduceIte, h40, evalAddSub_W64_SUBS, State.writeReg, State.writeReg64]
    have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
    have hs6_pc : s6.pc = eC.base + 24#64 := by rw [hs6_eq]; simp only [State.advancePC, State.setPState, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_eq]; exact hs5_mem
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_eq]; exact hs5_sp
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr aC.state := by rw [hs6_eq]; exact hs5_x0
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr aC.out := by rw [hs6_eq]; exact hs5_x2
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC aC.slot) := by rw [hs6_eq]; exact hs5_x4
    have hs6_hi : ConditionHolds .HI s6.pstate =
        decide (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
          u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot) := by
      rw [hs6_eq]
      dsimp only [ConditionHolds, State.advancePC, State.setPState]
      rw [sub_carry64_c, sub_carry64_z, hs5_x6]
      have hdiff_lt : u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot < 2 ^ 64 := by
        have := GetBlockRootAtSlot.u64At_lt mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset); omega
      have hrl_lt : GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset < 2 ^ 64 := by cases aC.preset <;> decide
      have heq_iff : (BitVec.ofNat 64 (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot) =
          BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset)) ↔
          (u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot =
            GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by
        constructor
        · intro h
          have := congrArg BitVec.toNat h
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt, Nat.mod_eq_of_lt hrl_lt] using this
        · intro h; rw [h]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt, Nat.mod_eq_of_lt hrl_lt, heq_iff]
      by_cases h1 : GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset ≤
          u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot <;>
      by_cases h2 : u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot =
          GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <;>
        simp [h1, h2] <;> omega
    -- Step 6: b.hi +0x28
    have hf6 : eC.prog.fetchMem s6.mem s6.pc = some c2_i6 := by
      rw [hs6_mem, hs6_pc]; exact hfetch_at s0.mem hload 6 (by decide) c2_i6 (c2_dec6 aC.preset)
    have hev4 : eC.mkEvent c2_i4 s4 = ⟨s4.pc, s0.sp, [], none⟩ := by
      rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i4, dataAccesses, hs4_sp]
    have hev5 : eC.mkEvent (c2_i5 aC.preset) s5 = ⟨s5.pc, s0.sp, [], none⟩ := by
      rw [hmk]; cases aC.preset <;> simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i5, dataAccesses, hs5_sp]
    have hev6 : eC.mkEvent c2_i6 s6 = ⟨s6.pc, s0.sp, [], none⟩ := by
      rw [hmk]; simp [Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, c2_i6, dataAccesses, hs6_sp]
    by_cases hle : u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot ≤
        GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    · -- Success path (16 steps)
      exact c2_trace_ok eC mC aC hwalk hadm hProg htb hmk hStateFit hOutFit hbounds hload hfetch_at
        s1 s2 s3 s4 s5 s6 hrun0 hs1_run hs2_run hs3_run hs4_run hs5_run hs6_run
        hs6_pc hs6_mem hs6_sp hs6_x0 hs6_x2 hs6_x4 hs6_hi hf0 hf1 hf2 hf3 hf4 hf5 hf6
        rfl rfl rfl rfl rfl rfl hev0 hev1 hev2 hev3 hev4 hev5 hev6 hlt hle
    · -- Error path 2 (9 steps)
      have hhi_t : ConditionHolds .HI s6.pstate = true := by rw [hs6_hi]; exact decide_eq_true (by omega)
      let s7 := eC.prog.evalInst c2_i6 s6
      have hs7_eq : s7 = s6.setPC (s6.pc + 0x28#64) := by
        dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, c2_i6]
        simp only [hhi_t, ↓reduceIte]
      have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
      have hs7_pc : s7.pc = eC.base + 64#64 := by rw [hs7_eq, State.setPC, hs6_pc]; bv_omega
      have hs7_mem : s7.mem = s0.mem := by rw [hs7_eq]; exact hs6_mem
      have hs7_sp : s7.sp = s0.sp := by rw [hs7_eq]; exact hs6_sp
      obtain ⟨fE, evE, hwalkE, hfE_mem, hfE_len, hfE_acc, hfE_sp, hfE_tgt⟩ :=
        run_err_tail s7 hs7_run hs7_pc hs7_mem hs7_sp
      let evsErr2 := [eC.mkEvent c2_i0 s0, eC.mkEvent c2_i1 s1, eC.mkEvent c2_i2 s2,
        eC.mkEvent c2_i3 s3, eC.mkEvent c2_i4 s4, eC.mkEvent (c2_i5 aC.preset) s5, eC.mkEvent c2_i6 s6] ++ evE
      have hd7 : depthAfter c2_i6 (depthAfter (c2_i5 aC.preset) (depthAfter c2_i4 (depthAfter c2_i3
          (depthAfter c2_i2 (depthAfter c2_i1 (depthAfter c2_i0 0)))))) = 0 := by cases aC.preset <;> rfl
      have hwalkErr2 : DWalk eC.prog eC.mkEvent 0 eC.state fE evsErr2 :=
        .step hrun0 hf0 (by decide) (.step hs1_run hf1 (by decide) (.step hs2_run hf2 (by decide) (.step hs3_run hf3 (by decide)
          (.step hs4_run hf4 (by decide) (.step hs5_run hf5 (dwalk_not_ret_zero (c2_not_ret_5 aC.preset))
            (.step hs6_run hf6 (dwalk_not_ret_zero c2_not_ret_6) (hd7.symm ▸ hwalkE)))))))
      obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalkErr2
      have hNoWin : ¬(u64At mC aC.slot < u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
          u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot ≤
            GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := fun h => hle h.2
      refine ⟨fun p => by rw [hfE_mem], fun p hp => by rw [hfE_mem]; exact hp,
        by simp [evsErr2, hlt, hle, hfE_len], ?_, ?_, ?_, ?_⟩
      · simp only [evsErr2, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hfE_acc, List.filter_append, hev0, hev1, hev2, hev3, hev4, hev5, hev6, List.filter_cons, List.filter_nil,
          show (false == false) = true from rfl, ↓reduceIte, hNoWin]
        rfl
      · simp only [evsErr2, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hfE_acc, List.filter_append, hev0, hev1, hev2, hev3, hev4, hev5, hev6, List.filter_cons, List.filter_nil,
          show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, hNoWin]
      · intro ev hev; simp only [evsErr2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hevE
        · rw [hev0]
        · rw [hev1]
        · rw [hev2]
        · rw [hev3]
        · rw [hev4]
        · rw [hev5]
        · rw [hev6]
        · exact hfE_sp ev hevE
      · intro ev hev; simp only [evsErr2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hevE
        · rw [hev0]
        · rw [hev1]
        · rw [hev2]
        · rw [hev3]
        · rw [hev4]
        · rw [hev5]
        · rw [hev6]
        · exact hfE_tgt ev hevE
  · -- Error path 1 (6 steps)
    have hcs_t : ConditionHolds .CS s3.pstate = true := by rw [hs3_cs]; exact decide_eq_true (by omega)
    let s4 := eC.prog.evalInst c2_i3 s3
    have hs4_eq : s4 = s3.setPC (s3.pc + 0x34#64) := by
      dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, c2_i3]
      simp only [hcs_t, ↓reduceIte]
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    have hs4_pc : s4.pc = eC.base + 64#64 := by rw [hs4_eq, State.setPC, hs3_pc]; bv_omega
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_eq]; exact hs3_sp
    obtain ⟨fE, evE, hwalkE, hfE_mem, hfE_len, hfE_acc, hfE_sp, hfE_tgt⟩ :=
      run_err_tail s4 hs4_run hs4_pc hs4_mem hs4_sp
    let evsErr1 := [eC.mkEvent c2_i0 s0, eC.mkEvent c2_i1 s1, eC.mkEvent c2_i2 s2, eC.mkEvent c2_i3 s3] ++ evE
    have hwalkErr1 : DWalk eC.prog eC.mkEvent 0 eC.state fE evsErr1 :=
      .step hrun0 hf0 (by decide) (.step hs1_run hf1 (by decide) (.step hs2_run hf2 (by decide) (.step hs3_run hf3 (by decide) hwalkE)))
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalkErr1
    have hNoWin : ¬(u64At mC aC.slot < u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
        u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot ≤
          GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := fun h => hlt h.1
    refine ⟨fun p => by rw [hfE_mem], fun p hp => by rw [hfE_mem]; exact hp,
      by simp [evsErr1, hlt, hfE_len], ?_, ?_, ?_, ?_⟩
    · simp only [evsErr1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hfE_acc, List.filter_append, hev0, hev1, hev2, hev3, List.filter_cons, List.filter_nil,
        show (false == false) = true from rfl, ↓reduceIte, hNoWin]
      rfl
    · simp only [evsErr1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hfE_acc, List.filter_append, hev0, hev1, hev2, hev3, List.filter_cons, List.filter_nil,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, hNoWin]
    · intro ev hev; simp only [evsErr1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hevE
      · rw [hev0]
      · rw [hev1]
      · rw [hev2]
      · rw [hev3]
      · exact hfE_sp ev hevE
    · intro ev hev; simp only [evsErr1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hevE
      · rw [hev0]
      · rw [hev1]
      · rw [hev2]
      · rw [hev3]
      · exact hfE_tgt ev hevE


/-! ## Caller Composition (`eval_fn`, `equal`, `publicTrace`, `nonVacuity`) -/

private theorem argReg_range_ne (k : Nat) (hk1 : 18 ≤ k) (hk2 : k ≤ 28) :
    BitVec.ofNat 5 k ≠ 0#5 ∧ BitVec.ofNat 5 k ≠ 1#5 ∧ BitVec.ofNat 5 k ≠ 2#5 ∧ BitVec.ofNat 5 k ≠ 30#5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have htn := congrArg BitVec.toNat h <;>
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at htn <;> omega


private theorem not_within_sub24_k (sp0 : BitVec 64) (hsp48 : 48 ≤ sp0.toNat) (k : Nat) (hk : k < 8) :
    ¬Within (sp0 - 16#64).toNat 8 (sp0 - 24#64 + BitVec.ofNat 64 k) := by
  intro hw; unfold Within at hw
  have hto := sp_sub24_add_k_toNat sp0 hsp48 k hk
  have h16 := sp_sub16_toNat sp0 hsp48
  omega

private theorem not_within_sub32_k (sp0 : BitVec 64) (hsp48 : 48 ≤ sp0.toNat) (k : Nat) (hk : k < 8) :
    ¬Within (sp0 - 16#64).toNat 8 (sp0 - 32#64 + BitVec.ofNat 64 k) := by
  intro hw; unfold Within at hw
  have hto := sp_sub32_add_k_toNat sp0 hsp48 k hk
  have h16 := sp_sub16_toNat sp0 hsp48
  omega

private theorem if_t {c : Prop} [Decidable c] {α : Type _} (a b : α) (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem if_f {c : Prop} [Decidable c] {α : Type _} (a b : α) (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private theorem read64_eq_of_bytes (m₁ m₂ : Arm64.Memory) (a : BitVec 64)
    (h : ∀ k < 8, m₁.read8 (a + BitVec.ofNat 64 k) = m₂.read8 (a + BitVec.ofNat 64 k)) :
    m₁.read64 a = m₂.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem step_i7_ldp (prog : Arm64.Program) (s7 : Arm64.State) (sp0 va vc : BitVec 64)
    (hsp : s7.sp = sp0 - 48#64)
    (hspAl : checkAddrSPAligned s7 (.Offset .sp 16#64) = true)
    (hcrA : s7.mem.canRead (sp0 - 32#64) 8 = true)
    (hcrB : s7.mem.canRead (sp0 - 24#64) 8 = true)
    (hrA : s7.mem.read64 (sp0 - 32#64) = va)
    (hrB : s7.mem.read64 (sp0 - 24#64) = vc) :
    prog.evalInst i7 s7 = ((s7.writeReg64 (.gpr 0#5) va).writeReg64 (.gpr 2#5) vc).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, i7, execLdp]
  have hea : evalAddrMode s7 (.Offset .sp 16#64) = (sp0 - 32#64, none) := by
    simp only [evalAddrMode, State.readReg64, hsp, sp_sub48_add16]
  have hsub8 : sp0 - 32#64 + 8#64 = sp0 - 24#64 := sp_sub32_add8 sp0
  simp only [hspAl, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
    hsub8, hcrA, hcrB, Bool.and_self, Arm64.Memory.readSized, State.writeReg, hrA, hrB]

private theorem run_epilogue_fn (e : Contract.Env) (c1Base c2Base : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base))
    (hMkEv : e.mkEvent = mkEv)
    (hfetchAt : ∀ (idx : Fin 12) mem, (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
        Arm64.decode ((linkedArr e.base c1Base c2Base)[idx.val]'(by simp [linkedArr])))
    (s0 s1 sEnd : Arm64.State) (hs0_eq : s0 = e.state)
    (hsp48 : 48 ≤ e.state.sp.toNat) (hsp16 : e.state.sp.toNat % 16 = 0)
    (hcr_off : ∀ off : Nat, off + 8 ≤ 48 → s0.mem.canRead (s0.sp - 48#64 + BitVec.ofNat 64 off) 8 = true)
    (hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))
    (hRunE : sEnd.status = .Running)
    (hPcE : sEnd.pc = e.base + 40#64) (hSpE : sEnd.sp = s0.sp - 48#64)
    (hLoadE : e.prog.CodeLoaded sEnd.mem)
    (hPermE : ∀ p, sEnd.mem.perm p = s0.mem.perm p)
    (hLazyE : ∀ p, s0.mem.isLazyFree p = false → sEnd.mem.isLazyFree p = false)
    (hStkSave : ∀ j < 16, sEnd.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) =
        s1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j)) :
    ∃ fF evE,
      DWalk e.prog e.mkEvent 0 sEnd fF evE ∧
      fF.status = .Running ∧ fF.pc = Contract.ret e ∧ fF.sp = s0.sp ∧ fF.mem = sEnd.mem ∧
      fF.readReg64 (argReg 0) = sEnd.readReg64 (argReg 0) ∧
      fF.readReg64 (argReg 29) = s0.readReg64 (argReg 29) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → fF.readReg64 (argReg k) = sEnd.readReg64 (argReg k)) ∧
      evE.length = 2 ∧
      (evE.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := s0.sp - 48#64, bytes := 8 },
         { write := false, address := s0.sp - 40#64, bytes := 8 }] ∧
      (evE.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
      (∀ ev ∈ evE, ev.low = s0.sp - 48#64 ∨ ev.low = s0.sp) ∧
      (∀ ev ∈ evE, ev.target = none) := by
  have hf10 : e.prog.fetchMem sEnd.mem sEnd.pc = some i10 := by
    rw [hPcE]; have hf := hfetchAt ⟨10, by omega⟩ sEnd.mem (hProg ▸ hLoadE); simpa [linkedArr, dec10] using hf
  have hspAlE : checkAddrSPAligned sEnd (.PostIndex .sp 48#64) = true := by
    dsimp only [checkAddrSPAligned, AddrMode.baseReg, Arm64.State.spAligned]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hto : sEnd.sp.toNat = e.state.sp.toNat - 48 := by
      rw [hSpE, hs0_eq]; exact sp_sub48_toNat e.state.sp hsp48
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hto,
      show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  have hcrE0 : sEnd.mem.canRead (s0.sp - 48#64) 8 = true := by
    rw [canRead_of_perm_mono hPermE hLazyE]; simpa using hcr_off 0 (by omega)
  have hcrE1 : sEnd.mem.canRead (s0.sp - 40#64) 8 = true := by
    rw [canRead_of_perm_mono hPermE hLazyE]
    have ha : s0.sp - 40#64 = s0.sp - 48#64 + 8#64 := sp_sub40_eq s0.sp
    rw [ha]; exact hcr_off 8 (by omega)
  have hReadX29 : sEnd.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    have hr : sEnd.mem.read64 (s0.sp - 48#64) = s1.mem.read64 (s0.sp - 48#64) :=
      read64_eq_of_bytes _ _ _ (fun k hk => hStkSave k (by omega))
    have hr' : ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
        (s0.sp - 40#64) (s0.readReg64 (argReg 30))).read64 (s0.sp - 48#64) =
        (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).read64 (s0.sp - 48#64) :=
      read64_eq_of_bytes _ _ _ (fun k hk =>
        read8_write64_ne_of_forall _ _ _ _ (fun j hj => sp_sub48_ne_sub40 s0.sp k j hk hj))
    rw [hr, hs1_mem_eq, hr', read64_write64]
  have hReadX30 : sEnd.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    have hr : sEnd.mem.read64 (s0.sp - 40#64) = s1.mem.read64 (s0.sp - 40#64) :=
      read64_eq_of_bytes _ _ _ (fun k hk => by
        have heq : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (8 + k) := sp_sub40_add_eq s0.sp k
        rw [heq]; exact hStkSave (8 + k) (by omega))
    rw [hr, hs1_mem_eq, read64_write64]
  let s10' := e.prog.evalInst i10 sEnd
  have hs10_eq : s10' = (((sEnd.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5)
      (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    dsimp only [s10', Arm64.Program.evalInst, execInstWithSvc, i10, execLdp]
    have hea : evalAddrMode sEnd (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp only [evalAddrMode, State.readReg64, hSpE, sp_sub48_add48]
    have hsub8 : s0.sp - 48#64 + 8#64 = s0.sp - 40#64 := (sp_sub40_eq s0.sp).symm
    simp only [hspAlE, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hcrE0, hcrE1, Arm64.Memory.readSized]
    rw [hReadX29, hReadX30]; rfl
  have hs10_run : s10'.status = .Running := by rw [hs10_eq]; exact hRunE
  have hs10_pc : s10'.pc = e.base + 44#64 := by rw [hs10_eq]; simp only [State.advancePC, State.writeReg64, hPcE, add_40_4_eq]
  have hs10_mem : s10'.mem = sEnd.mem := by rw [hs10_eq]; rfl
  have hs10_sp : s10'.sp = s0.sp := by rw [hs10_eq]; rfl
  have hf11 : e.prog.fetchMem s10'.mem s10'.pc = some i11 := by
    rw [hs10_mem, hs10_pc]; have hf := hfetchAt ⟨11, by omega⟩ sEnd.mem (hProg ▸ hLoadE); simpa [linkedArr, dec11] using hf
  let s11' := e.prog.evalInst i11 s10'
  have hs11_eq : s11' = s10'.setPC (s0.readReg64 (argReg 30)) := by
    dsimp only [s11', Arm64.Program.evalInst, execInstWithSvc, i11]
    have hlr : s10'.readReg64 (.gpr 30#5) = s0.readReg64 (argReg 30) := by
      rw [hs10_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
    rw [hlr]
  have hs11_run : (e.prog.evalInst i11 s10').status = .Running := by
    show s11'.status = .Running; rw [hs11_eq]; exact hs10_run
  have hev10 : e.mkEvent i10 sEnd = ⟨sEnd.pc, s0.sp - 48#64,
      [{ write := false, address := s0.sp - 48#64, bytes := 8 },
       { write := false, address := s0.sp - 40#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEv, i10, dataAccesses, evalAddrMode, State.readReg64, hSpE, (sp_sub40_eq s0.sp).symm]
  have hev11 : e.mkEvent i11 s10' = ⟨s10'.pc, s0.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, i11, dataAccesses, hs10_sp]
  refine ⟨s11', [e.mkEvent i10 sEnd, e.mkEvent i11 s10'],
    .step hRunE hf10 (by decide) (.last hs10_run hf11 rfl hs11_run),
    hs11_run, by rw [hs11_eq, hs0_eq]; rfl, by rw [hs11_eq]; exact hs10_sp,
    by rw [hs11_eq]; exact hs10_mem, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hs11_eq, readReg64_setPC, hs10_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)).trans
      ((writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)).trans (by simp [State.writeReg64, State.readReg64, argReg]))
  · rw [hs11_eq, readReg64_setPC, hs10_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)).trans (writeReg64_readReg64_same _ 29#5 (by decide) _)
  · intro k hk1 hk2
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [hs11_eq, readReg64_setPC, hs10_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 _ _ hne30).trans
      ((writeReg64_readReg64_diff _ 29#5 _ _ hne29).trans (by simp [State.writeReg64, State.readReg64, argReg]))
  · simp only [hev10, hev11, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, show (false == false) = true from rfl, ↓reduceIte]
  · simp only [hev10, hev11, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · left; rw [hev10]
    · right; rw [hev11]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> first | rw [hev10] | rw [hev11]

private theorem status_and_result_helper (m : Lantern.Reference.Memory) (a : Args)
    (s10 fc2 fF : Arm64.State) (slotAddr slotVal : Nat)
    (c2Args : GetBlockRootAtSlot.Args) (hc2Args : c2Args = ⟨a.preset, a.state, slotAddr, a.out⟩)
    (eC2 : Contract.Env) (evsC2 : List Event)
    (hGC2 : c2Spec.Guarantees .arm64 Lantern.ARM64.lantern_get_block_root_at_slot.stepBound (Contract.stack eC2) s10.mem.read8 c2Args (project eC2 fc2 evsC2))
    (hfF_x0 : fF.readReg64 (argReg 0) = fc2.readReg64 (argReg 0))
    (hfF_mem : fF.mem = fc2.mem)
    (hRefSome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hSlotEq : u64At s10.mem.read8 slotAddr = slotVal)
    (hStateMemEq : ∀ p, Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset) p → s10.mem.read8 p = m p)
    (hOutMemEq : ∀ p, Within a.out 32 p → s10.mem.read8 p = m p)
    (hStateFit : Fits a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset))
    (hOutFit : Fits a.out 32)
    (hwin_iff : inSlotWindow m a.preset a.state slotVal ↔ GetBlockRootAtSlot.inWindow s10.mem.read8 c2Args) :
    (fF.readReg64 (argReg 0)).toNat = (if inSlotWindow m a.preset a.state slotVal then 0 else 2) ∧
    GetBlockRoot.result m a ((fF.readReg64 (argReg 0)).toNat) (fun p => fF.mem.read8 p) := by
  have hres2 : GetBlockRootAtSlot.result s10.mem.read8 c2Args (fc2.readReg64 (argReg 0)).toNat (fun p => fc2.mem.read8 p) := by
    have h := hGC2.result
    dsimp only [c2Spec, GetBlockRootAtSlot.spec, project] at h
    with_reducible
      exact h
  refine ⟨?_, ?_⟩
  · rw [hfF_x0]
    by_cases hwin : inSlotWindow m a.preset a.state slotVal
    · have hwinC := hwin_iff.mp hwin
      have hres2' : (fc2.readReg64 (argReg 0)).toNat = Status.OK ∧
          HoldsBytes (fun p => fc2.mem.read8 p) c2Args.out (GetBlockRootAtSlot.blockRootBytes s10.mem.read8 c2Args) := by
        with_reducible
          exact (GetBlockRootAtSlot.result_ok_iff s10.mem.read8 c2Args
            (fc2.readReg64 (argReg 0)).toNat (fun p => fc2.mem.read8 p) hwinC).mp hres2
      simp only [hwin, ↓reduceIte]; exact hres2'.1
    · have hnotC : ¬GetBlockRootAtSlot.inWindow s10.mem.read8 c2Args := fun hw => hwin (hwin_iff.mpr hw)
      have hres2' : (fc2.readReg64 (argReg 0)).toNat = Status.INVALID_BLOCK_ROOT_SLOT ∧
          SameBytes s10.mem.read8 (fun p => fc2.mem.read8 p) c2Args.out 32 := by
        with_reducible
          exact (GetBlockRootAtSlot.result_err_iff s10.mem.read8 c2Args
            (fc2.readReg64 (argReg 0)).toNat (fun p => fc2.mem.read8 p) hnotC).mp hres2
      simp only [hwin, ↓reduceIte]; exact hres2'.1
  · have hmemEq : (fun p => fF.mem.read8 p) = (fun p => fc2.mem.read8 p) := by
      funext p; exact hfF_mem ▸ rfl
    rw [hfF_x0, hmemEq]
    have hres2' : GetBlockRootAtSlot.result s10.mem.read8 ⟨a.preset, a.state, slotAddr, a.out⟩
        (fc2.readReg64 (argReg 0)).toNat (fun p => fc2.mem.read8 p) := by
      rw [← hc2Args]
      with_reducible
        exact hres2
    with_reducible
      exact GetBlockRoot.result_of_getBlockRootAtSlot m s10.mem.read8 (fun p => fc2.mem.read8 p) a slotAddr slotVal
        (fc2.readReg64 (argReg 0)).toNat hRefSome hSlotEq hStateMemEq hOutMemEq hStateFit hOutFit hres2'

private theorem eval_nonoverflow_tail (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hBaseAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hMkEv : e.mkEvent = mkEv)
    (c1Base c2Base : BitVec 64)
    (hName1 : e.calleeName c1Base = "lantern_compute_start_slot_at_epoch")
    (hName2 : e.calleeName c2Base = "lantern_get_block_root_at_slot")
    (hStateFit : Fits a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset))
    (hEpochFit : Fits a.epoch 8)
    (hOutFit : Fits a.out 32)
    (s0 s1 s2 s3 s4 s5 s6 fc1 s7 s8 s9 s10 fc2 fF : Arm64.State)
    (hs0_eq : s0 = e.state)
    (hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j))
    (hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p)
    (hs6_mem : s6.mem = s3.mem)
    (hs6_sp : s6.sp = s0.sp - 48#64)
    (hs6_saved : ∀ k, 18 ≤ k → k ≤ 28 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k))
    (slotAddr : Nat)
    (hSlotFit : Fits slotAddr 8)
    (hSlotInStack : ∀ j < 8, stack e (addr slotAddr + BitVec.ofNat 64 j))
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 : Arm64.Instr)
    (hs1_sp : s1.sp = s0.sp - 48#64) (hs2_sp : s2.sp = s0.sp - 48#64)
    (hs3_sp : s3.sp = s0.sp - 48#64) (hs4_sp : s4.sp = s0.sp - 48#64) (hs5_sp : s5.sp = s0.sp - 48#64)
    (ha0 : (e.mkEvent i0 s0).accesses = [{ write := true, address := s0.sp - 48#64, bytes := 8 },
      { write := true, address := s0.sp - 40#64, bytes := 8 }])
    (ha1 : (e.mkEvent i1 s1).accesses = [])
    (ha2 : (e.mkEvent i2 s2).accesses = [{ write := true, address := s0.sp - 32#64, bytes := 8 },
      { write := true, address := s0.sp - 24#64, bytes := 8 }])
    (ha3 : (e.mkEvent i3 s3).accesses = [])
    (ha4 : (e.mkEvent i4 s4).accesses = [])
    (ha5 : (e.mkEvent i5 s5).accesses = [])
    (ha6 : (e.mkEvent i6 fc1).accesses = [])
    (ha7 : (e.mkEvent i7 s7).accesses = [{ write := false, address := s0.sp - 32#64, bytes := 8 },
      { write := false, address := s0.sp - 24#64, bytes := 8 }])
    (ha8 : (e.mkEvent i8 s8).accesses = [])
    (ha9 : (e.mkEvent i9 s9).accesses = [])
    (ht0 : (e.mkEvent i0 s0).target = none)
    (ht1 : (e.mkEvent i1 s1).target = none)
    (ht2 : (e.mkEvent i2 s2).target = none)
    (ht3 : (e.mkEvent i3 s3).target = none)
    (ht4 : (e.mkEvent i4 s4).target = none)
    (ht5 : (e.mkEvent i5 s5).target = some c1Base)
    (ht6 : (e.mkEvent i6 fc1).target = none)
    (ht7 : (e.mkEvent i7 s7).target = none)
    (ht8 : (e.mkEvent i8 s8).target = none)
    (ht9 : (e.mkEvent i9 s9).target = some c2Base)
    (eC1 : Contract.Env) (c1Args : ComputeStartSlotAtEpoch.Args)
    (hc1Args : c1Args = ⟨a.preset, a.epoch, slotAddr⟩)
    (heC1_state : eC1.state = s6)
    (evsC1 evsC1_mk : List Event)
    (hGC1_res : c1Spec.result s6.mem.read8 c1Args (project eC1 fc1 evsC1).status (project eC1 fc1 evsC1).after)
    (hRetC1 : Contract.Returned eC1 fc1)
    (hLenC1 : evsC1.length = (if (u64At s6.mem.read8 c1Args.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit c1Args.preset = 0 then 7 else 5))
    (hReadsC1 : (evsC1.flatMap Event.accesses).filter (fun da => da.write == false) = [{ write := false, address := addr c1Args.epoch, bytes := 8 }])
    (hWritesC1 : (evsC1.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if (u64At s6.mem.read8 c1Args.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit c1Args.preset = 0 then
        [{ write := true, address := addr c1Args.out, bytes := 8 }] else []))
    (hLowC1 : ∀ ev ∈ evsC1, ev.low = eC1.state.sp)
    (hfc1_sp : fc1.sp = s0.sp - 48#64)
    (hfc1_mem_outside : ∀ p, ¬Within slotAddr 8 p → fc1.mem.read8 p = s6.mem.read8 p)
    (hEpochFitAddr : u64At s6.mem.read8 a.epoch = u64At m a.epoch)
    (hnoOv : (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0)
    (hov : ¬((u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0))
    (hs7_sp : s7.sp = s0.sp - 48#64) (_hs7_mem : s7.mem = fc1.mem)
    (hs8_sp : s8.sp = s0.sp - 48#64)
    (hs9_sp : s9.sp = s0.sp - 48#64)
    (hs10_sp : s10.sp = s0.sp - 48#64) (hs10_mem : s10.mem = fc1.mem)
    (hs10_saved : ∀ k, 18 ≤ k → k ≤ 28 → s10.readReg64 (argReg k) = fc1.readReg64 (argReg k))
    (c2Args : GetBlockRootAtSlot.Args) (hc2Args : c2Args = ⟨a.preset, a.state, slotAddr, a.out⟩)
    (eC2 : Contract.Env) (heC2_sp : eC2.state = s10)
    (evsC2 evsC2_mk : List Event)
    (hGC2 : c2Spec.Guarantees .arm64 Lantern.ARM64.lantern_get_block_root_at_slot.stepBound (Contract.stack eC2) s10.mem.read8 c2Args (project eC2 fc2 evsC2))
    (hRetC2 : Contract.Returned eC2 fc2)
    (hLenC2 : evsC2.length =
      (if ¬(u64At s10.mem.read8 c2Args.slot < u64At s10.mem.read8 (c2Args.state + GetBlockRootAtSlot.beaconStateSlotOffset)) then 6
       else if GetBlockRootAtSlot.inWindow s10.mem.read8 c2Args then 16 else 9))
    (hReadsC2 : (evsC2.flatMap Event.accesses).filter (fun da => da.write == false) =
      ([{ write := false, address := addr c2Args.slot, bytes := 8 },
        { write := false, address := addr (c2Args.state + GetBlockRootAtSlot.beaconStateSlotOffset), bytes := 8 }] ++
       if GetBlockRootAtSlot.inWindow s10.mem.read8 c2Args then
         [{ write := false, address := addr (c2Args.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At s10.mem.read8 c2Args.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot c2Args.preset)), bytes := 8 },
          { write := false, address := addr (c2Args.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At s10.mem.read8 c2Args.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot c2Args.preset) + 8), bytes := 8 },
          { write := false, address := addr (c2Args.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At s10.mem.read8 c2Args.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot c2Args.preset) + 16), bytes := 8 },
          { write := false, address := addr (c2Args.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At s10.mem.read8 c2Args.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot c2Args.preset) + 24), bytes := 8 }]
       else []))
    (hWritesC2 : (evsC2.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if GetBlockRootAtSlot.inWindow s10.mem.read8 c2Args then
        [{ write := true, address := addr c2Args.out, bytes := 8 },
         { write := true, address := addr (c2Args.out + 8), bytes := 8 },
         { write := true, address := addr (c2Args.out + 16), bytes := 8 },
         { write := true, address := addr (c2Args.out + 24), bytes := 8 }]
       else []))
    (hLowC2 : ∀ ev ∈ evsC2, ev.low = eC2.state.sp)
    (hfc2_mem_outside : ∀ p, ¬Within a.out 32 p → fc2.mem.read8 p = s10.mem.read8 p)
    (evE : List Event)
    (hfF_pc : fF.pc = Contract.ret e)
    (hfF_sp : fF.sp = s0.sp)
    (hfF_mem : fF.mem = fc2.mem)
    (hfF_x0 : fF.readReg64 (argReg 0) = fc2.readReg64 (argReg 0))
    (hfF_x29 : fF.readReg64 (argReg 29) = s0.readReg64 (argReg 29))
    (hfF_saved : ∀ k, 18 ≤ k → k ≤ 28 → fF.readReg64 (argReg k) = fc2.readReg64 (argReg k))
    (hevE_len : evE.length = 2)
    (hevE_r : (evE.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s0.sp - 48#64, bytes := 8 },
       { write := false, address := s0.sp - 40#64, bytes := 8 }])
    (hevE_w : (evE.flatMap Event.accesses).filter (fun da => da.write == true) = [])
    (hevE_low : ∀ ev ∈ evE, ev.low = s0.sp - 48#64 ∨ ev.low = s0.sp)
    (hevE_tgt : ∀ ev ∈ evE, ev.target = none)
    (hLenC2_eq : evsC2_mk.length = evsC2.length)
    (hAccC2_eq : evsC2_mk.flatMap Event.accesses = evsC2.flatMap Event.accesses)
    (hTgtC2_mk : ∀ ev ∈ evsC2_mk, ev.target = none)
    (hLowC2_eq : evsC2_mk.map Event.low = evsC2.map Event.low)
    (hLenC1_eq : evsC1_mk.length = evsC1.length)
    (hAccC1_eq : evsC1_mk.flatMap Event.accesses = evsC1.flatMap Event.accesses)
    (hTgtC1_mk : ∀ ev ∈ evsC1_mk, ev.target = none)
    (hLowC1_eq : evsC1_mk.map Event.low = evsC1.map Event.low)
    (pfxEvs midEvs evs : List Event)
    (hpfxEvs : pfxEvs = [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5])
    (hmidEvs : midEvs = [e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8, e.mkEvent i9 s9])
    (hevs_def : evs = pfxEvs ++ evsC1_mk ++ midEvs ++ evsC2_mk ++ evE)
    (hwFull : DWalk e.prog e.mkEvent 0 e.state fF evs) :
    let ov := (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0
    let slotVal := (u64At m a.epoch) * (2 ^ ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset)
    let stSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let inWin := slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e f ∧
      (Contract.project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         if ov then [] else
           (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           if inWin then
             (List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)
           else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      (Contract.project e f evs).writes =
        (if !ov ∧ inWin then
          (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)
         else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      (Contract.project e f evs).calls =
        (if ov then ["lantern_compute_start_slot_at_epoch"]
        else ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]) ∧
      evs.length = stepBound m a := by
  subst hs0_eq
  let slotVal := (u64At m a.epoch) * (2 ^ ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset)
  have hRefSome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal := by
    rw [ComputeStartSlotAtEpoch.ref_eq_if a.preset (u64At m a.epoch) (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)]; simp only [hnoOv, ↓reduceIte]
    simp [slotVal, Nat.shiftLeft_eq]
  have hSlotEq : u64At s10.mem.read8 slotAddr = slotVal := by
    have hres1 := hGC1_res
    rw [hc1Args] at hres1
    dsimp only [c1Spec, ComputeStartSlotAtEpoch.spec, Contract.project] at hres1
    rw [hEpochFitAddr, ComputeStartSlotAtEpoch.ref_eq_if a.preset (u64At m a.epoch) (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)] at hres1; simp only [hnoOv, ↓reduceIte] at hres1
    simpa [hs10_mem, slotVal, Nat.shiftLeft_eq] using hres1.2.2
  have hStateMemEq : ∀ p, Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset) p →
      s10.mem.read8 p = m p := by
    intro p hp
    have hnst : ¬stack e p := fun hst => (hBaseAdm.stackApart _ hst).2.1 (Or.inl hp)
    have hnsl : ¬Within slotAddr 8 p := fun hw => hnst (by
      obtain ⟨j, hj, rfl⟩ : ∃ j < 8, p = addr slotAddr + BitVec.ofNat 64 j := by
        refine ⟨p.toNat - slotAddr, by unfold Within at hw; omega, ?_⟩
        apply BitVec.eq_of_toNat_eq; unfold Within at hw
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : p.toNat - slotAddr < 2 ^ 64)]; omega
      exact hSlotInStack j hj)
    rw [hs10_mem, hfc1_mem_outside p hnsl, hs6_mem, hs3_mem_outside p hnst, hBaseAdm.memory p]
  have hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset ∧
      GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hStSlotEq : u64At s10.mem.read8 (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) =
      u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
    apply readLE_eq_of_pointwise; intro j hj
    apply hStateMemEq
    have hlt : a.state + GetBlockRootAtSlot.beaconStateSlotOffset + j < 2 ^ 64 := by
      unfold Fits at hStateFit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hOutMemEq : ∀ p, Within a.out 32 p → s10.mem.read8 p = m p := by
    intro p hp
    have hnst : ¬stack e p := fun hst => (hBaseAdm.stackApart _ hst).2.2 hp
    have hnsl : ¬Within slotAddr 8 p := fun hw => hnst (by
      obtain ⟨j, hj, rfl⟩ : ∃ j < 8, p = addr slotAddr + BitVec.ofNat 64 j := by
        refine ⟨p.toNat - slotAddr, by unfold Within at hw; omega, ?_⟩
        apply BitVec.eq_of_toNat_eq; unfold Within at hw
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : p.toNat - slotAddr < 2 ^ 64)]; omega
      exact hSlotInStack j hj)
    rw [hs10_mem, hfc1_mem_outside p hnsl, hs6_mem, hs3_mem_outside p hnst, hBaseAdm.memory p]
  have hwin_iff : inSlotWindow m a.preset a.state slotVal ↔
      GetBlockRootAtSlot.inWindow s10.mem.read8 c2Args := by
    dsimp only [inSlotWindow, GetBlockRootAtSlot.inWindow]; rw [hc2Args, hSlotEq, hStSlotEq]
  obtain ⟨hStatusVal, hResFinal⟩ :=
    status_and_result_helper m a s10 fc2 fF slotAddr slotVal c2Args hc2Args eC2 evsC2 hGC2
      hfF_x0 hfF_mem hRefSome hSlotEq hStateMemEq hOutMemEq hStateFit hOutFit hwin_iff
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fF.mem.read8 p = m p := by
    intro p hnw hnst
    have hnsl : ¬Within slotAddr 8 p := fun hw => hnst (by
      obtain ⟨j, hj, rfl⟩ : ∃ j < 8, p = addr slotAddr + BitVec.ofNat 64 j := by
        refine ⟨p.toNat - slotAddr, by unfold Within at hw; omega, ?_⟩
        apply BitVec.eq_of_toNat_eq; unfold Within at hw
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : p.toNat - slotAddr < 2 ^ 64)]; omega
      exact hSlotInStack j hj)
    rw [hfF_mem, hfc2_mem_outside p hnw, hs10_mem, hfc1_mem_outside p hnsl, hs6_mem, hs3_mem_outside p hnst, hBaseAdm.memory p]
  have hRet : Contract.Returned e fF := by
    refine ⟨hfF_pc, hfF_sp, ?_, ?_⟩
    · intro k hk1 hk2
      rcases (by omega : k = 29 ∨ (19 ≤ k ∧ k ≤ 28)) with rfl | ⟨hk1', hk2'⟩
      · exact hfF_x29
      · rw [hfF_saved k (by omega) hk2', hRetC2.2.2.1 k hk1 hk2, heC2_sp, hs10_saved k (by omega) hk2',
          hRetC1.2.2.1 k hk1 hk2, heC1_state, hs6_saved k (by omega) hk2']
    · rw [hfF_saved 18 (by omega) (by omega), hRetC2.2.2.2, heC2_sp, hs10_saved 18 (by omega) (by omega),
        hRetC1.2.2.2, heC1_state, hs6_saved 18 (by omega) (by omega)]
  have hReadsC1_f : (evsC1_mk.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr a.epoch, bytes := 8 }] := by rw [hAccC1_eq, hReadsC1, hc1Args]
  have hWritesC1_f : (evsC1_mk.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := addr slotAddr, bytes := 8 }] := by
    rw [hc1Args] at hWritesC1
    rw [hAccC1_eq, hWritesC1]
    have hz0 : (u64At s6.mem.read8 a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 := by
      rw [hEpochFitAddr]; exact hnoOv
    simp only [hz0, ↓reduceIte]
  have hReadsC2_f : (evsC2_mk.flatMap Event.accesses).filter (fun da => da.write == false) =
      ([{ write := false, address := addr slotAddr, bytes := 8 },
        { write := false, address := addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset), bytes := 8 }] ++
       if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
           u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
             GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
         [{ write := false, address := addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)), bytes := 8 },
          { write := false, address := addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 8), bytes := 8 },
          { write := false, address := addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 16), bytes := 8 },
          { write := false, address := addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 24), bytes := 8 }]
       else []) := by rw [hAccC2_eq, hReadsC2, hc2Args]; dsimp only [GetBlockRootAtSlot.inWindow]; simp only [hSlotEq, hStSlotEq]
  have hWritesC2_f : (evsC2_mk.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
           u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
             GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
        [{ write := true, address := addr a.out, bytes := 8 },
         { write := true, address := addr (a.out + 8), bytes := 8 },
         { write := true, address := addr (a.out + 16), bytes := 8 },
         { write := true, address := addr (a.out + 24), bytes := 8 }]
       else []) := by rw [hAccC2_eq, hWritesC2, hc2Args]; dsimp only [GetBlockRootAtSlot.inWindow]; simp only [hSlotEq, hStSlotEq]
  have hSF_48 : ((List.range 8).map (fun j => e.state.sp - 48#64 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro q hq
    simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
    simp [hstackIn j (by omega)]
  have hSF_40 : ((List.range 8).map (fun j => e.state.sp - 40#64 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro q hq
    simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
    rw [sp_sub40_add_j_eq]; simp [hstackIn (8 + j) (by omega)]
  have hSF_32 : ((List.range 8).map (fun j => e.state.sp - 32#64 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro q hq
    simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
    rw [sp_sub32_add_j_eq]; simp [hstackIn (16 + j) (by omega)]
  have hSF_24 : ((List.range 8).map (fun j => e.state.sp - 24#64 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro q hq
    simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
    rw [sp_sub24_add_j_eq]; simp [hstackIn (24 + j) (by omega)]
  have hStackFilt_slot : ((List.range 8).map (fun j => addr slotAddr + BitVec.ofNat 64 j)).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro q hq
    simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
    simp [hSlotInStack j hj]
  have hReadsEq : dataBytes e false evs =
      ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
       if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
           u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
             GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
         (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 24) + BitVec.ofNat 64 j)
       else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    dsimp only [dataBytes]; rw [hevs_def, hpfxEvs, hmidEvs]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append, List.filter_cons, List.filter_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9,
      show (false == false) = true from rfl, show (true == false) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, hReadsC1_f, hReadsC2_f, hevE_r]
    simp only [DataAccess.addresses, List.nil_append, List.append_nil,
      hSF_48, hSF_40, hSF_32, hSF_24, hStackFilt_slot]
    split <;> simp [DataAccess.addresses, List.filter_append, List.append_assoc]
  have hWritesEq : dataBytes e true evs =
      (if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
           u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
             GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
        (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)
       else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    dsimp only [dataBytes]; rw [hevs_def, hpfxEvs, hmidEvs]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append, List.filter_cons, List.filter_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9,
      show (false == true) = false from rfl, show (true == true) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, hWritesC1_f, hWritesC2_f, hevE_w]
    simp only [DataAccess.addresses, List.nil_append, List.append_nil,
      hSF_48, hSF_40, hSF_32, hSF_24, hStackFilt_slot]
    split <;> simp [DataAccess.addresses, List.filter_append, List.append_assoc]
  have hCallsEq : calls e evs = ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"] := by
    have htC1' : evsC1_mk.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC1_mk ev hev]
    have htC2' : evsC2_mk.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC2_mk ev hev]
    have htE' : evE.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hevE_tgt ev hev]
    dsimp only [calls]; rw [hevs_def, hpfxEvs, hmidEvs]
    simp [List.filterMap_append, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, htC1', htC2', htE', hName1, hName2]
  have hStepsEq : evs.length = stepBound m a := by
    dsimp only [stepBound]; rw [hevs_def, hpfxEvs, hmidEvs]
    have hlC1 : evsC1_mk.length = 7 := by
      rw [hc1Args] at hLenC1
      rw [hLenC1_eq, hLenC1]
      have hz0 : (u64At s6.mem.read8 a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 := by
        rw [hEpochFitAddr]; exact hnoOv
      simp only [hz0, ↓reduceIte]
    have hlC2 : evsC2_mk.length =
        (if ¬(slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)) then 6
         else if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
           u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
             GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then 16 else 9) := by
      rw [hLenC2_eq, hLenC2, hc2Args]; dsimp only [GetBlockRootAtSlot.inWindow]; simp only [hSlotEq, hStSlotEq]
    rw [if_f _ _ hov]
    simp only [List.length_append, List.length_cons, List.length_nil, hlC1, hlC2, hevE_len]
    split
    · omega
    · split <;> omega
  have hStackLe : stackUse e evs ≤ 48 := by
    apply stackUse_le_of_all; intro ev hev
    have hlowC1 : ∀ ev' ∈ evsC1_mk, (e.state.sp - ev'.low).toNat ≤ 48 := by
      intro ev' hev'
      have hm : ev'.low ∈ evsC1.map Event.low := by rw [← hLowC1_eq]; exact List.mem_map_of_mem hev'
      obtain ⟨evC, hevC, hEq⟩ := List.mem_map.mp hm
      rw [← hEq, hLowC1 evC hevC]; rw [heC1_state, hs6_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    have hlowC2 : ∀ ev' ∈ evsC2_mk, (e.state.sp - ev'.low).toNat ≤ 48 := by
      intro ev' hev'
      have hm : ev'.low ∈ evsC2.map Event.low := by rw [← hLowC2_eq]; exact List.mem_map_of_mem hev'
      obtain ⟨evC, hevC, hEq⟩ := List.mem_map.mp hm
      rw [← hEq, hLowC2 evC hevC]; rw [heC2_sp, hs10_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    rw [hevs_def, hpfxEvs, hmidEvs] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ((((rfl | rfl | rfl | rfl | rfl | rfl) | hevC1) | (rfl | rfl | rfl | rfl)) | hevC2) | hevE
    · rw [hMkEv]; dsimp only [mkEv]; rw [sub_self_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s1.sp).toNat ≤ 48; rw [hs1_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s2.sp).toNat ≤ 48; rw [hs2_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s3.sp).toNat ≤ 48; rw [hs3_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s4.sp).toNat ≤ 48; rw [hs4_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s5.sp).toNat ≤ 48; rw [hs5_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · exact hlowC1 ev hevC1
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - fc1.sp).toNat ≤ 48; rw [hfc1_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s7.sp).toNat ≤ 48; rw [hs7_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s8.sp).toNat ≤ 48; rw [hs8_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · rw [hMkEv]; dsimp only [mkEv]; change (e.state.sp - s9.sp).toNat ≤ 48; rw [hs9_sp, sub_sub_48_toNat]; exact Nat.le_refl _
    · exact hlowC2 ev hevC2
    · rcases hevE_low ev hevE with h1 | h2
      · rw [h1, sub_sub_48_toNat]; exact Nat.le_refl _
      · rw [h2, sub_self_toNat]; decide
  have hGuar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e fF evs) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · dsimp only [spec, Contract.project]; exact hResFinal
    · intro p hp; dsimp only [Contract.project] at hp; rw [hWritesEq] at hp
      by_cases hw : slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
          u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
            GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
      · simp only [hw, and_self, ↓reduceIte] at hp
        simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
        · exact Or.inl (within_of_add hOutFit (by omega))
        · exact Or.inl (by rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOutFit; omega), Nat.add_assoc, ← addr_add_nat a.out (8 + j) (by unfold Fits at hOutFit; omega)]; exact within_of_add hOutFit (by omega))
        · exact Or.inl (by rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOutFit; omega), Nat.add_assoc, ← addr_add_nat a.out (16 + j) (by unfold Fits at hOutFit; omega)]; exact within_of_add hOutFit (by omega))
        · exact Or.inl (by rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOutFit; omega), Nat.add_assoc, ← addr_add_nat a.out (24 + j) (by unfold Fits at hOutFit; omega)]; exact within_of_add hOutFit (by omega))
      · simp only [hw, ↓reduceIte] at hp; simp at hp
    · intro p hp; dsimp only [Contract.project] at hp; rw [hReadsEq] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | htail, _⟩
      · exact Or.inl (Or.inr (within_of_add hEpochFit hj))
      · exact Or.inl (Or.inl (by
          have hlt : a.state + GetBlockRootAtSlot.beaconStateSlotOffset + j < 2 ^ 64 := by
            unfold Fits at hStateFit; omega
          rw [addr_add_nat _ j hlt]; dsimp only [Within, addr, Lantern.Reference.addr]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
      · by_cases hw : slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
            u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
              GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
        · simp only [hw, and_self, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at htail
          have hidx_lt : slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset <
              GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset :=
            Nat.mod_lt _ (by cases a.preset <;> decide)
          let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)
          have hsrc_lt : src + 32 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset + a.state := by
            dsimp only [src]; omega
          have hfit64 : src + 32 ≤ 2 ^ 64 := by unfold Fits at hStateFit; omega
          rcases htail with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
          · exact Or.inl (Or.inl (by
              rw [addr_add_nat src j (by omega)]; dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [src] at hsrc_lt ⊢; omega))
          · exact Or.inl (Or.inl (by
              rw [addr_add_nat (src + 8) j (by omega)]; dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [src] at hsrc_lt ⊢; omega))
          · exact Or.inl (Or.inl (by
              rw [addr_add_nat (src + 16) j (by omega)]; dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [src] at hsrc_lt ⊢; omega))
          · exact Or.inl (Or.inl (by
              rw [addr_add_nat (src + 24) j (by omega)]; dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [src] at hsrc_lt ⊢; omega))
        · simp only [hw, ↓reduceIte] at htail; cases htail
    · intro p hnw _ hnst; exact hUnch p hnw hnst
    · intro _ _ hp; cases hp
    · intro _; rfl
    · intro c hc; dsimp only [Contract.project] at hc; rw [hCallsEq] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [spec]
    · simpa [spec, stackBytes, Contract.project] using hStackLe
    · change evs.length ≤ stepBound m a; rw [hStepsEq]; exact Nat.le_refl _
  refine ⟨fF, evs, hwFull, hGuar, hRet, ?_, ?_, ?_, hStepsEq⟩
  · dsimp only [Contract.project]; rw [hReadsEq, if_f (c := (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0) _ _ hov]; rfl
  · dsimp only [Contract.project]; rw [hWritesEq]
    have hov' : (!decide ((u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0)) = true := by
      simp [hov]
    simp only [hov', true_and]
    rfl
  · dsimp only [Contract.project]; rw [hCallsEq, if_f _ _ (by simpa using hnoOv)]



private theorem eval_nonoverflow (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hBaseAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size)
    (hMkEv : e.mkEvent = mkEv)
    (c1Base c2Base : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base))
    (_hReach1 : CallReach (e.base + 20#64) c1Base)
    (hReach2 : CallReach (e.base + 36#64) c2Base)
    (hName1 : e.calleeName c1Base = "lantern_compute_start_slot_at_epoch")
    (hName2 : e.calleeName c2Base = "lantern_get_block_root_at_slot")
    (hLoad2 : (Arm64.Program.ofWords c2Base (c2Words a.preset).toList).CodeLoaded e.state.mem)
    (hNotStk2 : ∀ q, Within c2Base.toNat 72 q → ¬stack e q)
    (hStateAl : a.state % 8 = 0)
    (hStateFit : Fits a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset))
    (hEpochFit : Fits a.epoch 8)
    (hOutAl : a.out % 8 = 0)
    (hOutFit : Fits a.out 32)
    (hApart1 : Apart a.out 32 a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset))
    (_hApart2 : Apart a.out 32 a.epoch 8)
    (s0 s1 s2 s3 s4 s5 s6 fc1 : Arm64.State)
    (hs0_eq : s0 = e.state)
    (hrun0 : s0.status = .Running)
    (_hs1_run : s1.status = .Running) (_hs2_run : s2.status = .Running)
    (_hs3_run : s3.status = .Running) (_hs4_run : s4.status = .Running) (_hs5_run : s5.status = .Running)
    (hsp48 : 48 ≤ e.state.sp.toNat) (hsp16 : e.state.sp.toNat % 16 = 0)
    (hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j))
    (hNotStackRead : ∀ j < 48, ¬spec.readable m a (s0.sp - 48#64 + BitVec.ofNat 64 j))
    (hNotStackWrite : ∀ j < 48, ¬spec.writable m a (s0.sp - 48#64 + BitVec.ofNat 64 j))
    (hfetchAt : ∀ (idx : Fin 12) mem, (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
        Arm64.decode ((linkedArr e.base c1Base c2Base)[idx.val]'(by simp [linkedArr])))
    (hcr_off : ∀ off : Nat, off + 8 ≤ 48 → s0.mem.canRead (s0.sp - 48#64 + BitVec.ofNat 64 off) 8 = true)
    (hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))
    (hs3_mem_eq : s3.mem = (s1.mem.write64 (s0.sp - 32#64) (addr a.state)).write64 (s0.sp - 24#64) (addr a.out))
    (hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p)
    (hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p)
    (hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false)
    (hs6_mem : s6.mem = s3.mem)
    (hs6_sp : s6.sp = s0.sp - 48#64)
    (hs6_saved : ∀ k, 18 ≤ k → k ≤ 28 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k))
    (slotAddr : Nat)
    (hSlotAddrEq : addr slotAddr = s0.sp - 16#64)
    (hSlotAl : slotAddr % 8 = 0)
    (hSlotFit : Fits slotAddr 8)
    (hSlotInStack : ∀ j < 8, stack e (addr slotAddr + BitVec.ofNat 64 j))
    (hSlot16 : slotAddr = e.state.sp.toNat - 16)
    (i0 i1 i2 i3 i4 i5 : Arm64.Instr)
    (hf0 : e.prog.fetchMem s0.mem s0.pc = some i0)
    (_hf1 : e.prog.fetchMem s1.mem s1.pc = some i1)
    (_hf2 : e.prog.fetchMem s2.mem s2.pc = some i2)
    (_hf3 : e.prog.fetchMem s3.mem s3.pc = some i3)
    (_hf4 : e.prog.fetchMem s4.mem s4.pc = some i4)
    (_hf5 : e.prog.fetchMem s5.mem s5.pc = some i5)
    (hs1_def : s1 = e.prog.evalInst i0 s0)
    (_hs2_def : s2 = e.prog.evalInst i1 s1)
    (_hs3_def : s3 = e.prog.evalInst i2 s2)
    (_hs4_def : s4 = e.prog.evalInst i3 s3)
    (_hs5_def : s5 = e.prog.evalInst i4 s4)
    (_hs6_def : s6 = e.prog.evalInst i5 s5)
    (hs1_sp : s1.sp = s0.sp - 48#64) (hs2_sp : s2.sp = s0.sp - 48#64)
    (hs3_sp : s3.sp = s0.sp - 48#64) (hs4_sp : s4.sp = s0.sp - 48#64) (hs5_sp : s5.sp = s0.sp - 48#64)
    (ha0 : (e.mkEvent i0 s0).accesses = [{ write := true, address := s0.sp - 48#64, bytes := 8 },
      { write := true, address := s0.sp - 40#64, bytes := 8 }])
    (ha1 : (e.mkEvent i1 s1).accesses = [])
    (ha2 : (e.mkEvent i2 s2).accesses = [{ write := true, address := s0.sp - 32#64, bytes := 8 },
      { write := true, address := s0.sp - 24#64, bytes := 8 }])
    (ha3 : (e.mkEvent i3 s3).accesses = [])
    (ha4 : (e.mkEvent i4 s4).accesses = [])
    (ha5 : (e.mkEvent i5 s5).accesses = [])
    (ht0 : (e.mkEvent i0 s0).target = none)
    (ht1 : (e.mkEvent i1 s1).target = none)
    (ht2 : (e.mkEvent i2 s2).target = none)
    (ht3 : (e.mkEvent i3 s3).target = none)
    (ht4 : (e.mkEvent i4 s4).target = none)
    (ht5 : (e.mkEvent i5 s5).target = some c1Base)
    (hpfx : ∀ fEnd tail, DWalk e.prog e.mkEvent 1 s6 fEnd tail →
      DWalk e.prog e.mkEvent 0 s0 fEnd ([e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5] ++ tail))
    (eC1 : Contract.Env)
    (c1Args : ComputeStartSlotAtEpoch.Args)
    (hc1Args : c1Args = ⟨a.preset, a.epoch, slotAddr⟩)
    (heC1_state : eC1.state = s6)
    (heC1_mk : eC1.mkEvent = Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv)
    (_heC1_sb : eC1.stackBytes = 0)
    (evsC1 : List Event)
    (hwC1 : DWalk eC1.prog eC1.mkEvent 0 eC1.state fc1 evsC1)
    (hGC1_res : c1Spec.result s6.mem.read8 c1Args (project eC1 fc1 evsC1).status (project eC1 fc1 evsC1).after)
    (hRetC1 : Contract.Returned eC1 fc1)
    (hLenC1 : evsC1.length = (if (u64At s6.mem.read8 c1Args.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit c1Args.preset = 0 then 7 else 5))
    (hReadsC1 : (evsC1.flatMap Event.accesses).filter (fun da => da.write == false) = [{ write := false, address := addr c1Args.epoch, bytes := 8 }])
    (hWritesC1 : (evsC1.flatMap Event.accesses).filter (fun da => da.write == true) =
      (if (u64At s6.mem.read8 c1Args.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit c1Args.preset = 0 then
        [{ write := true, address := addr c1Args.out, bytes := 8 }] else []))
    (hLowC1 : ∀ ev ∈ evsC1, ev.low = eC1.state.sp)
    (hTgtC1 : ∀ ev ∈ evsC1, ev.target = none)
    (heC1_prog : eC1.prog = Arm64.Program.ofWords c1Base (c1Words a.preset).toList)
    (hfc1_run : fc1.status = .Running)
    (hfc1_pc : fc1.pc = e.base + 24#64)
    (hfc1_sp : fc1.sp = s0.sp - 48#64)
    (hfc1_mem_outside : ∀ p, ¬Within slotAddr 8 p → fc1.mem.read8 p = s6.mem.read8 p)
    (hfc1_perm : ∀ p, fc1.mem.perm p = s0.mem.perm p)
    (hfc1_lazy : ∀ p, s0.mem.isLazyFree p = false → fc1.mem.isLazyFree p = false)
    (hfc1_load : e.prog.CodeLoaded fc1.mem)
    (run_epilogue : ∀ (sEnd : Arm64.State), sEnd.status = .Running → sEnd.pc = e.base + 40#64 →
      sEnd.sp = s0.sp - 48#64 → e.prog.CodeLoaded sEnd.mem → (∀ p, sEnd.mem.perm p = s0.mem.perm p) →
      (∀ p, s0.mem.isLazyFree p = false → sEnd.mem.isLazyFree p = false) →
      (∀ j < 16, sEnd.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) = s1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j)) →
      ∃ fF evE,
        DWalk e.prog e.mkEvent 0 sEnd fF evE ∧
        fF.status = .Running ∧ fF.pc = Contract.ret e ∧ fF.sp = s0.sp ∧ fF.mem = sEnd.mem ∧
        fF.readReg64 (argReg 0) = sEnd.readReg64 (argReg 0) ∧
        fF.readReg64 (argReg 29) = s0.readReg64 (argReg 29) ∧
        (∀ k, 18 ≤ k → k ≤ 28 → fF.readReg64 (argReg k) = sEnd.readReg64 (argReg k)) ∧
        evE.length = 2 ∧
        (evE.flatMap Event.accesses).filter (fun da => da.write == false) =
          [{ write := false, address := s0.sp - 48#64, bytes := 8 },
           { write := false, address := s0.sp - 40#64, bytes := 8 }] ∧
        (evE.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
        (∀ ev ∈ evE, ev.low = s0.sp - 48#64 ∨ ev.low = s0.sp) ∧
        (∀ ev ∈ evE, ev.target = none))
    (hEpochFitAddr : u64At s6.mem.read8 a.epoch = u64At m a.epoch)
    (hf6 : e.prog.fetchMem fc1.mem fc1.pc = some i6)
    (hs6_read_x0_zero : fc1.readReg64 (.gpr 0#5) = 0#64 ↔
      (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0)
    (hov : ¬((u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0)) :
    let ov := (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0
    let slotVal := (u64At m a.epoch) * (2 ^ ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset)
    let stSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let inWin := slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e f ∧
      (Contract.project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         if ov then [] else
           (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           if inWin then
             (List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)
           else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      (Contract.project e f evs).writes =
        (if !ov ∧ inWin then
          (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)
         else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      (Contract.project e f evs).calls =
        (if ov then ["lantern_compute_start_slot_at_epoch"]
         else ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]) ∧
      (Contract.project e f evs).steps = stepBound m a := by
  subst hs0_eq
  let s0 := e.state
  have hnoOv : (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 := Classical.not_not.mp hov
  have hx0_0' : fc1.readReg64 (.gpr 0#5) = 0#64 := hs6_read_x0_zero.mpr hnoOv
  have hcond : ((fc1.readReg64 (.gpr 0#5) == 0#64) != true) = false := by simp [hx0_0']
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 fc1 := ⟨_, rfl⟩
  have hs7_eq : s7 = fc1.advancePC := by
    rw [hs7_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]
    simp only [State.readReg, hcond, Bool.false_eq_true, ↓reduceIte]
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hfc1_run
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hs7_eq]; dsimp only [State.advancePC]; rw [hfc1_pc, add_24_4_eq]
  have hs7_sp : s7.sp = s0.sp - 48#64 := by rw [hs7_eq]; exact hfc1_sp
  have hs7_mem : s7.mem = fc1.mem := by rw [hs7_eq]; rfl
  -- Step 7: ldp x0, x2, [sp, #16]
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_mem, hs7_pc]; have hf := hfetchAt ⟨7, by omega⟩ fc1.mem (hProg ▸ hfc1_load); simpa [linkedArr, dec7] using hf
  have hcr7_a : s7.mem.canRead (s0.sp - 32#64) 8 = true := by
    rw [hs7_mem]; have ha : s0.sp - 32#64 = s0.sp - 48#64 + 16#64 := (sp_sub48_add16 s0.sp).symm
    rw [ha]; exact canRead_of_perm_mono hfc1_perm hfc1_lazy _ 8 (hcr_off 16 (by omega))
  have hcr7_b : s7.mem.canRead (s0.sp - 24#64) 8 = true := by
    rw [hs7_mem]; have ha : s0.sp - 24#64 = s0.sp - 48#64 + 24#64 := (sp_sub48_add24 s0.sp).symm
    rw [ha]; exact canRead_of_perm_mono hfc1_perm hfc1_lazy _ 8 (hcr_off 24 (by omega))
  have hspAl7 : checkAddrSPAligned s7 (.Offset .sp 16#64) = true := by
    dsimp only [checkAddrSPAligned, AddrMode.baseReg, Arm64.State.spAligned]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hto : s7.sp.toNat = e.state.sp.toNat - 48 := by
      rw [hs7_sp]; exact sp_sub48_toNat e.state.sp hsp48
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hto,
      show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  have hReadState : s7.mem.read64 (s0.sp - 32#64) = addr a.state := by
    have hsame : ∀ k < 8, s7.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 k) =
        s3.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 k) := by
      intro k hk
      have hnotSl : ¬Within slotAddr 8 (s0.sp - 32#64 + BitVec.ofNat 64 k) := by
        have h16 : (e.state.sp - 16#64).toNat = slotAddr := (sp_sub16_toNat e.state.sp hsp48).trans hSlot16.symm
        rw [← h16]; exact not_within_sub32_k e.state.sp hsp48 k hk
      rw [hs7_mem, hfc1_mem_outside _ hnotSl, hs6_mem]
    have hr : s7.mem.read64 (s0.sp - 32#64) = s3.mem.read64 (s0.sp - 32#64) := read64_eq_of_bytes _ _ _ hsame
    have hne : ∀ k < 8, ∀ j < 8, s0.sp - 32#64 + BitVec.ofNat 64 k ≠ s0.sp - 24#64 + BitVec.ofNat 64 j := by
      intro k hk j hj; exact sp_sub32_add_k_ne_sub24_j s0.sp k j hk hj
    rw [hr, hs3_mem_eq]
    have hr' : ((s1.mem.write64 (s0.sp - 32#64) (addr a.state)).write64
        (s0.sp - 24#64) (addr a.out)).read64 (s0.sp - 32#64) =
        (s1.mem.write64 (s0.sp - 32#64) (addr a.state)).read64 (s0.sp - 32#64) :=
      read64_eq_of_bytes _ _ _ (fun k hk =>
        read8_write64_ne_of_forall _ _ _ _ (hne k hk))
    rw [hr', read64_write64]
  have hReadOut : s7.mem.read64 (s0.sp - 24#64) = addr a.out := by
    have hsame : ∀ k < 8, s7.mem.read8 (s0.sp - 24#64 + BitVec.ofNat 64 k) =
        s3.mem.read8 (s0.sp - 24#64 + BitVec.ofNat 64 k) := by
      intro k hk
      have hnotSl : ¬Within slotAddr 8 (s0.sp - 24#64 + BitVec.ofNat 64 k) := by
        have h16 : (e.state.sp - 16#64).toNat = slotAddr := (sp_sub16_toNat e.state.sp hsp48).trans hSlot16.symm
        rw [← h16]; exact not_within_sub24_k e.state.sp hsp48 k hk
      rw [hs7_mem, hfc1_mem_outside _ hnotSl, hs6_mem]
    have hr : s7.mem.read64 (s0.sp - 24#64) = s3.mem.read64 (s0.sp - 24#64) := read64_eq_of_bytes _ _ _ hsame
    rw [hr, hs3_mem_eq, read64_write64]
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_eq : s8 = ((s7.writeReg64 (.gpr 0#5) (addr a.state)).writeReg64 (.gpr 2#5) (addr a.out)).advancePC := by
    rw [hs8_def]; exact step_i7_ldp e.prog s7 s0.sp (addr a.state) (addr a.out) hs7_sp hspAl7 hcr7_a hcr7_b hReadState hReadOut
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + 32#64 := by rw [hs8_eq]; dsimp (config := { zeta := false }) only [State.advancePC, State.writeReg64]; rw [hs7_pc, add_28_4_eq]
  have hs8_sp : s8.sp = s0.sp - 48#64 := by rw [hs8_eq]; exact hs7_sp
  have hs8_mem : s8.mem = fc1.mem := by rw [hs8_eq]; exact hs7_mem
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs8_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff (s7.writeReg64 (.gpr 0#5) (addr a.state)) 2#5 0#5 (addr a.out) (by decide)).trans (writeReg64_readReg64_same s7 0#5 (by decide) (addr a.state))
  have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same (s7.writeReg64 (.gpr 0#5) (addr a.state)) 2#5 (by decide) (addr a.out)
  -- Step 8: add x1, sp, #32
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_mem, hs8_pc]; have hf := hfetchAt ⟨8, by omega⟩ fc1.mem (hProg ▸ hfc1_load); simpa [linkedArr, dec8] using hf
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 1#5) (addr slotAddr)).advancePC := by
    rw [hs9_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i8, execAddSubImm]
    have hadd : s8.sp + 32#64 = addr slotAddr := by rw [hs8_sp, hSlotAddrEq, sp_sub48_add32_eq_sub16]
    simp only [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      show (32#12 : BitVec 12).zeroExtend 64 = 32#64 from by decide, hadd, State.writeReg,
      Bool.false_eq_true, ↓reduceIte]
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 36#64 := by rw [hs9_eq]; dsimp (config := { zeta := false }) only [State.advancePC, State.writeReg64]; rw [hs8_pc, add_32_4_eq]
  have hs9_sp : s9.sp = s0.sp - 48#64 := by rw [hs9_eq]; exact hs8_sp
  have hs9_mem : s9.mem = fc1.mem := by rw [hs9_eq]; exact hs8_mem
  have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 1#5 0#5 (addr slotAddr) (by decide)).trans hs8_x0
  have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr slotAddr := by
    rw [hs9_eq, readReg64_advancePC]; exact writeReg64_readReg64_same s8 1#5 (by decide) (addr slotAddr)
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 1#5 2#5 (addr slotAddr) (by decide)).trans hs8_x2
  -- Step 9: bl c2Base
  let i9 := Arm64.Instr.bl ((callImm (e.base + 36#64) c2Base).signExtend 64 <<< 2)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_mem, hs9_pc]
    have hf := hfetchAt ⟨9, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
    change e.prog.fetchMem fc1.mem (e.base + 36#64) = decode (blWord (callImm (e.base + 36#64) c2Base)) at hf
    rw [hf, decode_blWord]
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 30#5) (e.base + 40#64)).setPC c2Base := by
    rw [hs10_def]
    dsimp (config := { zeta := false }) only [Arm64.Program.evalInst, execInstWithSvc, i9]
    rw [hs9_pc, callReach_add hReach2, add_36_4_eq]
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = c2Base := by rw [hs10_eq]; rfl
  have hs10_mem : s10.mem = fc1.mem := by rw [hs10_eq]; exact hs9_mem
  have hs10_sp : s10.sp = s0.sp - 48#64 := by rw [hs10_eq]; exact hs9_sp
  have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs10_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff s9 30#5 0#5 (e.base + 40#64) (by decide)).trans hs9_x0
  have hs10_x1 : s10.readReg64 (.gpr 1#5) = addr slotAddr := by
    rw [hs10_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff s9 30#5 1#5 (e.base + 40#64) (by decide)).trans hs9_x1
  have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs10_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff s9 30#5 2#5 (e.base + 40#64) (by decide)).trans hs9_x2
  have hs10_x30 : s10.readReg64 (.gpr 30#5) = e.base + 40#64 := by
    rw [hs10_eq, readReg64_setPC]; exact writeReg64_readReg64_same s9 30#5 (by decide) (e.base + 40#64)
  have hs10_saved : ∀ k, 18 ≤ k → k ≤ 28 → s10.readReg64 (argReg k) = fc1.readReg64 (argReg k) := by
    intro k hk1 hk2
    have ⟨hne0, hne1, hne2, hne30⟩ := argReg_range_ne k hk1 hk2
    dsimp only [argReg]
    rw [hs10_eq, readReg64_setPC,
      writeReg64_readReg64_diff s9 30#5 _ (e.base + 40#64) hne30,
      hs9_eq, readReg64_advancePC,
      writeReg64_readReg64_diff s8 1#5 _ (addr slotAddr) hne1,
      hs8_eq, readReg64_advancePC,
      writeReg64_readReg64_diff (s7.writeReg64 (.gpr 0#5) (addr a.state)) 2#5 _ (addr a.out) hne2,
      writeReg64_readReg64_diff s7 0#5 _ (addr a.state) hne0,
      hs7_eq]
    rfl
  -- Call Callee 2: lantern_get_block_root_at_slot
  let c2Args : GetBlockRootAtSlot.Args := ⟨a.preset, a.state, slotAddr, a.out⟩
  have hc2Ent : c2Spec.entry s10.mem.read8 c2Args := by
    refine ⟨hStateAl, hStateFit, hSlotAl, hSlotFit, hOutAl, hOutFit, hApart1, ?_⟩
    by_cases hle1 : slotAddr + 8 ≤ a.out
    · exact Or.inr hle1
    by_cases hle2 : a.out + 32 ≤ slotAddr
    · exact Or.inl hle2
    exfalso
    have hne : ∀ j < 32, ∀ k < 8,
        addr a.out + BitVec.ofNat 64 j ≠ addr slotAddr + BitVec.ofNat 64 k := by
      intro j hj k hk heq
      exact (hBaseAdm.stackApart _ (hSlotInStack k hk)).2.2 (heq ▸ within_of_add hOutFit hj)
    by_cases hle : a.out ≤ slotAddr
    · refine hne (slotAddr - a.out) (by omega) 0 (by omega) ?_
      rw [BitVec.add_zero]
      exact (addr_add_nat a.out (slotAddr - a.out) (by unfold Fits at hSlotFit; omega)).trans
        (congrArg addr (by omega))
    · refine hne 0 (by omega) (a.out - slotAddr) (by omega) ?_
      rw [BitVec.add_zero]
      exact ((addr_add_nat slotAddr (a.out - slotAddr) (by unfold Fits at hOutFit; omega)).trans
        (congrArg addr (by omega))).symm
  let eC2 : Contract.Env :=
    { state := s10
      prog := Arm64.Program.ofWords c2Base (c2Words a.preset).toList
      base := c2Base
      textBytes := 72
      calleeName := e.calleeName
      mkEvent := Lantern.ARM64.lantern_get_block_root_at_slot.mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hc2Load : eC2.prog.CodeLoaded s10.mem := by
    refine codeLoaded_of_mem_eq hLoad2 ?_ (fun p => by rw [hs10_mem]; exact hfc1_perm p)
      (fun p hp => by rw [hs10_mem]; exact hfc1_lazy p hp)
    intro i hi
    have hlen : eC2.prog.code.length = 72 := by
      dsimp only [eC2]; rw [ofWords_code_length]; cases a.preset <;> decide
    have hpl : c2Base.toNat + 72 ≤ 2 ^ 64 := by
      have hcl := hLoad2; rw [Arm64.Program.CodeLoaded] at hcl; rw [← hlen]; exact hcl.2.1
    have hsub : (eC2.prog.base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
      change (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i
      rw [hlen] at hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : c2Base.toNat + i < 2 ^ 64)]
    have hnst : ¬stack e (eC2.prog.base + BitVec.ofNat 64 i) := by
      apply hNotStk2; unfold Within; rw [hsub]; rw [hlen] at hi; omega
    have hnsl : ¬Within slotAddr 8 (eC2.prog.base + BitVec.ofNat 64 i) := fun hw => by
      apply hnst
      have hw' : Within slotAddr 8 (eC2.prog.base + BitVec.ofNat 64 i) := hw
      have hsub : (eC2.prog.base + BitVec.ofNat 64 i).toNat - slotAddr < 8 := by unfold Within at hw'; omega
      rw [eq_addr_add_of_within hSlotFit hw']
      exact hSlotInStack _ hsub
    rw [hs10_mem, hfc1_mem_outside _ hnsl, hs6_mem, hs3_mem_outside _ hnst]
  have hC2Img : Lantern.ARM64.lantern_get_block_root_at_slot.HasImage eC2 a.preset := ⟨rfl, rfl, rfl, rfl⟩
  have hc2Adm : Lantern.ARM64.lantern_get_block_root_at_slot.machine.admissible eC2 s10.mem.read8 c2Args := by
    refine ⟨hC2Img,
      { loaded := hc2Load
        placed := by
          have hcl := hc2Load; rw [Arm64.Program.CodeLoaded] at hcl
          have hlen : eC2.prog.code.length = 72 := by
            dsimp only [eC2]; rw [ofWords_code_length]; cases a.preset <;> decide
          have hbase : eC2.prog.base = c2Base := rfl
          have hcl21 := hcl.2.1
          rw [hbase, hlen] at hcl21; exact hcl21
        running := hs10_run
        pc := by simpa [eC2] using hs10_pc
        memory := fun _ => rfl
        argCount := by dsimp only [c2Args, GetBlockRootAtSlot.argsList]; simp
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simpa [eC2, c2Args, GetBlockRootAtSlot.argsList, addr, argReg] using hs10_x0
          · simpa [eC2, c2Args, GetBlockRootAtSlot.argsList, addr, argReg] using hs10_x1
          · simpa [eC2, c2Args, GetBlockRootAtSlot.argsList, addr, argReg] using hs10_x2
        argFit := fun x hx => by
          simp only [GetBlockRootAtSlot.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          unfold Fits at hStateFit hSlotFit hOutFit
          rcases hx with hx | hx | hx <;> rw [hx]
          · change a.state < 2 ^ 64
            cases hp : a.preset <;> simp only [hp, GetBlockRootAtSlot.beaconStateMinBytes] at hStateFit <;> omega
          · change slotAddr < 2 ^ 64; omega
          · change a.out < 2 ^ 64; omega
        spAligned := by
          change s10.sp.toNat % 16 = 0
          have hto : s10.sp.toNat = e.state.sp.toNat - 48 := by
            rw [hs10_sp]; exact sp_sub48_toNat e.state.sp hsp48
          rw [hto]; omega
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by unfold stack at hp; dsimp only [eC2] at hp; omega
        dataApart := fun p hp hc => by
          change Within a.out 32 p at hp
          change Within c2Base.toNat 72 p at hc
          have hcw := (hBaseAdm.writePerm p hp).2
          simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hcw
          have hidx : (p - c2Base).toNat < 72 := by
            unfold Within at hc
            have hto : (p - c2Base).toNat = p.toNat - c2Base.toNat := by
              rw [BitVec.toNat_sub]; have := p.isLt; have := c2Base.isLt; omega
            rw [hto]; omega
          have hpeq : c2Base + BitVec.ofNat 64 (p - c2Base).toNat = p := by
            apply BitVec.eq_of_toNat_eq; have := p.isLt; have := c2Base.isLt; unfold Within at hc
            simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          have hlen : eC2.prog.code.length = 72 := by dsimp only [eC2]; rw [ofWords_code_length]; cases a.preset <;> decide
          have hcl' := hc2Load; rw [Arm64.Program.CodeLoaded] at hcl'
          have hprx := (hcl'.2.2 (p - c2Base).toNat (by rw [hlen]; exact hidx)).2.1
          change s10.mem.perm (c2Base + BitVec.ofNat 64 (p - c2Base).toNat) = some Perm.rx at hprx
          rw [hpeq, hs10_mem, hfc1_perm] at hprx
          rw [hprx] at hcw; simp [Perm.rx] at hcw
        stackPerm := fun p hp => by unfold stack at hp; dsimp only [eC2] at hp; omega
        readPerm := fun p hp => by
          rcases hp with hS | hSl
          · have hpv : spec.readable m a p := Or.inl hS
            rw [hs10_mem]; exact canRead_of_perm_mono hfc1_perm hfc1_lazy p 1 (hBaseAdm.readPerm p hpv)
          · change Within slotAddr 8 p at hSl
            have hst : stack e p := by
              have hsub : p.toNat - slotAddr < 8 := by unfold Within at hSl; omega
              rw [eq_addr_add_of_within hSlotFit hSl]
              exact hSlotInStack _ hsub
            rw [hs10_mem]; exact canRead_of_perm_mono hfc1_perm hfc1_lazy p 1 (hBaseAdm.stackPerm p hst).1
        writePerm := fun p hp => by
          change Within a.out 32 p at hp
          have hcw := hBaseAdm.writePerm p hp
          rw [hs10_mem]; refine ⟨canRead_of_perm_mono hfc1_perm hfc1_lazy p 1 hcw.1, ?_⟩
          rw [canWrite_of_perm_eq hfc1_perm]; exact hcw.2 }⟩
  obtain ⟨⟨fc2, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
    Lantern.ARM64.lantern_get_block_root_at_slot.equal eC2 s10.mem.read8 c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 evsC2) ⟨evsC2, hwC2, rfl⟩
  obtain ⟨hPermC2, hLazyC2, hLenC2, hReadsC2, hWritesC2, hLowC2, hTgtC2⟩ :=
    c2_trace_info eC2 s10.mem.read8 c2Args hc2Ent hc2Adm hwC2
  have hfc2_run : fc2.status = .Running := hwC2.alive
  have hfc2_pc : fc2.pc = e.base + 40#64 := by simpa [Contract.ret, eC2, argReg, hs10_x30] using hRetC2.1
  have hfc2_sp : fc2.sp = s0.sp - 48#64 := by simpa [eC2, hs10_sp] using hRetC2.2.1
  have hfc2_mem_outside : ∀ p, ¬Within a.out 32 p → fc2.mem.read8 p = s10.mem.read8 p := fun p hp =>
    hGC2.unchanged p hp (fun h => h) (fun hst => by change Contract.stack eC2 p at hst; unfold Contract.stack at hst; dsimp only [eC2] at hst; omega)
  have hfc2_perm : ∀ p, fc2.mem.perm p = s0.mem.perm p := fun p => by rw [hPermC2, hs10_mem, hfc1_perm]
  have hfc2_lazy : ∀ p, s0.mem.isLazyFree p = false → fc2.mem.isLazyFree p = false := fun p hp =>
    hLazyC2 p (by rw [hs10_mem]; exact hfc1_lazy p hp)
  have hfc2_load : e.prog.CodeLoaded fc2.mem := by
    refine codeLoaded_of_mem_eq hfc1_load ?_ (fun p => by rw [hPermC2, hs10_mem])
      (fun p hp => hLazyC2 p (by rw [hs10_mem]; exact hp))
    intro i hi
    have hlen : e.prog.code.length = bytes0.size := by rw [hProg, linkedWords, ofWords_code_length]; rfl
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      dsimp only [image, Within]
      have hpl := hBaseAdm.placed; rw [hText] at hpl
      have hbase : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen48 : i < 48 := by rw [hlen] at hi; exact hi
      rw [hbase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText]
      omega
    have hnout : ¬Within a.out 32 (e.prog.base + BitVec.ofNat 64 i) := fun hw => hBaseAdm.dataApart _ hw himg
    rw [hfc2_mem_outside _ hnout, hs10_mem]
  have hStkSaveC2 : ∀ j < 16, fc2.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) =
      s1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have hnout : ¬Within a.out 32 (s0.sp - 48#64 + BitVec.ofNat 64 j) := hNotStackWrite j (by omega)
    have hnotSl : ¬Within slotAddr 8 (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have hto : (s0.sp - 48#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 48 + j :=
        sp_sub48_add_j_toNat e.state.sp hsp48 j hj
      have h16 : slotAddr = e.state.sp.toNat - 16 := by
        exact hSlot16
      omega
    have hnotMid : ∀ k < 8, s0.sp - 48#64 + BitVec.ofNat 64 j ≠ s0.sp - 32#64 + BitVec.ofNat 64 k ∧
        s0.sp - 48#64 + BitVec.ofNat 64 j ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := fun k hk =>
      ⟨sp_sub48_add_j_ne_sub32_k s0.sp j k hj hk, sp_sub48_add_j_ne_sub24_k s0.sp j k hj hk⟩
    rw [hfc2_mem_outside _ hnout, hs10_mem, hfc1_mem_outside _ hnotSl, hs6_mem, hs3_mem_eq,
      read8_write64_ne_of_forall _ _ _ _ (fun k hk => (hnotMid k hk).2),
      read8_write64_ne_of_forall _ _ _ _ (fun k hk => (hnotMid k hk).1)]
  obtain ⟨fF, evE, hWalkE, hfF_run, hfF_pc, hfF_sp, hfF_mem, hfF_x0, hfF_x29, hfF_saved,
    hevE_len, hevE_r, hevE_w, hevE_low, hevE_tgt⟩ :=
    run_epilogue fc2 hfc2_run hfc2_pc hfc2_sp hfc2_load hfc2_perm hfc2_lazy hStkSaveC2
  have hCompose2 :=
    dwalk_compose_call_rel
      (base1 := c2Base) (base2 := e.base)
      (w1 := (c2Words a.preset).toList)
      (w2 := linkedWords e.base c1Base c2Base)
      (mk1 := eC2.mkEvent) (mk2 := e.mkEvent)
      (fun i s => by rw [hMkEv]; rfl)
      (fun i s => by rw [hMkEv]; rfl)
      (fun i s ht => by
        rw [hMkEv]
        cases i <;> simp [eC2, Lantern.ARM64.lantern_get_block_root_at_slot.mkEv, mkEv] at ht ⊢)
      (k := 1) (by omega) (by simpa [eC2] using hwC2) hTgtC2 (by simpa [← hProg] using hWalkE)
  obtain ⟨evsC2_mk, hwC2Lifted0, hLenC2_eq, hAccC2_eq, hTgtC2_mk, hLowC2_eq⟩ := hCompose2
  have hwC2Lifted : DWalk e.prog e.mkEvent 1 s10 fF (evsC2_mk ++ evE) := by
    simpa [← hProg] using hwC2Lifted0
  have hAfter6 : DWalk e.prog e.mkEvent 0 fc1 fF
      (e.mkEvent i6 fc1 :: e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: e.mkEvent i9 s9 :: (evsC2_mk ++ evE)) := by
    refine .step hfc1_run hf6 (by decide) ?_
    rw [← hs7_def]
    refine .step hs7_run hf7 (by decide) ?_
    rw [← hs8_def]
    refine .step hs8_run hf8 (by decide) ?_
    rw [← hs9_def]
    refine .step hs9_run hf9 (by simp [isReturn, depthAfter, i6, i7, i8, i9]) ?_
    rw [← hs10_def]
    exact hwC2Lifted
  have hCompose1 :=
    dwalk_compose_call_rel
      (base1 := c1Base) (base2 := e.base)
      (w1 := (c1Words a.preset).toList)
      (w2 := linkedWords e.base c1Base c2Base)
      (mk1 := eC1.mkEvent) (mk2 := e.mkEvent)
      (fun i s => by rw [hMkEv, heC1_mk]; rfl)
      (fun i s => by rw [hMkEv, heC1_mk]; rfl)
      (fun i s ht => by
        rw [heC1_mk] at ht; rw [hMkEv]
        cases i <;> simp [Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, isCall, mkEv] at ht ⊢)
      (k := 1) (by omega) (by simpa [heC1_prog, heC1_state] using hwC1) hTgtC1 (by simpa [← hProg] using hAfter6)
  obtain ⟨evsC1_mk, hwC1Lifted0, hLenC1_eq, hAccC1_eq, hTgtC1_mk, hLowC1_eq⟩ := hCompose1
  have hwC1Lifted : DWalk e.prog e.mkEvent 1 s6 fF
      (evsC1_mk ++ (e.mkEvent i6 fc1 :: e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: e.mkEvent i9 s9 :: (evsC2_mk ++ evE))) := by
    simpa [← hProg] using hwC1Lifted0
  let pfxEvs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
  let midEvs := [e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8, e.mkEvent i9 s9]
  let evs := pfxEvs ++ evsC1_mk ++ midEvs ++ evsC2_mk ++ evE
  have hwFull : DWalk e.prog e.mkEvent 0 e.state fF evs := by
    simpa [evs, pfxEvs, midEvs, List.append_assoc] using hpfx fF _ hwC1Lifted
  have ha6 : (e.mkEvent i6 fc1).accesses = [] := by rw [hMkEv]; rfl
  have ha7 : (e.mkEvent i7 s7).accesses = [{ write := false, address := s0.sp - 32#64, bytes := 8 },
      { write := false, address := s0.sp - 24#64, bytes := 8 }] := by
    rw [hMkEv]; simp [mkEv, i7, dataAccesses, evalAddrMode, State.readReg64, hs7_sp, sp_sub48_add16, sp_sub32_add8]
  have ha8 : (e.mkEvent i8 s8).accesses = [] := by rw [hMkEv]; rfl
  have ha9 : (e.mkEvent i9 s9).accesses = [] := by rw [hMkEv]; rfl
  have ht6 : (e.mkEvent i6 fc1).target = none := by rw [hMkEv]; rfl
  have ht7 : (e.mkEvent i7 s7).target = none := by rw [hMkEv]; rfl
  have ht8 : (e.mkEvent i8 s8).target = none := by rw [hMkEv]; rfl
  have ht9 : (e.mkEvent i9 s9).target = some c2Base := by
    rw [hMkEv]; simp only [mkEv, i9]; rw [hs9_pc, callReach_add hReach2]
  exact eval_nonoverflow_tail e m a hBaseAdm hMkEv c1Base c2Base hName1 hName2
    hStateFit hEpochFit hOutFit s0 s1 s2 s3 s4 s5 s6 fc1 s7 s8 s9 s10 fc2 fF rfl
    hstackIn hs3_mem_outside hs6_mem hs6_sp hs6_saved slotAddr hSlotFit hSlotInStack
    i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 hs1_sp hs2_sp hs3_sp hs4_sp hs5_sp
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9
    eC1 c1Args hc1Args heC1_state evsC1 evsC1_mk hGC1_res hRetC1 hLenC1 hReadsC1 hWritesC1 hLowC1
    hfc1_sp hfc1_mem_outside hEpochFitAddr hnoOv hov
    hs7_sp hs7_mem hs8_sp hs9_sp hs10_sp hs10_mem hs10_saved
    c2Args rfl eC2 rfl evsC2 evsC2_mk hGC2 hRetC2 hLenC2 hReadsC2 hWritesC2 hLowC2
    hfc2_mem_outside evE hfF_pc hfF_sp hfF_mem hfF_x0 hfF_x29 hfF_saved
    hevE_len hevE_r hevE_w hevE_low hevE_tgt
    hLenC2_eq hAccC2_eq hTgtC2_mk hLowC2_eq
    hLenC1_eq hAccC1_eq hTgtC1_mk hLowC1_eq
    pfxEvs midEvs evs rfl rfl rfl hwFull

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hBaseAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hCP : HasCalleePreset e a.preset) :
    let ov := (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0
    let slotVal := (u64At m a.epoch) * (2 ^ ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset)
    let stSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let inWin := slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
    let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e f ∧
      (Contract.project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         if ov then [] else
           (List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           if inWin then
             (List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
             (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)
           else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      (Contract.project e f evs).writes =
        (if !ov ∧ inWin then
          (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)
         else []).filter (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      (Contract.project e f evs).calls =
        (if ov then ["lantern_compute_start_slot_at_epoch"]
         else ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]) ∧
      (Contract.project e f evs).steps = stepBound m a := by
  rcases hCP with ⟨hText, hEntryOff, hMkEv, c1Base, c2Base, hProg, hReach1, hReach2,
    hName1, hName2, hLoad1, hLoad2, hNotStk1, hNotStk2⟩
  rcases hEnt with ⟨hStateAl, hStateFit, hEpochAl, hEpochFit, hOutAl, hOutFit, hApart1, hApart2⟩
  have hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset ∧
      GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  let s0 := e.state
  have hrun0 : s0.status = .Running := hBaseAdm.running
  have hpc0 : s0.pc = e.base := by simpa [hEntryOff] using hBaseAdm.pc
  have hsb48 : e.stackBytes = 48 := by simpa [spec, stackBytes] using hBaseAdm.stackBytes
  have hsp48 : 48 ≤ e.state.sp.toNat := by simpa [spec, stackBytes, hsb48] using hBaseAdm.stackRoom
  have hsp16 : e.state.sp.toNat % 16 = 0 := hBaseAdm.spAligned
  have hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack; rw [hsb48]; dsimp only [s0]
    have h64 : e.state.sp.toNat - 48 + j < 2 ^ 64 := by have := e.state.sp.isLt; omega
    have hto : (e.state.sp - 48#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 48 + j := by bv_omega
    rw [hto]; omega
  have hNotStackRead : ∀ j < 48, ¬spec.readable m a (s0.sp - 48#64 + BitVec.ofNat 64 j) := fun j hj =>
    (hBaseAdm.stackApart _ (hstackIn j hj)).2.1
  have hNotStackWrite : ∀ j < 48, ¬spec.writable m a (s0.sp - 48#64 + BitVec.ofNat 64 j) := fun j hj =>
    (hBaseAdm.stackApart _ (hstackIn j hj)).2.2
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.state := by
    simpa [argsList, addr] using hBaseAdm.argRegs 0 (by simp [argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.epoch := by
    simpa [argsList, addr] using hBaseAdm.argRegs 1 (by simp [argsList])
  have hx2_0 : s0.readReg64 (argReg 2) = addr a.out := by
    simpa [argsList, addr] using hBaseAdm.argRegs 2 (by simp [argsList])
  have hfetchAt : ∀ (idx : Fin 12) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
        Arm64.decode ((linkedArr e.base c1Base c2Base)[idx.val]'(by simp [linkedArr])) := by
    intro idx mem hL
    rw [hProg]
    exact fetch_word_at e.base (linkedArr e.base c1Base c2Base) mem hL idx
  have hcw_off : ∀ off : Nat, off + 8 ≤ 48 → s0.mem.canWrite (s0.sp - 48#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    apply canWrite8_of_canWrite1; intro j hj
    have ha : s0.sp - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        s0.sp - 48#64 + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]; exact (hBaseAdm.stackPerm _ (hstackIn (off + j) (by omega))).2
  have hcr_off : ∀ off : Nat, off + 8 ≤ 48 → s0.mem.canRead (s0.sp - 48#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    apply canRead8_of_canRead1; intro j hj
    have ha : s0.sp - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        s0.sp - 48#64 + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]; exact (hBaseAdm.stackPerm _ (hstackIn (off + j) (by omega))).1
  -- Step 0: stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]
    have hf := hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hBaseAdm.loaded)
    simpa [linkedArr, dec0] using hf
  have hspAligned0 : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := by
    dsimp only [checkAddrSPAligned, AddrMode.baseReg, Arm64.State.spAligned]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact hsp16
  have hcw0_a : s0.mem.canWrite (s0.sp - 48#64) 8 = true := by simpa using hcw_off 0 (by omega)
  have hcw0_b : s0.mem.canWrite (s0.sp - 40#64) 8 = true := by
    have ha : s0.sp - 40#64 = s0.sp - 48#64 + 8#64 := by bv_omega
    rw [ha]; exact hcw_off 8 (by omega)
  let s1 := e.prog.evalInst i0 s0
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      simp only [evalAddrMode, State.readReg64, s0]
      have hadd : e.state.sp + (-48#64 : BitVec 64) = e.state.sp - 48#64 := by bv_omega
      rw [hadd]
    have hsub8 : s0.sp - 48#64 + 8#64 = s0.sp - 40#64 := by bv_omega
    simp only [hspAligned0, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 48#64 + BitVec.ofNat 64 k := fun k hk heq => hp (heq ▸ hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 40#64 + BitVec.ofNat 64 k := fun k hk heq => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (8 + k) := by bv_omega
      exact hp (heq ▸ ha ▸ hstackIn (8 + k) (by omega))
    rw [hs1_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := fun p => by rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hload_s1 : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hBaseAdm.loaded ?_ hs1_perm hs1_lazy
    intro i hi; apply hs1_mem_outside
    have hlen : e.prog.code.length = bytes0.size := by rw [hProg, linkedWords, ofWords_code_length]; rfl
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      rw [hProg] at *; dsimp only [image, Within]
      have hpl := hBaseAdm.placed; rw [hText] at hpl
      have hlen_lt : i < 48 := by rw [hlen] at hi; exact hi
      have h64 : e.base.toNat + i < 2 ^ 64 := by omega
      have hbase : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).base = e.base := rfl
      rw [hbase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt h64, hText]
      omega
    exact fun hst => (hBaseAdm.stackApart _ hst).1 himg
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; have hf := hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hload_s1); simpa [linkedArr, dec1] using hf
  let s2 := e.prog.evalInst i1 s1
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq, State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_sp : s2.sp = s0.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  -- Step 2: stp x0, x2, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_mem, hs2_pc]; have hf := hfetchAt ⟨2, by omega⟩ s1.mem (hProg ▸ hload_s1); simpa [linkedArr, dec2] using hf
  have hspAligned2 : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    dsimp only [checkAddrSPAligned, AddrMode.baseReg, Arm64.State.spAligned]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hto : s2.sp.toNat = e.state.sp.toNat - 48 := by rw [hs2_sp]; exact sp_sub48_toNat e.state.sp hsp48
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hto,
      show (0#64 : BitVec 64).toNat = 0 from rfl]
    omega
  have hcw2_a : s2.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    have ha : s0.sp - 32#64 = s0.sp - 48#64 + 16#64 := by bv_omega
    rw [ha]; exact hcw_off 16 (by omega)
  have hcw2_b : s2.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    have ha : s0.sp - 24#64 = s0.sp - 48#64 + 24#64 := by bv_omega
    rw [ha]; exact hcw_off 24 (by omega)
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx0_0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.epoch := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx1_0
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 2#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx2_0
  let s3 := e.prog.evalInst i2 s2
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (s0.sp - 32#64) (addr a.state)).write64
      (s0.sp - 24#64) (addr a.out))).advancePC := by
    dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, i2, execStp]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp only [evalAddrMode, State.readReg64, hs2_sp]
      have hadd : s0.sp - 48#64 + 16#64 = s0.sp - 32#64 := by bv_omega
      rw [hadd]
    have hsub8 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
    simp only [hspAligned2, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hcw2_a, hcw2_b, hs2_x0, hs2_x2, Arm64.Memory.writeSized]
    rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = (s1.mem.write64 (s0.sp - 32#64) (addr a.state)).write64
      (s0.sp - 24#64) (addr a.out) := by rw [hs3_eq, hs2_mem]; rfl
  have hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 32#64 + BitVec.ofNat 64 k := fun k hk heq => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (16 + k) := by bv_omega
      exact hp (heq ▸ ha ▸ hstackIn (16 + k) (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := fun k hk heq => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (24 + k) := by bv_omega
      exact hp (heq ▸ ha ▸ hstackIn (24 + k) (by omega))
    rw [hs3_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
    exact hs1_mem_outside p hp
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs3_mem_eq, perm_write64, perm_write64, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [hs3_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs1_lazy p hp))
  have hload_s3 : e.prog.CodeLoaded s3.mem := by
    refine codeLoaded_of_mem_eq hBaseAdm.loaded ?_ hs3_perm hs3_lazy
    intro i hi; apply hs3_mem_outside
    have hlen : e.prog.code.length = bytes0.size := by rw [hProg, linkedWords, ofWords_code_length]; rfl
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      rw [hProg] at *; dsimp only [image, Within]
      have hpl := hBaseAdm.placed; rw [hText] at hpl
      have hlen_lt : i < 48 := by rw [hlen] at hi; exact hi
      have h64 : e.base.toNat + i < 2 ^ 64 := by omega
      have hbase : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).base = e.base := rfl
      rw [hbase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt h64, hText]
      omega
    exact fun hst => (hBaseAdm.stackApart _ hst).1 himg
  -- Step 3: mov x0, x1
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; have hf := hfetchAt ⟨3, by omega⟩ s3.mem (hProg ▸ hload_s3); simpa [linkedArr, dec3] using hf
  let s4 := e.prog.evalInst i3 s3
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 0#5) (addr a.epoch)).advancePC := by
    dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, i3, execLogicalShift]
    have hx1_3 : s3.readReg .W64 (.gpr 1#5) = addr a.epoch := by
      change s3.readReg64 (.gpr 1#5) = addr a.epoch
      rw [hs3_eq]; exact hs2_x1
    have hzr : s3.readReg .W64 .xzr = 0#64 := rfl
    have hsh : shiftVal .W64 (addr a.epoch) .LSL 0 = addr a.epoch := by simp [shiftVal, shift64]
    have hor : evalLogical .W64 .ORR 0#64 (addr a.epoch) s3.pstate = (addr a.epoch, none) := by
      simp [evalLogical]
    simp only [hx1_3, hzr, hsh, hor, State.writeReg]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; simp only [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.epoch := by
    rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide)]
  -- Step 4: add x1, sp, #32
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_mem, hs4_pc]; have hf := hfetchAt ⟨4, by omega⟩ s3.mem (hProg ▸ hload_s3); simpa [linkedArr, dec4] using hf
  let slotAddr := (s0.sp - 16#64).toNat
  have hSlotFit : Fits slotAddr 8 := by
    unfold Fits; dsimp only [slotAddr]
    have h16 : (e.state.sp - 16#64).toNat = e.state.sp.toNat - 16 := sp_sub16_toNat e.state.sp hsp48
    dsimp only [s0]; rw [h16]; have := e.state.sp.isLt; omega
  have hSlotAddrEq : addr slotAddr = s0.sp - 16#64 := by
    apply BitVec.eq_of_toNat_eq; unfold Lantern.Reference.addr; dsimp only [slotAddr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s0.sp - 16#64).isLt]
  have hSlotInStack : ∀ j < 8, stack e (addr slotAddr + BitVec.ofNat 64 j) := by
    intro j hj
    rw [hSlotAddrEq]
    have ha : s0.sp - 16#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (32 + j) := by bv_omega
    rw [ha]; exact hstackIn (32 + j) (by omega)
  let s5 := e.prog.evalInst i4 s4
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 1#5) (addr slotAddr)).advancePC := by
    dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, i4, execAddSubImm]
    have hadd : s4.sp + 32#64 = addr slotAddr := by
      rw [hs4_sp, hSlotAddrEq]; bv_omega
    simp only [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      show (32#12 : BitVec 12).zeroExtend 64 = 32#64 from by decide, hadd, State.writeReg,
      Bool.false_eq_true, ↓reduceIte]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + 20#64 := by rw [hs5_eq]; simp only [State.advancePC, State.writeReg64, hs4_pc]; bv_omega
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_sp : s5.sp = s0.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.epoch := by
    rw [hs5_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr slotAddr := by
    rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide)]
  -- Step 5: bl c1Base
  let i5 := Arm64.Instr.bl ((callImm (e.base + 20#64) c1Base).signExtend 64 <<< 2)
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_mem, hs5_pc]
    have hf := hfetchAt ⟨5, by omega⟩ s3.mem (hProg ▸ hload_s3)
    change e.prog.fetchMem s3.mem (e.base + 20#64) = decode (blWord (callImm (e.base + 20#64) c1Base)) at hf
    rw [hf, decode_blWord]
  let s6 := e.prog.evalInst i5 s5
  have hs6_eq : s6 = (s5.writeReg64 (.gpr 30#5) (e.base + 24#64)).setPC c1Base := by
    dsimp only [s6, Arm64.Program.evalInst, execInstWithSvc, i5]
    have hpc_off : e.base + 20#64 + ((callImm (e.base + 20#64) c1Base).signExtend 64 <<< 2) = c1Base := by
      rw [hReach1]; bv_omega
    rw [hs5_pc, hpc_off, show e.base + 20#64 + 4#64 = e.base + 24#64 by bv_omega]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = c1Base := by rw [hs6_eq]; rfl
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq]; exact hs5_mem
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hs5_sp
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.epoch := by
    rw [hs6_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)).trans hs5_x0
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr slotAddr := by
    rw [hs6_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide)).trans hs5_x1
  have hs6_x30 : s6.readReg64 (.gpr 30#5) = e.base + 24#64 := by
    rw [hs6_eq, readReg64_setPC]
    change (s5.writeReg64 (.gpr 30#5) (e.base + 24#64)).readReg64 (.gpr 30#5) = e.base + 24#64
    exact writeReg64_readReg64_same s5 30#5 (by decide) (e.base + 24#64)
  have hs6_saved : ∀ k, 18 ≤ k → k ≤ 28 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    dsimp only [argReg]
    rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 _ _ hne30,
      hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 _ _ hne1,
      hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 _ _ hne0,
      hs3_eq, readReg64_advancePC, readReg64_setMem,
      hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 _ _ hne29,
      hs1_eq, readReg64_advancePC, writeReg64_sp_readReg64_gpr, readReg64_setMem]
  -- Call Callee 1: lantern_compute_start_slot_at_epoch
  have hSlotAl : slotAddr % 8 = 0 := by
    have h16 : slotAddr = e.state.sp.toNat - 16 := by dsimp only [slotAddr, s0]; exact sp_sub16_toNat e.state.sp hsp48
    omega
  let c1Args : ComputeStartSlotAtEpoch.Args := ⟨a.preset, a.epoch, slotAddr⟩
  have hc1Ent : c1Spec.entry (fun p => s6.mem.read8 p) c1Args := by
    refine ⟨hEpochAl, hSlotAl, hEpochFit, hSlotFit, ?_⟩
    by_cases hlt : a.epoch + 8 ≤ slotAddr
    · exact Or.inl hlt
    · right
      have hne : ∀ j < 8, ∀ k < 8, addr a.epoch + BitVec.ofNat 64 j ≠ addr slotAddr + BitVec.ofNat 64 k := by
        intro j hj k hk heq
        exact hNotStackRead (32 + k) (by omega) (Or.inr (by
          have ha : s0.sp - 48#64 + BitVec.ofNat 64 (32 + k) = addr slotAddr + BitVec.ofNat 64 k := by
            rw [hSlotAddrEq]; exact sp_sub48_add_32k_eq_sub16 s0.sp k
          rw [ha, ← heq]; exact within_of_add hEpochFit hj))
      by_cases h2le : slotAddr + 8 ≤ a.epoch
      · exact h2le
      · exfalso
        have h2 : slotAddr < a.epoch + 8 := Nat.lt_of_not_le hlt
        have h1 : a.epoch < slotAddr + 8 := by omega
        by_cases hle : a.epoch ≤ slotAddr
        · refine hne (slotAddr - a.epoch) (by omega) 0 (by omega) ?_
          rw [BitVec.add_zero]
          exact (addr_add_nat a.epoch (slotAddr - a.epoch) (by unfold Fits at hSlotFit; omega)).trans
            (congrArg addr (by omega))
        · refine hne 0 (by omega) (a.epoch - slotAddr) (by omega) ?_
          rw [BitVec.add_zero]
          exact ((addr_add_nat slotAddr (a.epoch - slotAddr) (by unfold Fits at hEpochFit; omega)).trans
            (congrArg addr (by omega))).symm
  let eC1 : Contract.Env :=
    { state := s6
      prog := Arm64.Program.ofWords c1Base (c1Words a.preset).toList
      base := c1Base
      textBytes := 36
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hc1Load : eC1.prog.CodeLoaded s6.mem := by
    refine codeLoaded_of_mem_eq hLoad1 ?_ (fun p => by rw [hs6_mem]; exact hs3_perm p)
      (fun p hp => by rw [hs6_mem]; exact hs3_lazy p hp)
    intro i hi
    have hlen : eC1.prog.code.length = 36 := by
      simp [eC1, ofWords_code_length]; cases a.preset <;> decide
    have hpl : c1Base.toNat + 36 ≤ 2 ^ 64 := by
      have hcl := hLoad1; rw [Arm64.Program.CodeLoaded] at hcl; rw [← hlen]; exact hcl.2.1
    have hsub : (eC1.prog.base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
      change (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i
      rw [hlen] at hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : c1Base.toNat + i < 2 ^ 64)]
    rw [hs6_mem]; apply hs3_mem_outside; apply hNotStk1
    unfold Within; rw [hsub]; rw [hlen] at hi; omega
  have hC1Img : Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.HasImage eC1
      { os := none, preset := a.preset, fork := some .phase0, imageIdx := if a.preset = .mainnet then 0 else 1 } := by
    dsimp only [eC1]
    refine ⟨rfl, ?_, rfl, rfl⟩
    cases hp : a.preset <;> rfl
  have hc1Adm : Lantern.ARM64.lantern_compute_start_slot_at_epoch.machine.admissible eC1 s6.mem.read8 c1Args := by
    refine ⟨⟨⟨{ os := none, preset := a.preset, fork := some .phase0, imageIdx := if a.preset = .mainnet then 0 else 1 },
        by cases a.preset <;> decide, hC1Img⟩, ?_⟩,
      ⟨{ os := none, preset := a.preset, fork := some .phase0, imageIdx := if a.preset = .mainnet then 0 else 1 },
        by cases a.preset <;> decide, rfl, hC1Img⟩⟩
    refine
      { loaded := hc1Load
        placed := by
          have hcl := hc1Load; rw [Arm64.Program.CodeLoaded] at hcl
          have hlen : eC1.prog.code.length = 36 := by
            dsimp only [eC1]; rw [ofWords_code_length]; cases a.preset <;> decide
          have hbase : eC1.prog.base = c1Base := rfl
          have hcl21 := hcl.2.1
          rw [hbase, hlen] at hcl21
          exact hcl21
        running := hs6_run
        pc := by simpa [eC1] using hs6_pc
        memory := fun _ => rfl
        argCount := by dsimp only [c1Args, ComputeStartSlotAtEpoch.argList]; simp
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa [eC1, c1Args, ComputeStartSlotAtEpoch.argList, addr, argReg] using hs6_x0
          · simpa [eC1, c1Args, ComputeStartSlotAtEpoch.argList, addr, argReg] using hs6_x1
        argFit := fun x hx => by
          simp only [ComputeStartSlotAtEpoch.argList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> unfold Fits at hEpochFit hSlotFit <;> dsimp only [c1Args] <;> omega
        spAligned := by
          change s6.sp.toNat % 16 = 0
          have hto : s6.sp.toNat = e.state.sp.toNat - 48 := by
            rw [hs6_sp]; exact sp_sub48_toNat e.state.sp hsp48
          omega
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by unfold stack at hp; dsimp only [eC1] at hp; omega
        dataApart := fun p hp hc => by
          change Within slotAddr 8 p at hp
          change Within c1Base.toNat 36 p at hc
          have hst : stack e p := by
            obtain ⟨j, hj, rfl⟩ : ∃ j < 8, p = addr slotAddr + BitVec.ofNat 64 j := by
              refine ⟨p.toNat - slotAddr, by unfold Within at hp; omega, ?_⟩
              apply BitVec.eq_of_toNat_eq; unfold Within at hp
              simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
                Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : p.toNat - slotAddr < 2 ^ 64)]; omega
            exact hSlotInStack j hj
          exact hNotStk1 p hc hst
        stackPerm := fun p hp => by unfold stack at hp; dsimp only [eC1] at hp; omega
        readPerm := fun p hp => by
          change Within a.epoch 8 p at hp
          have hpv : spec.readable m a p := Or.inr hp
          rw [hs6_mem]; refine canRead_of_perm_mono hs3_perm hs3_lazy p 1 (hBaseAdm.readPerm p hpv)
        writePerm := fun p hp => by
          change Within slotAddr 8 p at hp
          have hst : stack e p := by
            obtain ⟨j, hj, rfl⟩ : ∃ j < 8, p = addr slotAddr + BitVec.ofNat 64 j := by
              refine ⟨p.toNat - slotAddr, by unfold Within at hp; omega, ?_⟩
              apply BitVec.eq_of_toNat_eq; unfold Within at hp
              simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
                Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : p.toNat - slotAddr < 2 ^ 64)]; omega
            exact hSlotInStack j hj
          have hsp := hBaseAdm.stackPerm p hst
          rw [hs6_mem]; refine ⟨canRead_of_perm_mono hs3_perm hs3_lazy p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq hs3_perm]; exact hsp.2 }
  obtain ⟨⟨fc1, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_compute_start_slot_at_epoch.equal eC1 s6.mem.read8 c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 evsC1) ⟨evsC1, hwC1, rfl⟩
  obtain ⟨hPermC1, hLazyC1, hLenC1, hReadsC1, hWritesC1, hLowC1, hTgtC1⟩ :=
    c1_trace_info eC1 s6.mem.read8 c1Args hc1Ent hc1Adm hwC1
  have hfc1_run : fc1.status = .Running := hwC1.alive
  have hfc1_pc : fc1.pc = e.base + 24#64 := by simpa [Contract.ret, eC1, argReg, hs6_x30] using hRetC1.1
  have hfc1_sp : fc1.sp = s0.sp - 48#64 := by simpa [eC1, hs6_sp] using hRetC1.2.1
  have hfc1_mem_outside : ∀ p, ¬Within slotAddr 8 p → fc1.mem.read8 p = s6.mem.read8 p := fun p hp =>
    hGC1.unchanged p hp (fun h => h) (fun hst => by
      change Contract.stack eC1 p at hst; unfold Contract.stack at hst; dsimp only [eC1] at hst; omega)
  have hfc1_perm : ∀ p, fc1.mem.perm p = s0.mem.perm p := fun p => by rw [hPermC1, hs6_mem, hs3_perm]
  have hfc1_lazy : ∀ p, s0.mem.isLazyFree p = false → fc1.mem.isLazyFree p = false := fun p hp =>
    hLazyC1 p (by rw [hs6_mem]; exact hs3_lazy p hp)
  have hfc1_load : e.prog.CodeLoaded fc1.mem := by
    refine codeLoaded_of_mem_eq hBaseAdm.loaded ?_ hfc1_perm hfc1_lazy
    intro i hi
    have hlen : e.prog.code.length = bytes0.size := by rw [hProg, linkedWords, ofWords_code_length]; rfl
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      rw [hProg] at *; dsimp only [image, Within]
      have hpl := hBaseAdm.placed; rw [hText] at hpl
      have hlen_lt : i < 48 := by rw [hlen] at hi; exact hi
      have h64 : e.base.toNat + i < 2 ^ 64 := by omega
      have hbase : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).base = e.base := rfl
      rw [hbase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt h64, hText]
      omega
    have hnst : ¬stack e (e.prog.base + BitVec.ofNat 64 i) := fun hst => (hBaseAdm.stackApart _ hst).1 himg
    have hnsl : ¬Within slotAddr 8 (e.prog.base + BitVec.ofNat 64 i) := fun hw => by
      apply hnst
      have hw' : Within slotAddr 8 (e.prog.base + BitVec.ofNat 64 i) := hw
      have hsub : (e.prog.base + BitVec.ofNat 64 i).toNat - slotAddr < 8 := by unfold Within at hw'; omega
      rw [eq_addr_add_of_within hSlotFit hw']
      exact hSlotInStack _ hsub
    rw [hfc1_mem_outside _ hnsl, hs6_mem, hs3_mem_outside _ hnst]
  -- Epilogue helper
  let run_epilogue (sEnd : Arm64.State) (hRunE : sEnd.status = .Running)
      (hPcE : sEnd.pc = e.base + 40#64) (hSpE : sEnd.sp = s0.sp - 48#64)
      (hLoadE : e.prog.CodeLoaded sEnd.mem)
      (hPermE : ∀ p, sEnd.mem.perm p = s0.mem.perm p)
      (hLazyE : ∀ p, s0.mem.isLazyFree p = false → sEnd.mem.isLazyFree p = false)
      (hStkSave : ∀ j < 16, sEnd.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) =
          s1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j)) :=
    run_epilogue_fn e c1Base c2Base hProg hMkEv hfetchAt s0 s1 sEnd rfl hsp48 hsp16 hcr_off hs1_mem_eq
      hRunE hPcE hSpE hLoadE hPermE hLazyE hStkSave
  -- Common caller prefix accesses & helper lemmas
  have ha0 : (e.mkEvent i0 s0).accesses = [{ write := true, address := s0.sp - 48#64, bytes := 8 },
      { write := true, address := s0.sp - 40#64, bytes := 8 }] := by
    rw [hMkEv]; dsimp only [mkEv, i0, dataAccesses, evalAddrMode, State.readReg64, s0]
    rw [sp_add_neg48, (sp_sub40_eq e.state.sp).symm]
  have ha1 : (e.mkEvent i1 s1).accesses = [] := by rw [hMkEv]; rfl
  have ha2 : (e.mkEvent i2 s2).accesses = [{ write := true, address := s0.sp - 32#64, bytes := 8 },
      { write := true, address := s0.sp - 24#64, bytes := 8 }] := by
    rw [hMkEv]; simp [mkEv, i2, dataAccesses, evalAddrMode, State.readReg64, hs2_sp, sp_sub48_add16, sp_sub32_add8]
  have ha3 : (e.mkEvent i3 s3).accesses = [] := by rw [hMkEv]; rfl
  have ha4 : (e.mkEvent i4 s4).accesses = [] := by rw [hMkEv]; rfl
  have ha5 : (e.mkEvent i5 s5).accesses = [] := by rw [hMkEv]; rfl
  have hEpochFitAddr : u64At s6.mem.read8 a.epoch = u64At m a.epoch := by
    apply readLE_eq_of_pointwise; intro j hj
    have hnst : ¬stack e (addr (a.epoch + j)) := fun hst => (hBaseAdm.stackApart _ hst).2.1 (Or.inr (by
      have hlt : a.epoch + j < 2 ^ 64 := by unfold Fits at hEpochFit; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
    rw [hs6_mem, hs3_mem_outside _ hnst, hBaseAdm.memory]
  -- Step 6: cbnz x0, +16
  have hf6 : e.prog.fetchMem fc1.mem fc1.pc = some i6 := by
    rw [hfc1_pc]; have hf := hfetchAt ⟨6, by omega⟩ fc1.mem (hProg ▸ hfc1_load); simpa [linkedArr, dec6] using hf
  have hs6_read_x0_zero : fc1.readReg64 (.gpr 0#5) = 0#64 ↔
      (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 := by
    have hres := hGC1.result
    dsimp only [c1Spec, ComputeStartSlotAtEpoch.spec, project] at hres
    rw [hEpochFitAddr, ComputeStartSlotAtEpoch.ref_eq_if a.preset (u64At m a.epoch) (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)] at hres
    by_cases hov : (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0
    · simp only [hov, ↓reduceIte] at hres
      have h0 : fc1.readReg64 (.gpr 0#5) = 0#64 := BitVec.eq_of_toNat_eq (by simpa [argReg, Status.OK] using hres.1)
      simp [hov, h0]
    · simp only [hov, ↓reduceIte] at hres
      have hne : fc1.readReg64 (.gpr 0#5) ≠ 0#64 := fun heq => by
        have h0 : (fc1.readReg64 (argReg 0)).toNat = 0 := by change (fc1.readReg64 (.gpr 0#5)).toNat = 0; rw [heq]; rfl
        rw [h0] at hres; cases hres
      simp [hov, hne]
  by_cases hov : (u64At m a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0
  · -- Overflow path (14 steps total)
    have hx0_ne : fc1.readReg64 (.gpr 0#5) ≠ 0#64 := by
      intro h0; exact hov (hs6_read_x0_zero.mp h0)
    have hcond : ((fc1.readReg64 (.gpr 0#5) == 0#64) != true) = true := by simp [hx0_ne]
    let s7 := e.prog.evalInst i6 fc1
    have hs7_eq : s7 = fc1.setPC (fc1.pc + 16#64) := by
      dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, i6]
      simp only [State.readReg, hcond, ↓reduceIte]
    have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hfc1_run
    have hs7_pc : s7.pc = e.base + 40#64 := by rw [hs7_eq]; dsimp only [State.setPC]; rw [hfc1_pc, add_24_16_eq]
    have hs7_sp : s7.sp = s0.sp - 48#64 := by rw [hs7_eq]; exact hfc1_sp
    have hs7_mem : s7.mem = fc1.mem := by rw [hs7_eq]; rfl
    have hs7_x0 : s7.readReg64 (argReg 0) = fc1.readReg64 (argReg 0) := by rw [hs7_eq]; rfl
    have hStkSave7 : ∀ j < 16, s7.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) =
        s1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
      intro j hj
      have hnotSl : ¬Within slotAddr 8 (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
        intro hw; unfold Within at hw
        have hto : (s0.sp - 48#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 48 + j :=
          sp_sub48_add_j_toNat e.state.sp hsp48 j hj
        have h16 : slotAddr = e.state.sp.toNat - 16 := by
          dsimp only [slotAddr, s0]; exact sp_sub16_toNat e.state.sp hsp48
        omega
      have hnotMid : ∀ k < 8, s0.sp - 48#64 + BitVec.ofNat 64 j ≠ s0.sp - 32#64 + BitVec.ofNat 64 k ∧
          s0.sp - 48#64 + BitVec.ofNat 64 j ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := fun k hk =>
        ⟨sp_sub48_add_j_ne_sub32_k s0.sp j k hj hk, sp_sub48_add_j_ne_sub24_k s0.sp j k hj hk⟩
      rw [hs7_mem, hfc1_mem_outside _ hnotSl, hs6_mem, hs3_mem_eq,
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => (hnotMid k hk).2),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => (hnotMid k hk).1)]
    obtain ⟨fF, evE, hWalkE, hfF_run, hfF_pc, hfF_sp, hfF_mem, hfF_x0, hfF_x29, hfF_saved,
      hevE_len, hevE_r, hevE_w, hevE_low, hevE_tgt⟩ :=
      run_epilogue s7 hs7_run hs7_pc hs7_sp (hs7_mem ▸ hfc1_load) (fun p => by rw [hs7_mem, hfc1_perm])
        (fun p hp => by rw [hs7_mem]; exact hfc1_lazy p hp) hStkSave7
    have hAfter6 : DWalk e.prog e.mkEvent 0 fc1 fF (e.mkEvent i6 fc1 :: evE) :=
      .step hfc1_run hf6 (by decide) hWalkE
    have hCompose1 :=
      dwalk_compose_call_rel
        (base1 := c1Base) (base2 := e.base)
        (w1 := (c1Words a.preset).toList)
        (w2 := linkedWords e.base c1Base c2Base)
        (mk1 := eC1.mkEvent) (mk2 := e.mkEvent)
        (fun i s => by rw [hMkEv]; rfl)
        (fun i s => by rw [hMkEv]; rfl)
        (fun i s ht => by
          rw [hMkEv]
          cases i <;> simp [eC1, Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.mkEv, isCall, mkEv] at ht ⊢)
        (k := 1) (by omega) (by simpa [eC1] using hwC1) hTgtC1 (by simpa [← hProg] using hAfter6)
    obtain ⟨evsC1_mk, hwC1Lifted0, hLenC1_eq, hAccC1_eq, hTgtC1_mk, hLowC1_eq⟩ := hCompose1
    have hwC1Lifted : DWalk e.prog e.mkEvent 1 s6 fF (evsC1_mk ++ (e.mkEvent i6 fc1 :: evE)) := by
      simpa [← hProg] using hwC1Lifted0
    let pfxEvs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
    let evs := pfxEvs ++ evsC1_mk ++ [e.mkEvent i6 fc1] ++ evE
    have hwFull : DWalk e.prog e.mkEvent 0 s0 fF evs := by
      simpa [evs, pfxEvs, List.cons_append, List.append_assoc] using
        DWalk.step hrun0 hf0 (by decide) (.step hs1_run hf1 (by decide) (.step hs2_run hf2 (by decide)
          (.step hs3_run hf3 (by decide) (.step hs4_run hf4 (by decide) (.step hs5_run hf5 (by simp [isReturn, depthAfter, i0, i1, i2, i3, i4, i5]) hwC1Lifted)))))
    have hStatusVal : (fF.readReg64 (argReg 0)).toNat = 4 := by
      rw [hfF_x0, hs7_x0]
      have hres := hGC1.result
      dsimp only [c1Spec, ComputeStartSlotAtEpoch.spec, project] at hres
      rw [hEpochFitAddr, ComputeStartSlotAtEpoch.ref_eq_if a.preset (u64At m a.epoch) (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)] at hres; simp only [hov, ↓reduceIte] at hres
      exact hres
    have hRefNone : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = none := by
      rw [ComputeStartSlotAtEpoch.ref_eq_if a.preset (u64At m a.epoch) (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)]; simp only [hov, ↓reduceIte]
    have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fF.mem.read8 p = m p := by
      intro p hnw hnst
      have hnsl : ¬Within slotAddr 8 p := fun hw => hnst (by
        obtain ⟨j, hj, rfl⟩ : ∃ j < 8, p = addr slotAddr + BitVec.ofNat 64 j := by
          refine ⟨p.toNat - slotAddr, by unfold Within at hw; omega, ?_⟩
          apply BitVec.eq_of_toNat_eq; unfold Within at hw
          simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
            Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : p.toNat - slotAddr < 2 ^ 64)]; omega
        exact hSlotInStack j hj)
      rw [hfF_mem, hs7_mem, hfc1_mem_outside p hnsl, hs6_mem, hs3_mem_outside p hnst, hBaseAdm.memory p]
    have hRet : Contract.Returned e fF := by
      refine ⟨hfF_pc, hfF_sp, ?_, ?_⟩
      · intro k hk1 hk2
        rcases (by omega : k = 29 ∨ (19 ≤ k ∧ k ≤ 28)) with rfl | ⟨hk1', hk2'⟩
        · exact hfF_x29
        · rw [hfF_saved k (by omega) hk2', hs7_eq, show (fc1.setPC (fc1.pc + 16#64)).readReg64 (argReg k) = fc1.readReg64 (argReg k) from rfl, hRetC1.2.2.1 k hk1 hk2, hs6_saved k (by omega) hk2']
      · rw [hfF_saved 18 (by omega) (by omega), hs7_eq, show (fc1.setPC (fc1.pc + 16#64)).readReg64 (argReg 18) = fc1.readReg64 (argReg 18) from rfl, hRetC1.2.2.2, hs6_saved 18 (by omega) (by omega)]
    have ha6 : (e.mkEvent i6 fc1).accesses = [] := by rw [hMkEv]; rfl
    have hAccR : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr a.epoch, bytes := 8 },
         { write := false, address := s0.sp - 48#64, bytes := 8 },
         { write := false, address := s0.sp - 40#64, bytes := 8 }] := by
      have h1 : (evsC1_mk.flatMap Event.accesses).filter (fun da => da.write == false) =
          [{ write := false, address := addr a.epoch, bytes := 8 }] := by rw [hAccC1_eq, hReadsC1]
      dsimp only [evs, pfxEvs]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filter_append, List.filter_cons, List.filter_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6,
        show (true == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, h1, hevE_r]
      rfl
    have hAccW : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s0.sp - 48#64, bytes := 8 },
         { write := true, address := s0.sp - 40#64, bytes := 8 },
         { write := true, address := s0.sp - 32#64, bytes := 8 },
         { write := true, address := s0.sp - 24#64, bytes := 8 }] := by
      have h1 : (evsC1_mk.flatMap Event.accesses).filter (fun da => da.write == true) = [] := by
        dsimp only [c1Args, eC1] at hWritesC1
        rw [hAccC1_eq, hWritesC1]
        have hne0 : ¬((u64At s6.mem.read8 a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0) := by
          rw [hEpochFitAddr]; exact hov
        simp only [hne0, ↓reduceIte]
      dsimp only [evs, pfxEvs]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filter_append, List.filter_cons, List.filter_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6,
        show (true == true) = true from rfl,
        ↓reduceIte, h1, hevE_w]
      rfl
    have hReadsEq : dataBytes e false evs =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j)).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      have hfs1 : (List.map (fun k => s0.sp - 48#64 + BitVec.ofNat 64 k) (List.range 8)).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq
        simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
        simp [hstackIn j (by omega)]
      have hfs2 : (List.map (fun k => s0.sp - 40#64 + BitVec.ofNat 64 k) (List.range 8)).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq
        simp only [List.mem_map, List.mem_range] at hq; rcases hq with ⟨j, hj, rfl⟩
        have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := sp_sub40_add_j_eq s0.sp j
        simp [ha, hstackIn (8 + j) (by omega)]
      dsimp only [dataBytes]; rw [hAccR]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
        List.filter_append, hfs1, hfs2]
    have hWritesEq : dataBytes e true evs = [] := by
      dsimp only [dataBytes]; rw [hAccW]
      rw [List.filter_eq_nil_iff]; intro q hq
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, DataAccess.addresses,
        List.mem_map, List.mem_range] at hq
      rcases hq with ⟨da, rfl | rfl | rfl | rfl, j, hj, rfl⟩
      · have hj8 : j < 8 := hj; simp [hstackIn j (by omega)]
      · have hj8 : j < 8 := hj
        have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := sp_sub40_add_j_eq s0.sp j
        simp [ha, hstackIn (8 + j) (by omega)]
      · have hj8 : j < 8 := hj
        have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := sp_sub32_add_j_eq s0.sp j
        simp [ha, hstackIn (16 + j) (by omega)]
      · have hj8 : j < 8 := hj
        have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := sp_sub24_add_j_eq s0.sp j
        simp [ha, hstackIn (24 + j) (by omega)]
    have hCallsEq : calls e evs = ["lantern_compute_start_slot_at_epoch"] := by
      have ht5 : (e.mkEvent i5 s5).target = some c1Base := by
        rw [hMkEv]; simp only [mkEv, i5]; rw [hs5_pc, callReach_add hReach1]
      have htC1' : evsC1_mk.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC1_mk ev hev]
      have htE' : evE.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hevE_tgt ev hev]
      have ht0 : (e.mkEvent i0 s0).target = none := by rw [hMkEv]; rfl
      have ht1 : (e.mkEvent i1 s1).target = none := by rw [hMkEv]; rfl
      have ht2 : (e.mkEvent i2 s2).target = none := by rw [hMkEv]; rfl
      have ht3 : (e.mkEvent i3 s3).target = none := by rw [hMkEv]; rfl
      have ht4 : (e.mkEvent i4 s4).target = none := by rw [hMkEv]; rfl
      have ht6 : (e.mkEvent i6 fc1).target = none := by rw [hMkEv]; rfl
      dsimp only [calls, evs, pfxEvs]
      simp [List.filterMap_append, ht0, ht1, ht2, ht3, ht4, ht5, ht6, htC1', htE', hName1]
    have hStepsEq : evs.length = 14 := by
      dsimp only [evs, pfxEvs]
      have hlC : evsC1_mk.length = 5 := by
        dsimp only [c1Args, eC1] at hLenC1
        rw [hLenC1_eq, hLenC1]
        have hne0 : ¬((u64At s6.mem.read8 a.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0) := by
          rw [hEpochFitAddr]; exact hov
        simp only [hne0, ↓reduceIte]
      simp [List.length_append, hlC, hevE_len]
    have hStackLe : stackUse e evs ≤ 48 := by
      apply stackUse_le_of_all; intro ev hev
      have hlowC : ∀ ev' ∈ evsC1_mk, (s0.sp - ev'.low).toNat ≤ 48 := by
        intro ev' hev'
        have hm : ev'.low ∈ evsC1.map Event.low := by rw [← hLowC1_eq]; exact List.mem_map_of_mem hev'
        obtain ⟨evC, hevC, hEq⟩ := List.mem_map.mp hm
        rw [← hEq, hLowC1 evC hevC]; dsimp only [eC1]; rw [hs6_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      dsimp only [evs, pfxEvs] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (((rfl | rfl | rfl | rfl | rfl | rfl) | hevC) | rfl) | hevE
      · rw [hMkEv]; dsimp only [mkEv]; rw [sub_self_toNat]; decide
      · rw [hMkEv]; dsimp only [mkEv]; change (s0.sp - s1.sp).toNat ≤ 48; rw [hs1_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      · rw [hMkEv]; dsimp only [mkEv]; change (s0.sp - s2.sp).toNat ≤ 48; rw [hs2_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      · rw [hMkEv]; dsimp only [mkEv]; change (s0.sp - s3.sp).toNat ≤ 48; rw [hs3_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      · rw [hMkEv]; dsimp only [mkEv]; change (s0.sp - s4.sp).toNat ≤ 48; rw [hs4_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      · rw [hMkEv]; dsimp only [mkEv]; change (s0.sp - s5.sp).toNat ≤ 48; rw [hs5_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      · exact hlowC ev hevC
      · rw [hMkEv]; dsimp only [mkEv]; change (s0.sp - fc1.sp).toNat ≤ 48; rw [hfc1_sp, sub_sub_48_toNat]; exact Nat.le_refl _
      · rcases hevE_low ev hevE with h1 | h2
        · rw [h1, sub_sub_48_toNat]; exact Nat.le_refl _
        · rw [h2, sub_self_toNat]; decide
    have hGuar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e fF evs) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · dsimp only [spec, Contract.project]
        rw [GetBlockRoot.result_overflow_iff _ _ _ _ hRefNone]
        refine ⟨hStatusVal, fun j hj => ?_⟩
        have hnst : ¬stack e (addr (a.out + j)) := fun hst =>
          (hBaseAdm.stackApart _ hst).2.2 (by
            rw [← addr_add_nat _ j (by unfold Fits at hOutFit; omega)]
            exact within_of_add hOutFit hj)
        have hnsl : ¬Within slotAddr 8 (addr (a.out + j)) := fun hw => hnst (by
          obtain ⟨k, hk, heq⟩ : ∃ k < 8, addr (a.out + j) = addr slotAddr + BitVec.ofNat 64 k := by
            refine ⟨(addr (a.out + j)).toNat - slotAddr, by unfold Within at hw; omega, ?_⟩
            apply BitVec.eq_of_toNat_eq; unfold Within at hw
            simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega : slotAddr < 2 ^ 64),
              Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega : a.out + j < 2 ^ 64)] at hw ⊢
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [heq]; exact hSlotInStack k hk)
        change fF.mem.read8 (addr (a.out + j)) = m (addr (a.out + j))
        rw [hfF_mem, hs7_mem, hfc1_mem_outside _ hnsl, hs6_mem, hs3_mem_outside _ hnst, hBaseAdm.memory _]
      · intro p hp; dsimp only [Contract.project] at hp; rw [hWritesEq] at hp; simp at hp
      · intro p hp; dsimp only [Contract.project] at hp; rw [hReadsEq] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩; exact Or.inl (Or.inr (within_of_add hEpochFit hj))
      · intro p hnw _ hnst; exact hUnch p hnw hnst
      · intro _ _ hp; cases hp
      · intro _; rfl
      · intro c hc; dsimp only [Contract.project] at hc; rw [hCallsEq] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp [spec]
      · simpa [spec, stackBytes, Contract.project] using hStackLe
      · change evs.length ≤ stepBound m a
        have hs : stepBound m a = 14 := by
          dsimp only [stepBound]; exact if_t _ _ hov
        rw [hs, hStepsEq]; exact Nat.le_refl _
    refine ⟨fF, evs, hwFull, hGuar, hRet, ?_, ?_, ?_, ?_⟩
    · dsimp only [Contract.project]; rw [hReadsEq, if_t _ _ hov]; simp only [List.append_nil]
    · dsimp only [Contract.project]; rw [hWritesEq, if_f _ _ (fun ⟨h, _⟩ => by simp [hov] at h)]; rfl
    · dsimp only [Contract.project]; rw [hCallsEq, if_t _ _ hov]
    · dsimp only [Contract.project, stepBound]; rw [hStepsEq, if_t _ _ hov]
  · -- Non-overflow path
    exact eval_nonoverflow e m a hBaseAdm hText hMkEv c1Base c2Base hProg hReach1 hReach2 hName1 hName2
      hLoad2 hNotStk2 hStateAl hStateFit hEpochFit hOutAl hOutFit hApart1 hApart2
      s0 s1 s2 s3 s4 s5 s6 fc1 rfl hrun0 hs1_run hs2_run hs3_run hs4_run hs5_run hsp48 hBaseAdm.spAligned
      hstackIn hNotStackRead hNotStackWrite hfetchAt hcr_off hs1_mem_eq hs3_mem_eq hs3_mem_outside
      hs3_perm hs3_lazy hs6_mem hs6_sp hs6_saved slotAddr hSlotAddrEq hSlotAl hSlotFit hSlotInStack
      (by dsimp only [slotAddr, s0]; exact sp_sub16_toNat e.state.sp hsp48)
      i0 i1 i2 i3 i4 i5 hf0 hf1 hf2 hf3 hf4 hf5 rfl rfl rfl rfl rfl rfl
      hs1_sp hs2_sp hs3_sp hs4_sp hs5_sp ha0 ha1 ha2 ha3 ha4 ha5
      (by rw [hMkEv]; rfl) (by rw [hMkEv]; rfl) (by rw [hMkEv]; rfl)
      (by rw [hMkEv]; rfl) (by rw [hMkEv]; rfl)
      (by rw [hMkEv]; simp only [mkEv, i5]; rw [hs5_pc, callReach_add hReach1])
      (fun fEnd tail htail => by
        refine .step hrun0 hf0 (by decide) (.step hs1_run hf1 (by decide) (.step hs2_run hf2 (by decide)
          (.step hs3_run hf3 (by decide) (.step hs4_run hf4 (by decide)
            (.step hs5_run hf5 (by simp [isReturn, depthAfter, i0, i1, i2, i3, i4, i5]) htail))))))
      eC1 c1Args rfl rfl rfl rfl evsC1 hwC1 hGC1.result hRetC1 hLenC1 hReadsC1 hWritesC1 hLowC1 hTgtC1 rfl
      hfc1_run hfc1_pc hfc1_sp hfc1_mem_outside hfc1_perm hfc1_lazy hfc1_load
      run_epilogue hEpochFitAddr hf6 hs6_read_x0_zero hov

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt hadm
  rcases hadm with ⟨⟨_, hBaseAdm⟩, hCP⟩
  obtain ⟨f, evs, hw, hGuar, hRet, _, _, _, _⟩ := eval_fn e m a hEnt hBaseAdm hCP
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' r' ⟨evs', hw', hr'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw' hw
  rw [hr']
  exact ⟨hGuar, hRet⟩

private def pubFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Contract.Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Contract.stack, Contract.image, Within, hbase, htb, hsb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt1 hEnt2 hadm1 hadm2 hpub hnonsec hex1 hex2
  rcases hadm1 with ⟨⟨_, hBase1⟩, hCP1⟩
  rcases hadm2 with ⟨⟨_, hBase2⟩, hCP2⟩
  obtain ⟨f₁', evs₁', hw₁', _, _, hrds₁, hwrs₁, hcls₁, hstp₁⟩ := eval_fn e₁ m₁ a hEnt1 hBase1 hCP1
  obtain ⟨f₂', evs₂', hw₂', _, _, hrds₂, hwrs₂, hcls₂, hstp₂⟩ := eval_fn e₂ m₂ a hEnt2 hBase2 hCP2
  rcases hex1 with ⟨evs₁, hw₁, hr₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hr₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
  have hpf := pubFilter_eq hpub
  have hEpochEq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    apply readLE_eq_of_pointwise; intro j hj
    apply hnonsec _ _ (fun hs => False.elim hs)
    right
    rw [← addr_add_nat a.epoch j (by have hf := hEnt1.2.2.2.1; unfold Fits at hf; omega)]
    exact within_of_add hEnt1.2.2.2.1 hj
  have hStSlotEq : u64At m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) =
      u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
    apply readLE_eq_of_pointwise; intro j hj
    apply hnonsec _ _ (fun hs => False.elim hs)
    left
    have hbb : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hlt : a.state + GetBlockRootAtSlot.beaconStateSlotOffset + j < 2 ^ 64 := by
      have hf := hEnt1.2.1; unfold Fits at hf; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hFilterEq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (pubFilter e₁) = xs.filter (pubFilter e₂) := fun xs => by rw [hpf]
  rw [hr₁, hr₂, hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂, hstp₁, hstp₂]
  change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change (List.filter (pubFilter e₁) _) = (List.filter (pubFilter e₂) _)
    rw [hFilterEq, hEpochEq, hStSlotEq]
  · change (List.filter (pubFilter e₁) _) = (List.filter (pubFilter e₂) _)
    rw [hFilterEq, hEpochEq, hStSlotEq]
  · simp [hEpochEq]
  · simp [stepBound, hEpochEq, hStSlotEq]

namespace Witness

private def wArgs : Args := ⟨.minimal, 0x100000, 0x180000, 0x200000⟩
private def wBase : BitVec 64 := 0x1000#64
private def wC1Base : BitVec 64 := 0x2000#64
private def wC2Base : BitVec 64 := 0x3000#64
private def wSp : BitVec 64 := 0x400000#64
private def wRet : BitVec 64 := 0x500000#64
private def wCallerProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wC1Base wC2Base)
private def wC1Prog : Arm64.Program := Arm64.Program.ofWords wC1Base (c1Words .minimal).toList
private def wC2Prog : Arm64.Program := Arm64.Program.ofWords wC2Base (c2Words .minimal).toList
private def wCode0 : Arm64.Memory := mkCodeMem wBase wCallerProg
private def wCode1 : Arm64.Memory := mkCodeMem wC1Base wC1Prog
private def wCode2 : Arm64.Memory := mkCodeMem wC2Base wC2Prog

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
         (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) ∨
         (0x3fffd0 ≤ p.toNat ∧ p.toNat < 0x400000) then
        some (some Perm.rw, 0#8)
      else if 0x1000 ≤ p.toNat ∧ p.toNat < 0x1030 then wCode0.cells p
      else if 0x2000 ≤ p.toNat ∧ p.toNat < 0x2024 then wCode1.cells p
      else if 0x3000 ≤ p.toNat ∧ p.toNat < 0x3048 then wCode2.cells p
      else none }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.epoch)
  let s3 := s2.writeReg64 (argReg 2) (addr wArgs.out)
  let s4 := s3.writeReg64 (argReg 30) wRet
  let s5 := s4.writeReg64 .sp wSp
  { s5 with pc := wBase, mem := wMem, status := .Running }

private def wCalleeName (p : BitVec 64) : String :=
  if p = wC1Base then "lantern_compute_start_slot_at_epoch"
  else if p = wC2Base then "lantern_get_block_root_at_slot"
  else ""

private def wEnv : Contract.Env :=
  { state := wState
    prog := wCallerProg
    base := wBase
    textBytes := bytes0.size
    calleeName := wCalleeName
    mkEvent := mkEv
    stackBytes := 48
    entryOffset := 0 }

private theorem wCode0_loaded : wCallerProg.CodeLoaded wCode0 :=
  mkCodeMem_codeLoaded wBase (linkedArr wBase wC1Base wC2Base) (by decide) (by decide)

private theorem wCode1_loaded : wC1Prog.CodeLoaded wCode1 :=
  mkCodeMem_codeLoaded wC1Base (c1Words .minimal) (by decide) (by decide)

private theorem wCode2_loaded : wC2Prog.CodeLoaded wCode2 :=
  mkCodeMem_codeLoaded wC2Base (c2Words .minimal) (by decide) (by decide)

private theorem wLoaded0 : wCallerProg.CodeLoaded wMem := by
  have hbaseLoad := wCode0_loaded
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hlen : wCallerProg.code.length = 48 := by decide
  have hi48 : i < 48 := hlen ▸ hi
  have haddr : (wCallerProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hnotData : ¬((0x100000 ≤ (wCallerProg.base + BitVec.ofNat 64 i).toNat ∧ (wCallerProg.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
      (0x180000 ≤ (wCallerProg.base + BitVec.ofNat 64 i).toNat ∧ (wCallerProg.base + BitVec.ofNat 64 i).toNat < 0x180008) ∨
      (0x200000 ≤ (wCallerProg.base + BitVec.ofNat 64 i).toNat ∧ (wCallerProg.base + BitVec.ofNat 64 i).toNat < 0x200020) ∨
      (0x3fffd0 ≤ (wCallerProg.base + BitVec.ofNat 64 i).toNat ∧ (wCallerProg.base + BitVec.ofNat 64 i).toNat < 0x400000)) := by
    rw [haddr]; omega
  have hin : 0x1000 ≤ (wCallerProg.base + BitVec.ofNat 64 i).toNat ∧ (wCallerProg.base + BitVec.ofNat 64 i).toNat < 0x1030 := by
    rw [haddr]; omega
  have hcell : wMem.cells (wCallerProg.base + BitVec.ofNat 64 i) = wCode0.cells (wCallerProg.base + BitVec.ofNat 64 i) := by
    dsimp only [wMem]; simp only [hnotData, ite_false, hin]; rfl
  change wMem.read8 (wCallerProg.base + BitVec.ofNat 64 i) = wCallerProg.code[i] ∧
    wMem.perm (wCallerProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wCallerProg.base + BitVec.ofNat 64 i) = false
  have hpt := hbaseLoad.2.2 i hi
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wLoaded1 : wC1Prog.CodeLoaded wMem := by
  have hbaseLoad := wCode1_loaded
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hlen : wC1Prog.code.length = 36 := by decide
  have hi36 : i < 36 := hlen ▸ hi
  have haddr : (wC1Prog.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wC1Base + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC1Base.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hnotData : ¬((0x100000 ≤ (wC1Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC1Prog.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
      (0x180000 ≤ (wC1Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC1Prog.base + BitVec.ofNat 64 i).toNat < 0x180008) ∨
      (0x200000 ≤ (wC1Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC1Prog.base + BitVec.ofNat 64 i).toNat < 0x200020) ∨
      (0x3fffd0 ≤ (wC1Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC1Prog.base + BitVec.ofNat 64 i).toNat < 0x400000)) := by
    rw [haddr]; omega
  have hnot0 : ¬(0x1000 ≤ (wC1Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC1Prog.base + BitVec.ofNat 64 i).toNat < 0x1030) := by
    rw [haddr]; omega
  have hin : 0x2000 ≤ (wC1Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC1Prog.base + BitVec.ofNat 64 i).toNat < 0x2024 := by
    rw [haddr]; omega
  have hcell : wMem.cells (wC1Prog.base + BitVec.ofNat 64 i) = wCode1.cells (wC1Prog.base + BitVec.ofNat 64 i) := by
    dsimp only [wMem]; simp only [hnotData, hnot0, ite_false, hin]; rfl
  change wMem.read8 (wC1Prog.base + BitVec.ofNat 64 i) = wC1Prog.code[i] ∧
    wMem.perm (wC1Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC1Prog.base + BitVec.ofNat 64 i) = false
  have hpt := hbaseLoad.2.2 i hi
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wLoaded2 : wC2Prog.CodeLoaded wMem := by
  have hbaseLoad := wCode2_loaded
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hlen : wC2Prog.code.length = 72 := by decide
  have hi72 : i < 72 := hlen ▸ hi
  have haddr : (wC2Prog.base + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
    change (wC2Base + BitVec.ofNat 64 i).toNat = 0x3000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC2Base.toNat = 0x3000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hnotData : ¬((0x100000 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
      (0x180000 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x180008) ∨
      (0x200000 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x200020) ∨
      (0x3fffd0 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x400000)) := by
    rw [haddr]; omega
  have hnot0 : ¬(0x1000 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x1030) := by
    rw [haddr]; omega
  have hnot1 : ¬(0x2000 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x2024) := by
    rw [haddr]; omega
  have hin : 0x3000 ≤ (wC2Prog.base + BitVec.ofNat 64 i).toNat ∧ (wC2Prog.base + BitVec.ofNat 64 i).toNat < 0x3048 := by
    rw [haddr]; omega
  have hcell : wMem.cells (wC2Prog.base + BitVec.ofNat 64 i) = wCode2.cells (wC2Prog.base + BitVec.ofNat 64 i) := by
    dsimp only [wMem]; simp only [hnotData, hnot0, hnot1, ite_false, hin]; rfl
  change wMem.read8 (wC2Prog.base + BitVec.ofNat 64 i) = wC2Prog.code[i] ∧
    wMem.perm (wC2Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC2Prog.base + BitVec.ofNat 64 i) = false
  have hpt := hbaseLoad.2.2 i hi
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, wC2Base, rfl, ?_, ?_, by decide, by decide,
    wLoaded1, wLoaded2, ?_, ?_⟩
  · unfold CallReach callImm; decide
  · unfold CallReach callImm; decide
  · intro q hq
    unfold Within at hq
    change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2024 at hq
    intro hst
    simp [Contract.stack, wEnv, show wState.sp = wSp from rfl, wSp] at hst
    omega
  · intro q hq
    unfold Within at hq
    change 0x3000 ≤ q.toNat ∧ q.toNat < 0x3048 at hq
    intro hst
    simp [Contract.stack, wEnv, show wState.sp = wSp from rfl, wSp] at hst
    omega

theorem wNonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, fun p => wMem.read8 p, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset⟩⟩
  · show spec.entry (fun p => wMem.read8 p) wArgs
    dsimp only [spec, GetBlockRoot.spec, GetBlockRoot.entry, Fits, Apart,
      GetBlockRootAtSlot.beaconStateMinBytes, wArgs]
    decide
  · refine
      { loaded := wLoaded0
        placed := by change (0x1000#64 : BitVec 64).toNat + 48 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | _ + 3 => change _ < 3 at hi; omega
        argFit := fun x hx => by
          simp [argsList, wArgs] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Contract.stack, wEnv, show wState.sp = wSp from rfl, wSp] at hp
          refine ⟨?_, ?_, ?_⟩
          · unfold image Within; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1030); omega
          · rintro (h | h)
            · change Within wArgs.state (GetBlockRootAtSlot.beaconStateMinBytes wArgs.preset) p at h
              dsimp only [Within, wArgs, GetBlockRootAtSlot.beaconStateMinBytes] at h; omega
            · change Within wArgs.epoch 8 p at h
              dsimp only [Within, wArgs] at h; omega
          · intro hw; change Within wArgs.out 32 p at hw; dsimp only [Within, wArgs] at hw; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200020 at hw
          unfold image Within at hc; change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1030 at hc; omega
        stackPerm := fun p hp => by
          simp [Contract.stack, wEnv, show wState.sp = wSp from rfl, wSp] at hp
          have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) ∨
              (0x3fffd0 ≤ p.toNat ∧ p.toNat < 0x400000) := Or.inr (Or.inr (Or.inr hp))
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp only [wMem, hcond, ite_true]
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]
          decide
        readPerm := fun p hp => by
          rcases hp with h | h
          · change Within wArgs.state (GetBlockRootAtSlot.beaconStateMinBytes wArgs.preset) p at h
            dsimp only [Within, wArgs, GetBlockRootAtSlot.beaconStateMinBytes] at h
            have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
                (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
                (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) ∨
                (0x3fffd0 ≤ p.toNat ∧ p.toNat < 0x400000) := Or.inl h
            have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp only [wMem, hcond, ite_true]
            simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]; decide
          · change Within wArgs.epoch 8 p at h
            dsimp only [Within, wArgs] at h
            have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
                (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
                (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) ∨
                (0x3fffd0 ≤ p.toNat ∧ p.toNat < 0x400000) := Or.inr (Or.inl h)
            have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp only [wMem, hcond, ite_true]
            simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]; decide
        writePerm := fun p hp => by
          change Within wArgs.out 32 p at hp
          dsimp only [Within, wArgs] at hp
          have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) ∨
              (0x3fffd0 ≤ p.toNat ∧ p.toNat < 0x400000) := Or.inr (Or.inr (Or.inl hp))
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp only [wMem, hcond, ite_true]
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]; decide }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Witness.wNonVacuity

end Lantern.Proofs.ARM64.lantern_get_block_root

namespace Lantern.ARM64.lantern_get_block_root

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetBlockRoot.Args :=
  Lantern.Proofs.ARM64.lantern_get_block_root.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetBlockRoot.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_block_root.stepBound

theorem equal : Lantern.Reference.GetBlockRoot.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_block_root.equal

theorem publicTrace : Lantern.Reference.GetBlockRoot.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_block_root.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetBlockRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_block_root.nonVacuity

end Lantern.ARM64.lantern_get_block_root
