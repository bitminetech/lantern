import LeanRV64D.DecodeExt
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_base64urlImage
import LanternReference.Base64Url

/-!
Relocated RV64GC machine-code image and exact `LeanRV64D` decoder witnesses for
`lantern_base64url` (`common.o`).
-/
namespace Lantern.Proofs.RISCV64.lantern_base64url

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_base64url
open Lantern.Reference.Base64Url

def codeSize : Nat := 218
def rodataOff : Nat := 224
def textSize : Nat := 288

def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

theorem rawCodeBytes_length : rawCodeBytes.length = codeSize := by decide +kernel

private def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8))
    |>.set (off + 1) (w.extractLsb' 8 8))
    |>.set (off + 2) (w.extractLsb' 16 8))
    |>.set (off + 3) (w.extractLsb' 24 8)

private def patch16 (bs : List (BitVec 8)) (off : Nat) (hw : BitVec 16) : List (BitVec 8) :=
  (bs.set off (hw.extractLsb' 0 8)).set (off + 1) (hw.extractLsb' 8 8)

/-- `bytes0` with the 7 `lantern_base64url` ELF relocations resolved for `rodataOff = 224`. -/
def patchedCodeBytes : List (BitVec 8) :=
  let b1 := patch32 rawCodeBytes 0x04 0x0e0f8f93#32   -- addi t6, t6, 224 (`R_RISCV_PCREL_LO12_I`)
  let b2 := patch32 b1 0x0a 0x0665e963#32             -- bltu a1, t1, +0x72 (`R_RISCV_BRANCH` -> 0x7c)
  let b3 := patch16 b2 0x7a 0xb779#16                 -- c.j -0x72 (`R_RISCV_RVC_JUMP` -> 0x08)
  let b4 := patch16 b3 0x7c 0xcdb1#16                 -- c.beqz a1, +0x5c (`R_RISCV_RVC_BRANCH` -> 0xd8)
  let b5 := patch32 b4 0x86 0x0065e763#32             -- bltu a1, t1, +0x0e (`R_RISCV_BRANCH` -> 0x94)
  patch32 b5 0xbe 0x0065ed63#32                       -- bltu a1, t1, +0x1a (`R_RISCV_BRANCH` -> 0xd8)

theorem patchedCodeBytes_length : patchedCodeBytes.length = codeSize := by
  simp only [patchedCodeBytes, patch32, patch16, List.length_set, rawCodeBytes_length]

def alphaBytes : List (BitVec 8) :=
  (List.range 64).map fun k =>
    if hk : k < 64 then
      (alphabet[k]'(by rw [alphabet_size]; exact hk)).toBitVec
    else 0#8

theorem alphaBytes_length : alphaBytes.length = 64 := by decide

def imageCodeBytes : List (BitVec 8) :=
  patchedCodeBytes ++ List.replicate 6 0#8 ++ alphaBytes

theorem imageCodeBytes_length : imageCodeBytes.length = textSize := by
  simp only [imageCodeBytes, List.length_append, patchedCodeBytes_length, List.length_replicate,
    alphaBytes_length]
  rfl

theorem imageCodeBytes_rodata (k : Nat) (hk : k < 64) :
    imageCodeBytes[rodataOff + k]'(by rw [imageCodeBytes_length]; unfold rodataOff textSize; omega) =
      (alphabet[k]'(by rw [alphabet_size]; exact hk)).toBitVec := by
  have hpre : (patchedCodeBytes ++ List.replicate 6 0#8).length = rodataOff := by
    simp only [List.length_append, patchedCodeBytes_length, List.length_replicate]
    rfl
  have hge : (patchedCodeBytes ++ List.replicate 6 0#8).length ≤ rodataOff + k := by
    rw [hpre]; exact Nat.le_add_right _ _
  have hidx : (patchedCodeBytes ++ List.replicate 6 0#8 ++ alphaBytes)[rodataOff + k]'(by
      rw [List.length_append, hpre, alphaBytes_length]; unfold rodataOff; omega) =
      alphaBytes[rodataOff + k - (patchedCodeBytes ++ List.replicate 6 0#8).length]'(by
        rw [hpre, alphaBytes_length]; omega) :=
    List.getElem_append_right hge
  refine hidx.trans ?_
  simp only [hpre, Nat.add_sub_cancel_left, alphaBytes, List.getElem_map, List.getElem_range, hk, ↓reduceDIte]

/-! ## Sail decoder helpers (MISA + Machine privilege + zero mseccfg) -/

private theorem readReg_run (s : SailMachine) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) :
    (LeanRV64D.readReg r).run s = .ok v s := by
  simp [LeanRV64D.readReg, PreSail.readReg, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : SailMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : SailMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : SailMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_andM (x y : SailM Bool) (m : SailMachine) :
    ((x <&&> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => y.run m'
    | .ok false m' => .ok false m'
    | .error e m' => .error e m' := by
  simp only [andM, run_bind]
  cases x.run m with
  | ok b m' => cases b <;> rfl
  | error _ _ => rfl

private theorem run_orM (x y : SailM Bool) (m : SailMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m'
    | .ok false m' => y.run m'
    | .error e m' => .error e m' := by
  simp only [orM, run_bind]
  cases x.run m with
  | ok b m' => cases b <;> rfl
  | error _ _ => rfl

private theorem run_andM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <&&> y : SailM Bool).run m) = if b = true then y.run m else .ok false m := by
  cases b <;> rfl

private theorem run_orM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <||> y : SailM Bool).run m) = if b = true then .ok true m else y.run m := by
  cases b <;> rfl

theorem run_currentlyEnabled_zca (s : SailMachine)
    (h : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM,
      Functions.xlen, Functions.not, readReg_run s .misa _ h]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine)
    (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, readReg_run s .mseccfg 0 hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, readReg_run s .cur_privilege .Machine hp, hartSupports, run_andM]

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

/-! ## Decoded instruction AST constants (10 unique RVC + 17 unique base RV64I) -/

def inst_c_li_t1_3 : instruction := .Make_instruction_C (.C_LI (3#6, .Regidx 6#5))
def inst_c_slli_t0_16 : instruction := .Make_instruction_C (.C_SLLI (16#6, .Regidx 5#5))
def inst_c_slli_t1_8 : instruction := .Make_instruction_C (.C_SLLI (8#6, .Regidx 6#5))
def inst_c_addi_a0_3 : instruction := .Make_instruction_C (.C_ADDI (3#6, .Regidx 10#5))
def inst_c_addi_a1_neg3 : instruction := .Make_instruction_C (.C_ADDI (61#6, .Regidx 11#5))
def inst_c_addi_a2_1 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 12#5))
def inst_c_j_neg114 : instruction := .Make_instruction_C (.C_J (-57#11))
def inst_c_beqz_a1_92 : instruction := .Make_instruction_C (.C_BEQZ (46#8, .Cregidx 3#3))
def inst_c_li_t1_2 : instruction := .Make_instruction_C (.C_LI (2#6, .Regidx 6#5))
def inst_c_jr_ra : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def inst_auipc_t6_0 : instruction := .Make_instruction_U (.UTYPE (0#20, .Regidx 31#5, .AUIPC))
def inst_addi_t6_224 : instruction := .Make_instruction_I (.ITYPE (224#12, .Regidx 31#5, .Regidx 31#5, .ADDI))
def inst_bltu_a1_t1_114 : instruction := .Make_instruction_B (.BTYPE (114#13, .Regidx 6#5, .Regidx 11#5, .BLTU))
def inst_lbu_t0_a0_0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, true, 1))
def inst_lbu_t1_a0_1 : instruction := .Make_instruction_L (.LOAD (1#12, .Regidx 10#5, .Regidx 6#5, true, 1))
def inst_or_t0_t0_t1 : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .OR))
def inst_lbu_t1_a0_2 : instruction := .Make_instruction_L (.LOAD (2#12, .Regidx 10#5, .Regidx 6#5, true, 1))
def inst_srli_t1_t0_18 : instruction := .Make_instruction_S (.SHIFTIOP (18#6, .Regidx 5#5, .Regidx 6#5, .SRLI))
def inst_add_t2_t6_t1 : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 31#5, .Regidx 7#5, .ADD))
def inst_lbu_t2_t2_0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 7#5, .Regidx 7#5, true, 1))
def inst_sb_t2_a2_0 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 12#5, 1))
def inst_srli_t1_t0_12 : instruction := .Make_instruction_S (.SHIFTIOP (12#6, .Regidx 5#5, .Regidx 6#5, .SRLI))
def inst_andi_t1_t1_63 : instruction := .Make_instruction_I (.ITYPE (63#12, .Regidx 6#5, .Regidx 6#5, .ANDI))
def inst_srli_t1_t0_6 : instruction := .Make_instruction_S (.SHIFTIOP (6#6, .Regidx 5#5, .Regidx 6#5, .SRLI))
def inst_andi_t1_t0_63 : instruction := .Make_instruction_I (.ITYPE (63#12, .Regidx 5#5, .Regidx 6#5, .ANDI))
def inst_bltu_a1_t1_14 : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 6#5, .Regidx 11#5, .BLTU))
def inst_bltu_a1_t1_26 : instruction := .Make_instruction_B (.BTYPE (26#13, .Regidx 6#5, .Regidx 11#5, .BLTU))

private theorem decode16_helper (s : SailMachine) (hw : BitVec 16) (ast : instruction)
    (h : (encdec_compressed_backwards hw).run s = .ok ast s) :
    (ext_decode_compressed hw).run s = .ok ast s := h

private theorem decode32_helper (s : SailMachine) (w : BitVec 32) (ast : instruction)
    (h : (encdec_backwards w).run s = .ok ast s) :
    (ext_decode w).run s = .ok ast s := h

set_option linter.unusedSimpArgs false in
private theorem dec16_common (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x430d#16).run s = .ok inst_c_li_t1_3 s ∧
    (encdec_compressed_backwards 0x02c2#16).run s = .ok inst_c_slli_t0_16 s ∧
    (encdec_compressed_backwards 0x0322#16).run s = .ok inst_c_slli_t1_8 s ∧
    (encdec_compressed_backwards 0x050d#16).run s = .ok inst_c_addi_a0_3 s ∧
    (encdec_compressed_backwards 0x15f5#16).run s = .ok inst_c_addi_a1_neg3 s ∧
    (encdec_compressed_backwards 0x0605#16).run s = .ok inst_c_addi_a2_1 s ∧
    (encdec_compressed_backwards 0xb779#16).run s = .ok inst_c_j_neg114 s ∧
    (encdec_compressed_backwards 0xcdb1#16).run s = .ok inst_c_beqz_a1_92 s ∧
    (encdec_compressed_backwards 0x4309#16).run s = .ok inst_c_li_t1_2 s ∧
    (encdec_compressed_backwards 0x8082#16).run s = .ok inst_c_jr_ra s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s hm] <;>
    rfl)

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_part1 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine)
    (hs : s.regs.get? .mseccfg = some 0) :
    (encdec_backwards 0x00000f97#32).run s = .ok inst_auipc_t6_0 s ∧
    (encdec_backwards 0x0e0f8f93#32).run s = .ok inst_addi_t6_224 s ∧
    (encdec_backwards 0x0665e963#32).run s = .ok inst_bltu_a1_t1_114 s ∧
    (encdec_backwards 0x00054283#32).run s = .ok inst_lbu_t0_a0_0 s ∧
    (encdec_backwards 0x00154303#32).run s = .ok inst_lbu_t1_a0_1 s ∧
    (encdec_backwards 0x0062e2b3#32).run s = .ok inst_or_t0_t0_t1 s ∧
    (encdec_backwards 0x00254303#32).run s = .ok inst_lbu_t1_a0_2 s ∧
    (encdec_backwards 0x0122d313#32).run s = .ok inst_srli_t1_t0_18 s ∧
    (encdec_backwards 0x006f83b3#32).run s = .ok inst_add_t2_t6_t1 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs] <;>
    rfl)

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_part2 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine)
    (hs : s.regs.get? .mseccfg = some 0) :
    (encdec_backwards 0x0003c383#32).run s = .ok inst_lbu_t2_t2_0 s ∧
    (encdec_backwards 0x00760023#32).run s = .ok inst_sb_t2_a2_0 s ∧
    (encdec_backwards 0x00c2d313#32).run s = .ok inst_srli_t1_t0_12 s ∧
    (encdec_backwards 0x03f37313#32).run s = .ok inst_andi_t1_t1_63 s ∧
    (encdec_backwards 0x0062d313#32).run s = .ok inst_srli_t1_t0_6 s ∧
    (encdec_backwards 0x03f2f313#32).run s = .ok inst_andi_t1_t0_63 s ∧
    (encdec_backwards 0x0065e763#32).run s = .ok inst_bltu_a1_t1_14 s ∧
    (encdec_backwards 0x0065ed63#32).run s = .ok inst_bltu_a1_t1_26 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs] <;>
    rfl)

theorem dec_0x430d (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x430d#16).run s = .ok inst_c_li_t1_3 s :=
  decode16_helper s _ _ (dec16_common s hm).1

theorem dec_0x02c2 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x02c2#16).run s = .ok inst_c_slli_t0_16 s :=
  decode16_helper s _ _ (dec16_common s hm).2.1

theorem dec_0x0322 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x0322#16).run s = .ok inst_c_slli_t1_8 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.1

theorem dec_0x050d (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x050d#16).run s = .ok inst_c_addi_a0_3 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.1

theorem dec_0x15f5 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x15f5#16).run s = .ok inst_c_addi_a1_neg3 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.2.1

theorem dec_0x0605 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x0605#16).run s = .ok inst_c_addi_a2_1 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.2.2.1

theorem dec_0xb779 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0xb779#16).run s = .ok inst_c_j_neg114 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.2.2.2.1

theorem dec_0xcdb1 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0xcdb1#16).run s = .ok inst_c_beqz_a1_92 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.2.2.2.2.1

theorem dec_0x4309 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x4309#16).run s = .ok inst_c_li_t1_2 s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.2.2.2.2.2.1

theorem dec_0x8082 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst_c_jr_ra s :=
  decode16_helper s _ _ (dec16_common s hm).2.2.2.2.2.2.2.2.2

theorem dec_0x00000f97 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00000f97#32).run s = .ok inst_auipc_t6_0 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).1

theorem dec_0x0e0f8f93 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0e0f8f93#32).run s = .ok inst_addi_t6_224 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.1

theorem dec_0x0665e963 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0665e963#32).run s = .ok inst_bltu_a1_t1_114 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.1

theorem dec_0x00054283 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00054283#32).run s = .ok inst_lbu_t0_a0_0 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.2.1

theorem dec_0x00154303 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00154303#32).run s = .ok inst_lbu_t1_a0_1 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.2.2.1

theorem dec_0x0062e2b3 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0062e2b3#32).run s = .ok inst_or_t0_t0_t1 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.2.2.2.1

theorem dec_0x00254303 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00254303#32).run s = .ok inst_lbu_t1_a0_2 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.2.2.2.2.1

theorem dec_0x0122d313 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0122d313#32).run s = .ok inst_srli_t1_t0_18 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.2.2.2.2.2.1

theorem dec_0x006f83b3 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x006f83b3#32).run s = .ok inst_add_t2_t6_t1 s :=
  decode32_helper s _ _ (dec32_part1 s hp hs).2.2.2.2.2.2.2.2

theorem dec_0x0003c383 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0003c383#32).run s = .ok inst_lbu_t2_t2_0 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).1

theorem dec_0x00760023 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00760023#32).run s = .ok inst_sb_t2_a2_0 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.1

theorem dec_0x00c2d313 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00c2d313#32).run s = .ok inst_srli_t1_t0_12 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.2.1

theorem dec_0x03f37313 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x03f37313#32).run s = .ok inst_andi_t1_t1_63 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.2.2.1

theorem dec_0x0062d313 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0062d313#32).run s = .ok inst_srli_t1_t0_6 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.2.2.2.1

theorem dec_0x03f2f313 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x03f2f313#32).run s = .ok inst_andi_t1_t0_63 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.2.2.2.2.1

theorem dec_0x0065e763 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0065e763#32).run s = .ok inst_bltu_a1_t1_14 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.2.2.2.2.2.1

theorem dec_0x0065ed63 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0065ed63#32).run s = .ok inst_bltu_a1_t1_26 s :=
  decode32_helper s _ _ (dec32_part2 s hp hs).2.2.2.2.2.2.2

/-- Instruction halfword / word reader from `imageCodeBytes` at offset `off`. -/
def codeHalfAt (off : Nat) : BitVec 16 :=
  (imageCodeBytes[off + 1]!).append (imageCodeBytes[off]!)

def codeWordAt (off : Nat) : BitVec 32 :=
  (codeHalfAt (off + 2)).append (codeHalfAt off)

end Lantern.Proofs.RISCV64.lantern_base64url
