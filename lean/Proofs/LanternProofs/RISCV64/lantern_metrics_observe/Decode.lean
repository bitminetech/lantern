import LanternProofs.RISCV64.lantern_metrics_observe.Execution

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem decode0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x618c#16).run m = .ok (cLd 3 3) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6210#16).run m = .ok (cLd 4 4) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x53283#32).run m = .ok (ld 5 10 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x285#16).run m = .ok (cAddi 5 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x553023#32).run m = .ok (sd 5 10 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x853283#32).run m = .ok (ld 5 10 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x92b2#16).run m = .ok (cAdd 5 12) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x553423#32).run m = .ok (sd 5 10 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

private theorem lowDifferent {n : Nat} {x y : BitVec n}
    (h : x.extractLsb' 0 12 ≠ y.extractLsb' 0 12) : x ≠ y :=
  fun eq => h (congrArg (fun b : BitVec n => b.extractLsb' 0 12) eq)

private theorem lowExtract {x : BitVec 32} (len : Nat) (h : 12 ≤ len) :
    (x.extractLsb' 0 len).extractLsb' 0 12 = x.extractLsb' 0 12 :=
  BitVec.extractLsb'_extractLsb'_of_le h

theorem decode24 (p : Relocated) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (descriptorHi p)).run m = .ok (auipc 5 p.descriptorUpper) m := by
  have hop : Sail.BitVec.extractLsb (descriptorHi p) 6 0 = 23#7 := by
    unfold descriptorHi
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 7 ≤ 12)
  have hrd : Sail.BitVec.extractLsb (descriptorHi p) 11 7 = 5#5 := by
    unfold descriptorHi
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 7 + 5 ≤ 12)
  have hpad : Sail.BitVec.extractLsb (descriptorHi p) 11 0 = 663#12 := by
    unfold descriptorHi
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 12 ≤ 12)
  have hfix : (descriptorHi p).extractLsb' 0 12 = _ := hpad
  have hnop : descriptorHi p ≠ 0x0100000f#32 := by
    apply lowDifferent
    rw [hfix]
    decide
  have hpause : Sail.BitVec.extractLsb (descriptorHi p) 14 0 ≠ 24595#15 := by
    apply lowDifferent
    change ((descriptorHi p).extractLsb' 0 15).extractLsb' 0 12 ≠ _
    rw [lowExtract 15 (by decide), hfix]
    decide
  have hntl : Sail.BitVec.extractLsb (descriptorHi p) 19 0 ≠ 0x00033#20 := by
    apply lowDifferent
    change ((descriptorHi p).extractLsb' 0 20).extractLsb' 0 12 ≠ _
    rw [lowExtract 20 (by decide), hfix]
    decide
  have hhigh : Sail.BitVec.extractLsb (descriptorHi p) 31 12 = p.descriptorUpper :=
    BitVec.extractLsb'_append_eq_left
  have hnop' := beq_false_of_ne hnop
  have hpause' := beq_false_of_ne hpause
  have hntl' := beq_false_of_ne hntl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, hnop, hpause, hntl, hnop', hpause', hntl', hop, hrd, hpad, hhigh,
    encdec_uop_backwards, encdec_iop_backwards] <;> rfl

theorem decode28 (p : Relocated) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (descriptorLo p)).run m = .ok (addi 5 5 p.descriptorLower) m := by
  have hop : Sail.BitVec.extractLsb (descriptorLo p) 6 0 = 19#7 := by
    unfold descriptorLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 7 ≤ 20)
  have hrd : Sail.BitVec.extractLsb (descriptorLo p) 11 7 = 5#5 := by
    unfold descriptorLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 7 + 5 ≤ 20)
  have hpad : Sail.BitVec.extractLsb (descriptorLo p) 11 0 = 659#12 := by
    unfold descriptorLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 12 ≤ 20)
  have hfix : (descriptorLo p).extractLsb' 0 12 = _ := hpad
  have hnop : descriptorLo p ≠ 0x0100000f#32 := by
    apply lowDifferent
    rw [hfix]
    decide
  have hpause : Sail.BitVec.extractLsb (descriptorLo p) 14 0 ≠ 24595#15 := by
    apply lowDifferent
    change ((descriptorLo p).extractLsb' 0 15).extractLsb' 0 12 ≠ _
    rw [lowExtract 15 (by decide), hfix]
    decide
  have hntl : Sail.BitVec.extractLsb (descriptorLo p) 19 0 ≠ 0x00033#20 := by
    apply lowDifferent
    change ((descriptorLo p).extractLsb' 0 20).extractLsb' 0 12 ≠ _
    rw [lowExtract 20 (by decide), hfix]
    decide
  have hfunct3 : Sail.BitVec.extractLsb (descriptorLo p) 14 12 = 0#3 := by
    unfold descriptorLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 12 + 3 ≤ 20)
  have hrs1 : Sail.BitVec.extractLsb (descriptorLo p) 19 15 = 5#5 := by
    unfold descriptorLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 15 + 5 ≤ 20)
  have hhigh : Sail.BitVec.extractLsb (descriptorLo p) 31 20 = p.descriptorLower :=
    BitVec.extractLsb'_append_eq_left
  have hnop' := beq_false_of_ne hnop
  have hpause' := beq_false_of_ne hpause
  have hntl' := beq_false_of_ne hntl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, hnop, hpause, hntl, hnop', hpause', hntl', hop, hrd, hpad, hhigh,
    encdec_uop_backwards, encdec_iop_backwards, hfunct3, hrs1] <;> rfl

theorem decode32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x459313#32).run m = .ok (shift 6 11 4) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode36 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x929a#16).run m = .ok (cAdd 5 6) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode38 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x2e303#32).run m = .ok (lwu 6 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode42 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x82e383#32).run m = .ok (lwu 7 5 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode46 (p : Relocated) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (limitsHi p)).run m = .ok (auipc 28 p.limitsUpper) m := by
  have hop : Sail.BitVec.extractLsb (limitsHi p) 6 0 = 23#7 := by
    unfold limitsHi
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 7 ≤ 12)
  have hrd : Sail.BitVec.extractLsb (limitsHi p) 11 7 = 28#5 := by
    unfold limitsHi
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 7 + 5 ≤ 12)
  have hpad : Sail.BitVec.extractLsb (limitsHi p) 11 0 = 3607#12 := by
    unfold limitsHi
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 12 ≤ 12)
  have hfix : (limitsHi p).extractLsb' 0 12 = _ := hpad
  have hnop : limitsHi p ≠ 0x0100000f#32 := by
    apply lowDifferent
    rw [hfix]
    decide
  have hpause : Sail.BitVec.extractLsb (limitsHi p) 14 0 ≠ 24595#15 := by
    apply lowDifferent
    change ((limitsHi p).extractLsb' 0 15).extractLsb' 0 12 ≠ _
    rw [lowExtract 15 (by decide), hfix]
    decide
  have hntl : Sail.BitVec.extractLsb (limitsHi p) 19 0 ≠ 0x00033#20 := by
    apply lowDifferent
    change ((limitsHi p).extractLsb' 0 20).extractLsb' 0 12 ≠ _
    rw [lowExtract 20 (by decide), hfix]
    decide
  have hhigh : Sail.BitVec.extractLsb (limitsHi p) 31 12 = p.limitsUpper :=
    BitVec.extractLsb'_append_eq_left
  have hnop' := beq_false_of_ne hnop
  have hpause' := beq_false_of_ne hpause
  have hntl' := beq_false_of_ne hntl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, hnop, hpause, hntl, hnop', hpause', hntl', hop, hrd, hpad, hhigh,
    encdec_uop_backwards, encdec_iop_backwards] <;> rfl

theorem decode50 (p : Relocated) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (limitsLo p)).run m = .ok (addi 28 28 p.limitsLower) m := by
  have hop : Sail.BitVec.extractLsb (limitsLo p) 6 0 = 19#7 := by
    unfold limitsLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 7 ≤ 20)
  have hrd : Sail.BitVec.extractLsb (limitsLo p) 11 7 = 28#5 := by
    unfold limitsLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 7 + 5 ≤ 20)
  have hpad : Sail.BitVec.extractLsb (limitsLo p) 11 0 = 3603#12 := by
    unfold limitsLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 12 ≤ 20)
  have hfix : (limitsLo p).extractLsb' 0 12 = _ := hpad
  have hnop : limitsLo p ≠ 0x0100000f#32 := by
    apply lowDifferent
    rw [hfix]
    decide
  have hpause : Sail.BitVec.extractLsb (limitsLo p) 14 0 ≠ 24595#15 := by
    apply lowDifferent
    change ((limitsLo p).extractLsb' 0 15).extractLsb' 0 12 ≠ _
    rw [lowExtract 15 (by decide), hfix]
    decide
  have hntl : Sail.BitVec.extractLsb (limitsLo p) 19 0 ≠ 0x00033#20 := by
    apply lowDifferent
    change ((limitsLo p).extractLsb' 0 20).extractLsb' 0 12 ≠ _
    rw [lowExtract 20 (by decide), hfix]
    decide
  have hfunct3 : Sail.BitVec.extractLsb (limitsLo p) 14 12 = 0#3 := by
    unfold limitsLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 12 + 3 ≤ 20)
  have hrs1 : Sail.BitVec.extractLsb (limitsLo p) 19 15 = 28#5 := by
    unfold limitsLo
    exact BitVec.extractLsb'_append_eq_of_add_le (by decide : 15 + 5 ≤ 20)
  have hhigh : Sail.BitVec.extractLsb (limitsLo p) 31 20 = p.limitsLower :=
    BitVec.extractLsb'_append_eq_left
  have hnop' := beq_false_of_ne hnop
  have hpause' := beq_false_of_ne hpause
  have hntl' := beq_false_of_ne hntl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, hnop, hpause, hntl, hnop', hpause', hntl', hop, hrd, hpad, hhigh,
    encdec_uop_backwards, encdec_iop_backwards, hfunct3, hrs1] <;> rfl

theorem decode54 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x392#16).run m = .ok (cShift 7 4) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode56 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9e1e#16).run m = .ok (cAdd 28 7) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode58 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4e81#16).run m = .ok (cClear 29) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode60 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x6ef963#32).run m = .ok (bgeu 29 6 18) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode64 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xe3f03#32).run m = .ok (ld 30 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode68 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xcf7563#32).run m = .ok (bgeu 30 12 10) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode72 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe41#16).run m = .ok (cAddi 28 16) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode74 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe85#16).run m = .ok (cAddi 29 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode76 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xbfc5#16).run m = .ok (cJump (-8)) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode78 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe8e#16).run m = .ok (cShift 29 3) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9eaa#16).run m = .ok (cAdd 29 10) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode82 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10ebf03#32).run m = .ok (ld 30 29 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode86 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf05#16).run m = .ok (cAddi 30 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode88 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1eeb823#32).run m = .ok (sd 30 29 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards] <;> rfl

theorem decode92 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (cClear 10) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode94 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok (retInst) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

end Lantern.Proofs.RISCV64.lantern_metrics_observe
