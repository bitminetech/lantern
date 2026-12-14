import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Frame
import LanternProofs.RISCV64.lantern_get_builder_bid_limit.Equal

/-! Exact observed staging instructions for all four RV64 scan sites. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 22000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

abbrev addi (imm : BitVec 12) (src dst : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx src, .Regidx dst, .ADDI))

abbrev stackStore (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_SDSP (off, .Regidx r))

abbrev stackLoad (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_LDSP (off, .Regidx r))

abbrev stackPtr (r : BitVec 3) (imm : BitVec 8) : instruction :=
  .Make_instruction_C (.C_ADDI4SPN (.Cregidx r, imm))

def stageAt (p : Preset) (sc : Scan) : Nat :=
  (match sc with
    | .packed => 0x2c
    | .words => 0x46
    | .feeAndHash => 0x6a
    | .transactions => 0x84) - (if p = .minimal then 2 else 0)

def linkAt (p : Preset) (sc : Scan) : Nat := stageAt p sc + 14

theorem stageCall (p : Preset) (sc : Scan) : linkAt p sc ∈ callSites p := by
  cases p <;> cases sc <;> decide

def halfAt (p : Preset) (i : Nat) : BitVec 16 :=
  (linkedByte p (i+1)).append (linkedByte p i)

def wordAt (p : Preset) (i : Nat) : BitVec 32 :=
  Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i

def spanWord (sc : Scan) : BitVec 32 := (BitVec.ofNat 12 sc.offset).append 0x48513#20

def lengthWord (sc : Scan) : BitVec 32 := (BitVec.ofNat 12 sc.length).append 0x00593#20

theorem stageWords (p : Preset) (sc : Scan) :
    let off := stageAt p sc
    off % 2 = 0 ∧ off + 26 ≤ (linkedBytes p).size ∧
      wordAt p off = spanWord sc ∧ wordAt p (off+4) = lengthWord sc ∧
      halfAt p (off+8) = 0xe42e#16 ∧ halfAt p (off+10) = 0x002c#16 ∧
      halfAt p (off+12) = 0x0810#16 ∧ halfAt p (off+22) = 0x6542#16 := by
  cases p <;> cases sc <;> decide

theorem decodeSpan (m : SailMachine) (b : ScalarBoard m) (sc : Scan) :
    (ext_decode (spanWord sc)).run m = .ok (addi (BitVec.ofNat 12 sc.offset) 9#5 10#5) m := by
  cases sc <;> unfold spanWord ext_decode encdec_backwards <;>
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true] <;> rfl

theorem decodeLength (m : SailMachine) (b : ScalarBoard m) (sc : Scan) :
    (ext_decode (lengthWord sc)).run m = .ok (addi (BitVec.ofNat 12 sc.length) 0#5 11#5) m := by
  cases sc <;> unfold lengthWord ext_decode encdec_backwards <;>
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

theorem decodeStackStore (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe42e#16).run m = .ok (stackStore 1#6 11#5) m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem decodeCountPtr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x002c#16).run m = .ok (stackPtr 3#3 2#8) m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem decodeFlagPtr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0810#16).run m = .ok (stackPtr 4#3 4#8) m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem decodeScanResult (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6542#16).run m = .ok (stackLoad 2#6 10#5) m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem step16At {base : Addr} {p : Preset} {m m' : SailMachine} {s : CPU}
    (win : RAMWindow base ((linkedBytes p).size + 2)) (align : base.toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (loaded : wrapperLoaded p base s)
    (off : Nat) (hoff : off + 2 ≤ (linkedBytes p).size) (heven : off % 2 = 0)
    (hpc : s.pc = base + addr off)
    (word : BitVec 16) (i : instruction) (hword : halfAt p off = word)
    (hc : isRVC word = true) (hdec : (ext_decode_compressed word).run m = .ok i m)
    (hret : (retireScalar 2 i).run m = .ok true m') : stepScalar.run m = .ok (some i) m' := by
  have hwin₂ : RAMWindow s.pc 2 := hpc ▸ win.offset (by omega)
  have hwin₄ : RAMWindow s.pc 4 := hpc ▸ win.offset (by omega)
  have hfit := win.2
  have hpca : s.pc.toNat % 2 = 0 := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2^64)]
    omega
  have hr : readValue s.mem s.pc 2 = word := by
    rw [hpc, readValue_code_2 s base _ _ off hoff loaded]
    exact hword
  exact stepScalar_rvc m m' s agree board hpca hwin₂ (fun _ => hwin₄)
    (fun _ => canReadSpan_of_ramWindow _ _ hwin₂) (fun _ => canReadSpan_of_ramWindow _ _ hwin₄)
    word hr hc i hdec hret

theorem addiAt {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (win : RAMWindow base (linkedBytes p).size) (align : base.toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (loaded : wrapperLoaded p base s)
    (off : Nat) (hoff : off + 4 ≤ (linkedBytes p).size) (heven : off % 2 = 0)
    (hpc : s.pc = base + addr off)
    (word : BitVec 32) (hword : wordAt p off = word)
    (hc : isRVC (halfAt p off) = false) (imm : BitVec 12) (src dst : Reg)
    (hd : (ext_decode word).run m = .ok (addi imm src dst) m) :
    ∃ m', stepScalar.run m = .ok (some (addi imm src dst)) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 4) dst (s.reg src + imm.signExtend 64)) ∧ SystemRegistersAgree m m' := by
  let next := setNextPC m (cpuAdvance s 4).pc
  have hx := exec_ITYPE next s (agree.regs.next _) imm src dst .ADDI
  obtain ⟨u, hret, hb, ha, hs⟩ := lantern_can_builder_cover_bid.retireGpr m s agree board 4 (addi imm src dst) dst
    (s.reg src + imm.signExtend 64) hx
  have hread : readValue s.mem s.pc 4 = word := by
    rw [hpc, readValue_code_4 s base _ _ off hoff loaded]
    exact hword
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base _ _ off (by omega) loaded]
    exact hc
  exact ⟨u, step32At win align board agree off hoff heven hpc word _ hread hrvc hd hret, hb, ha, hs⟩

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
