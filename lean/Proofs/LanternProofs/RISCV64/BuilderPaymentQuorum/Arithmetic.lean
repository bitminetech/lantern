import LanternProofs.RISCV64.BuilderPaymentQuorum.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.BuilderPaymentQuorum
private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]
theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

theorem step_div5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 60)
    (nz : s.reg 6#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iDiv5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iDiv5) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0262d2b3#32 := by
    rw [hPc, read32_linked s base k hi lo 60 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo 60 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have he := exec_DIVU (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 6#5 5#5 5#5 nz
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iDiv5 5#5 _ he
  have eq : cpuStep s iDiv5 = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) := by
    simp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep,nz,↓reduceIte]
  rw [eq]
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x0262d2b3#32 hw32 hnrvc iDiv5 (dec_div5 m hBoard) hret,hb',ha'⟩

theorem step_mul {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 54) :
    ∃ m', stepScalar.run m = .ok (some iMul) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iMul) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x026282b3#32 := by
    rw [hPc, read32_linked s base k hi lo 54 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo 54 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have he := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 6#5 5#5 5#5
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
  dsimp only at he
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iMul 5#5 _ he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x026282b3#32 hw32 hnrvc iMul (dec_mul m hBoard) hret,hb',ha'⟩

theorem step_mulhu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 46) :
    ∃ m', stepScalar.run m = .ok (some iMulhu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iMulhu) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0262b3b3#32 := by
    rw [hPc, read32_linked s base k hi lo 46 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo 46 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have he := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 6#5 5#5 7#5
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
  dsimp only at he
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iMulhu 7#5 _ he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x0262b3b3#32 hw32 hnrvc iMulhu (dec_mulhu m hBoard) hret,hb',ha'⟩

theorem step_cli6_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 44) :
    ∃ m', stepScalar.run m = .ok (some iCli6_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCli6_6) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x4319#16 := by
    rw [hPc, read16_linked s base k hi lo 44 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (6#12, zreg, .Regidx 6#5, .ADDI))
  have hexpand : (executeSupported iCli6_6).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 6#12 0#5 6#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (6#12 : BitVec 12).signExtend 64 = 6#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 6#5 6#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCli6_6 exp 6#5 6#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4319#16 hw16 (by decide) iCli6_6 (dec_cli6_6 m hBoard) hret, hboard', hagree'⟩


theorem step_cli6_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 58) :
    ∃ m', stepScalar.run m = .ok (some iCli6_10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCli6_10) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x4329#16 := by
    rw [hPc, read16_linked s base k hi lo 58 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (10#12, zreg, .Regidx 6#5, .ADDI))
  have hexpand : (executeSupported iCli6_10).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 10#12 0#5 6#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (10#12 : BitVec 12).signExtend 64 = 10#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 6#5 10#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCli6_10 exp 6#5 10#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4329#16 hw16 (by decide) iCli6_10 (dec_cli6_10 m hBoard) hret, hboard', hagree'⟩


theorem step_cli10_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 68) :
    ∃ m', stepScalar.run m = .ok (some iCli10_0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCli10_0) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base k hi lo 68 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported iCli10_0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 0#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCli10_0 exp 10#5 0#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4501#16 hw16 (by decide) iCli10_0 (dec_cli10_0 m hBoard) hret, hboard', hagree'⟩


theorem step_shift {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 40) :
    ∃ m', stepScalar.run m = .ok (some (iShift k)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iShift k)) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = (if k = .mainnet then 0x0052d293#32 else 0x0032d293#32) := by
    rw [hPc, read32_linked s base k hi lo 40 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo 40 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide

  have he := exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _)
    (if k = .mainnet then 5#6 else 3#6) 5#5 5#5 .SRLI
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 (iShift k) 5#5 _ he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    _ hw32 hnrvc (iShift k) (dec_shift k m hBoard) hret,hb',ha'⟩

theorem step_overflow {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 50) :
    ∃ m', stepScalar.run m = .ok (some iOverflow) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iOverflow) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x02039763#32 := by
    rw [hPc, read32_linked s base k hi lo 50 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo 50 (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte] <;> decide

  let next := setNextPC m (cpuAdvance s 4).pc
  have he := run_BTYPE_BNE next s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m _)) 7#5 0#5 46#13 (by decide) hm2
  have hz : s.reg 0#5 = 0#64 := rfl
  rw [hz] at he
  obtain ⟨m',hret,hb',ha'⟩ := retire_branch m s hAgree hBoard 4 iOverflow
    (decide (s.reg 7#5 ≠ 0#64)) (s.pc + (46#13 : BitVec 13).signExtend 64)
    (by by_cases ne : s.reg 7#5 ≠ 0#64 <;> simp [ne] at he ⊢ <;> exact he)
  have eq : cpuStep s iOverflow =
      {s with pc := if decide (s.reg 7#5 ≠ 0#64) then s.pc + (46#13 : BitVec 13).signExtend 64
        else (cpuAdvance s 4).pc} := by
    simp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep,iOverflow,decide_eq_true_eq]
  rw [eq]
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    _ hw32 hnrvc iOverflow (dec_overflow m hBoard) hret,hb',ha'⟩

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
