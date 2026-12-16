import LanternProofs.RISCV64.GloasConsolidation.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GloasConsolidation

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

open Lantern.Reference.GloasConsolidation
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

private theorem mult_signed_low (x y : BitVec 64) :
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
private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem step_div5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 66) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 66 p → canRead p 1 = true)
    (hCode : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 6))
    (nz : s.reg 6#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iDiv5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iDiv5) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0262d2b3#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 6) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 6) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have he := exec_DIVU (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 6#5 5#5 5#5 nz
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iDiv5 5#5 _ he
  have eq : cpuStep s iDiv5 = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) := by
    simp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep,nz,↓reduceIte]
  rw [eq]
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x0262d2b3#32 hw32 hnrvc iDiv5 (dec_div5 m hBoard) hret,hb',ha'⟩

theorem step_div7 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 66) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 66 p → canRead p 1 = true)
    (hCode : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 18))
    (nz : s.reg 6#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iDiv7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iDiv7) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0262d3b3#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 18) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 18) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have he := exec_DIVU (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 6#5 5#5 7#5 nz
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iDiv7 7#5 _ he
  have eq : cpuStep s iDiv7 = cpuPut (cpuAdvance s 4) 7#5
      (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) := by
    simp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep,nz,↓reduceIte]
  rw [eq]
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x0262d3b3#32 hw32 hnrvc iDiv7 (dec_div7 m hBoard) hret,hb',ha'⟩

theorem step_lui {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 66) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 66 p → canRead p 1 = true)
    (hCode : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 10)) :
    ∃ m', stepScalar.run m = .ok (some iLui) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x3b9ad337#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 10) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 10) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iLui 6#5 _
    (exec_UTYPE_LUI _ 0x3b9ad#20 6#5)
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x3b9ad337#32 hw32 hnrvc iLui (dec_lui m hBoard) hret,hb',ha'⟩

theorem step_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 66) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 66 p → canRead p 1 = true)
    (hCode : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 14)) :
    ∃ m', stepScalar.run m = .ok (some iAddi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0xa0030313#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 14) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 14) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 0xa00#12 6#5 6#5 .ADDI
  dsimp only at he
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iAddi 6#5 _ he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0xa0030313#32 hw32 hnrvc iAddi (dec_addi m hBoard) hret,hb',ha'⟩

theorem step_mul {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 66) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 66 p → canRead p 1 = true)
    (hCode : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 22)) :
    ∃ m', stepScalar.run m = .ok (some iMul) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iMul) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x026382b3#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 22) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 22) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have he := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 6#5 7#5 5#5
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
  dsimp only at he
  rw [mult_signed_low] at he
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iMul 5#5 _ he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x026382b3#32 hw32 hnrvc iMul (dec_mul m hBoard) hret,hb',ha'⟩

end Lantern.Proofs.RISCV64.GloasConsolidation
