import LanternProofs.RISCV64.BaseReward.RootRun

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement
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

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem step_div6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo rh rl i)
    (hPc : s.pc = base + BitVec.ofNat 64 42)
    (nz : s.reg 5#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iDiv6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iDiv6) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x02535333#32 := by
    rw [hPc, read32_linked s base hi lo rh rl 42 (by decide) hCode]
    simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo rh rl 42 (by decide) hCode]
    simp [linkedByte] <;> decide
  have he := exec_DIVU (setNextPC m (cpuAdvance s 4).pc) s
    (hAgree.regs.next _) 5#5 6#5 6#5 nz
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iDiv6 6#5 _ he
  have eq : cpuStep s iDiv6 = cpuPut (cpuAdvance s 4) 6#5
      (BitVec.ofNat 64 ((s.reg 6#5).toNat / (s.reg 5#5).toNat)) := by
    simp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep,nz,↓reduceIte]
  rw [eq]
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x02535333#32 hw32 hnrvc iDiv6 (dec_div6 m hBoard) hret,hb',ha'⟩

theorem step_lui {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo rh rl i)
    (hPc : s.pc = base + BitVec.ofNat 64 32) :
    ∃ m', stepScalar.run m = .ok (some iLui) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x001dd337#32 := by
    rw [hPc, read32_linked s base hi lo rh rl 32 (by decide) hCode]
    simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo rh rl 32 (by decide) hCode]
    simp [linkedByte] <;> decide
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iLui 6#5 _
    (exec_UTYPE_LUI _ 0x001dd#20 6#5)
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x001dd337#32 hw32 hnrvc iLui (dec_lui m hBoard) hret,hb',ha'⟩

theorem step_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo rh rl i)
    (hPc : s.pc = base + BitVec.ofNat 64 36) :
    ∃ m', stepScalar.run m = .ok (some iAddi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0xd6530313#32 := by
    rw [hPc, read32_linked s base hi lo rh rl 36 (by decide) hCode]
    simp [linkedByte] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo rh rl 36 (by decide) hCode]
    simp [linkedByte] <;> decide
  have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 0xd65#12 6#5 6#5 .ADDI
  dsimp only at he
  obtain ⟨m',hret,hb',ha'⟩ := retire_gpr m s hAgree hBoard 4 iAddi 6#5 _ he
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0xd6530313#32 hw32 hnrvc iAddi (dec_addi m hBoard) hret,hb',ha'⟩

theorem step_shift {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo rh rl i)
    (hPc : s.pc = base + BitVec.ofNat 64 40) :
    ∃ m', stepScalar.run m = .ok (some iShift) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iShift) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x033e#16 := by
    rw [hPc, read16_linked s base hi lo rh rl 40 (by decide) hCode]; simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (15#6,.Regidx 6#5,.Regidx 6#5,.SLLI))
  have hexpand : (executeSupported iShift).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_SHIFTIOP (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 15#6 6#5 6#5 .SLLI
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iShift exp 6#5 (s.reg 6#5 <<< 15) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x033e#16 hw16 (by decide) iShift (dec_shift m hBoard) hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.BaseReward
