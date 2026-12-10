import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compressed_lenImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternReference.CompressedLen

/-!
Equivalence, capacity, public-trace, and non-vacuity proofs for `lantern_compressed_len` on RISC-V (`RV64GC`, LP64D).
Executes against the pinned Sail `Lantern.Models.RISCV64.stepScalar` semantics and the
extracted `Lantern.Models.RISCV64.lantern_compressed_len` code image (with `R_RISCV_BRANCH` relocation resolved).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compressed_len

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compressed_len
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.CompressedLen
open Lantern.Contract

/-! ### Linked Code Image (Applying `R_RISCV_BRANCH` from `relocations0`) -/

/-- Apply the recorded branch relocation `⟨0xc, ".local+0x18", "R_RISCV_BRANCH"⟩`
    to `bytes0`: resolves `bltu t1, a0, 0` (`0x00a36063`) at offset `0xc` to `bltu t1, a0, +12`
    (`0x00a36663`), patching byte `0xd` from `0x60` to `0x66`. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [⟨0xc, ".local+0x18", "R_RISCV_BRANCH"⟩] ∧ i = 0xd then
      0x66
    else
      raw
  BitVec.ofNat 8 patched.toNat

/-- Extend `linkedByte` across the 4-byte aligned `Ext_Ziccif` fetch granule `[24, 28)`
    with arbitrary trailing `.text` bytes `b26, b27` beyond `bytes0.size = 26`. -/
def paddedByte (b26 b27 : BitVec 8) (i : Nat) : BitVec 8 :=
  if i = 26 then b26 else if i = 27 then b27 else linkedByte i

def HasExtM (m : SailMachine) : Prop :=
  ∃ mv : Addr, m.regs.get? .misa = some mv ∧ _get_Misa_M mv = 1#1

theorem hasExtM_of_sys {m m' : SailMachine} (hm : HasExtM m)
    (hsys : SystemRegistersAgree m m') : HasExtM m' := by
  obtain ⟨mv, h1, h2⟩ := hm
  refine ⟨mv, ?_, h2⟩
  rw [hsys .misa ⟨by decide, by decide, rfl⟩]
  exact h1

abbrev Board (base : Addr) (m : SailMachine) : Prop := SailBoard base 28 m

def Loaded (base : Addr) (m : SailMachine) : Prop :=
  CodeLoaded base bytes0.size linkedByte m ∧
  ∃ b26 b27 : BitVec 8,
    m.mem.get? (base + BitVec.ofNat 64 26).toNat = some b26 ∧
    m.mem.get? (base + BitVec.ofNat 64 27).toNat = some b27

abbrev FnRun := SailRun (fun _ _ => []) (fun _ _ => none)

private theorem bytes0_size : bytes0.size = 26 := by decide

private theorem loaded_padded {base : Addr} {m : SailMachine} {b26 b27 : BitVec 8}
    (hload : CodeLoaded base bytes0.size linkedByte m)
    (h26 : m.mem.get? (base + BitVec.ofNat 64 26).toNat = some b26)
    (h27 : m.mem.get? (base + BitVec.ofNat 64 27).toNat = some b27) :
    CodeLoaded base 28 (paddedByte b26 b27) m := by
  intro i hi
  by_cases h26' : i = 26
  · subst h26'; dsimp only [paddedByte]; simp only [↓reduceIte]; exact h26
  · by_cases h27' : i = 27
    · subst h27'; dsimp only [paddedByte]; simp only [h26', ↓reduceIte]; exact h27
    · have hi' : i < bytes0.size := by rw [bytes0_size]; omega
      dsimp only [paddedByte]; simp only [h26', h27', ↓reduceIte]; exact hload i hi'

/-! ### Exact Decodes of All 8 Instructions in `lantern_compressed_len` -/

private theorem paddedByte_lt (b26 b27 : BitVec 8) (i : Nat) (hi : i < 26) :
    paddedByte b26 b27 i = linkedByte i := by
  simp only [paddedByte, show i ≠ 26 by omega, show i ≠ 27 by omega, ↓reduceIte]

private theorem lh_00 (b26 b27 : BitVec 8) : halfAt (paddedByte b26 b27) 0 = 0x4299#16 := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide
private theorem lw_02 (b26 b27 : BitVec 8) : wordAt (paddedByte b26 b27) 2 = 0x025552b3#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide),
      paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]
  decide
private theorem lw_06 (b26 b27 : BitVec 8) : wordAt (paddedByte b26 b27) 6 = 0x02050313#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide),
      paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]
  decide
private theorem lh_0a (b26 b27 : BitVec 8) : halfAt (paddedByte b26 b27) 10 = 0x4585#16 := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide
private theorem lw_0c (b26 b27 : BitVec 8) : wordAt (paddedByte b26 b27) 12 = 0x00a36663#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide),
      paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]
  decide
private theorem lw_10 (b26 b27 : BitVec 8) : wordAt (paddedByte b26 b27) 16 = 0x00530533#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide),
      paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]
  decide
private theorem lw_14 (b26 b27 : BitVec 8) : wordAt (paddedByte b26 b27) 20 = 0x006535b3#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide),
      paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]
  decide
private theorem lh_18 (b26 b27 : BitVec 8) : halfAt (paddedByte b26 b27) 24 = 0x8082#16 := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide

private theorem nrvc_02 (b26 b27 : BitVec 8) : isRVC (halfAt (paddedByte b26 b27) 2) = false := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide
private theorem nrvc_06 (b26 b27 : BitVec 8) : isRVC (halfAt (paddedByte b26 b27) 6) = false := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide
private theorem nrvc_0c (b26 b27 : BitVec 8) : isRVC (halfAt (paddedByte b26 b27) 12) = false := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide
private theorem nrvc_10 (b26 b27 : BitVec 8) : isRVC (halfAt (paddedByte b26 b27) 16) = false := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide
private theorem nrvc_14 (b26 b27 : BitVec 8) : isRVC (halfAt (paddedByte b26 b27) 20) = false := by
  simp only [halfAt]; rw [paddedByte_lt b26 b27 _ (by decide), paddedByte_lt b26 b27 _ (by decide)]; decide

private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4299#16).run m =
      .ok (.Make_instruction_C (.C_LI (6#6, .Regidx 5#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem run_ext_m_ok (m : SailMachine) (hm : HasExtM m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  obtain ⟨mv, hmv1, hmv2⟩ := hm
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hmv1, hmv2] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (hb : BareMachine m) (hm : HasExtM m) :
    (encdec_backwards 0x025552b3#32).run m =
      .ok (.Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 10#5, .Regidx 5#5, true))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, run_ext_m_ok m hm, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x02050313#32).run m =
      .ok (.Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 6#5, .ADDI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0a (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4585#16).run m =
      .ok (.Make_instruction_C (.C_LI (1#6, .Regidx 11#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00a36663#32).run m =
      .ok (.Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00530533#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x006535b3#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

/-! ### Generic `DIVU` Execution Lemma -/

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hdiv0 : s.reg rs2 = 6#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / 6)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have h6 : Sail.BitVec.toNatInt (6#64 : Addr) = (6 : Int) := rfl
  have hnat : Sail.BitVec.toNatInt (s.reg rs1) = Int.ofNat (s.reg rs1).toNat := rfl
  have hk : (s.reg rs1).toNat / 6 < 2 ^ 64 := by have := (s.reg rs1).isLt; omega
  have htrunc : to_bits_truncate (l := 64) (((s.reg rs1).toNat : Int) / 6) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / 6) := by
    apply BitVec.eq_of_toNat_eq
    have hdiv_int : (((s.reg rs1).toNat : Int) / 6) = (((s.reg rs1).toNat / 6 : Nat) : Int) := by
      omega
    rw [hdiv_int]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat / 6 : Nat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat / 6 : Nat) : Int) := by
      change (((s.reg rs1).toNat / 6 : Nat) : Int) % (2 ^ 65 : Int) = _
      omega
    rw [hmod65, Int.toNat_natCast]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hdiv0, h6, hnat, Functions.not, htrunc, RETIRE_SUCCESS]

/-! ### Per-Instruction Step Proofs (`step_00` .. `step_18`) -/

private theorem step_00 (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hm : HasExtM m) (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (6#6, .Regidx 5#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      HasExtM m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 2 ∧
      s'.reg 5#5 = 6#64 ∧
      (∀ r, r ≠ 5#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_LI (6#6, .Regidx 5#5))
  let exp := instruction.Make_instruction_I (.ITYPE ((6#6 : BitVec 6).signExtend 12, zreg, .Regidx 5#5, .ADDI))
  let v := s.reg 0 + ((6#6 : BitVec 6).signExtend 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 5 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 5 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 5 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 5 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    simp [executeSupported, executeScalar, ins, exp, sign_extend, Sail.BitVec.signExtend]
  have hzreg : zreg = .Regidx 0#5 := rfl
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 5 v) := by
    simp only [exp, hzreg]
    exact exec_ITYPE m1 s (hagree.next _) ((6#6 : BitVec 6).signExtend 12) 0 5 .ADDI
  have hret := retire_expanded_reg m s hagree 2 ins exp 5 v hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 28 (paddedByte b26 b27) 0 0x4299#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) (lh_00 b26 b27) (by decide) (dec_00 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, hasExtM_of_sys hm hsys, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc]
  · have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    change (writeRegCpu s 5 v).reg 5 = 6#64
    rw [reg_writeRegCpu_self s (by decide) v]
    simp [v, h0]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_02 (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hm : HasExtM m) (hpc : s.pc = base + BitVec.ofNat 64 2) (hs5 : s.reg 5#5 = 6#64) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 10#5, .Regidx 5#5, true)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 6 ∧
      s'.reg 5#5 = BitVec.ofNat 64 ((s.reg 10#5).toNat / 6) ∧
      (∀ r, r ≠ 5#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 10#5, .Regidx 5#5, true))
  let v : Addr := BitVec.ofNat 64 ((s.reg 10#5).toNat / 6)
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 5 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 5 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 5 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 5 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 5 v (exec_DIVU m1 s (hagree.next _) 5 10 5 hs5)
  have hstep := stepScalar_of_base m m' s base 28 (paddedByte b26 b27) 2 0x025552b3#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_02 b26 b27) (nrvc_02 b26 b27) (dec_02 m hboard.bare hm) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 28 2 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_06 (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 6#5, .ADDI)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 10 ∧
      s'.reg 6#5 = s.reg 10#5 + 32#64 ∧
      (∀ r, r ≠ 6#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 6#5, .ADDI))
  let v := s.reg 10#5 + (32#12 : BitVec 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 6 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 6 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 6 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 6 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 6 v (exec_ITYPE m1 s (hagree.next _) 32#12 10 6 .ADDI)
  have hstep := stepScalar_of_base m m' s base 28 (paddedByte b26 b27) 6 0x02050313#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_06 b26 b27) (nrvc_06 b26 b27) (dec_06 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 28 6 4 hboard.inRange (by decide)]
  · change (writeRegCpu s 6 v).reg 6 = _
    rw [reg_writeRegCpu_self s (by decide) v]; rfl
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_0a (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hpc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (1#6, .Regidx 11#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 12 ∧
      s'.reg 11#5 = 1#64 ∧
      (∀ r, r ≠ 11#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_LI (1#6, .Regidx 11#5))
  let exp := instruction.Make_instruction_I (.ITYPE ((1#6 : BitVec 6).signExtend 12, zreg, .Regidx 11#5, .ADDI))
  let v := s.reg 0 + ((1#6 : BitVec 6).signExtend 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 11 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 11 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 11 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 11 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    simp [executeSupported, executeScalar, ins, exp, sign_extend, Sail.BitVec.signExtend]
  have hzreg : zreg = .Regidx 0#5 := rfl
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 11 v) := by
    simp only [exp, hzreg]
    exact exec_ITYPE m1 s (hagree.next _) ((1#6 : BitVec 6).signExtend 12) 0 11 .ADDI
  have hret := retire_expanded_reg m s hagree 2 ins exp 11 v hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 28 (paddedByte b26 b27) 10 0x4585#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) (lh_0a b26 b27) (by decide) (dec_0a m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 28 10 2 hboard.inRange (by decide)]
  · have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    change (writeRegCpu s 11 v).reg 11 = 1#64
    rw [reg_writeRegCpu_self s (by decide) v]
    simp [v, h0]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_0c (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hpc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = (if (s.reg 6#5).toNat < (s.reg 10#5).toNat then base + BitVec.ofNat 64 24
        else base + BitVec.ofNat 64 16) ∧
      (∀ r, s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU))
  let target := s.pc + (12#13 : BitVec 13).signExtend 64
  let nextPc := if (s.reg 6#5).toNat < (s.reg 10#5).toNat then target else s.pc + BitVec.ofNat 64 4
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := setNextPC m1 nextPc
  let m' := setPC m2 nextPc
  let s' := { s with pc := nextPc }
  have htarget_eq : target = base + BitVec.ofNat 64 24 := by
    change s.pc + (12#13 : BitVec 13).signExtend 64 = _
    have h12 : (12#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 12 := rfl
    rw [h12, hpc, pc_add_eq base 28 12 12 hboard.inRange (by decide)]
  have haligned : Sail.BitVec.access target 0 = 0#1 := by
    rw [htarget_eq]; exact pc_access_even base 28 24 hboard.baseAligned hboard.inRange (by decide) (by decide)
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := by
    have h1 := (hagree.next (s.pc + BitVec.ofNat 64 4)).next nextPc
    exact h1.setPC nextPc
  have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 := by
    have hb1 : BareMachine m1 := bare_of_sys hboard.bare (SystemRegistersAgree.setNextPC m _)
    have he := exec_BLTU m1 s (hagree.next _) hb1 12#13 10#5 6#5 haligned
    have htgt : target = s.pc + (12#13 : BitVec 13).signExtend 64 := rfl
    have hse : (12#13 : BitVec 13).signExtend 64 = 12#64 := rfl
    dsimp only [m2, nextPc]
    by_cases hlt : (s.reg 6#5).toNat < (s.reg 10#5).toNat
    · simp only [hlt, ↓reduceIte] at he ⊢
      simpa [htgt, hse] using he
    · simp only [hlt, ↓reduceIte] at he ⊢
      have hset : setNextPC m1 (s.pc + BitVec.ofNat 64 4) = m1 := by
        simp only [setNextPC, m1]
        congr 1
        apply Std.ExtDHashMap.ext_get?
        intro k
        rw [Std.ExtDHashMap.get?_insert]
        by_cases hk : k = .nextPC
        · subst hk; simp
        · have hne : (.nextPC == k) = false := decide_eq_false (Ne.symm hk)
          simp [hne]
      rw [hset]; exact he
  have hnpc : m2.regs.get? .nextPC = some nextPc := lookup_setNextPC m1 nextPc
  have hret : (retireScalar 4 ins).run m = .ok true m' := by
    dsimp only [m']
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
      show (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) m2 from hexec,
      run_pure, run_tick_pc _ _ hnpc]
  have hstep := stepScalar_of_base m m' s base 28 (paddedByte b26 b27) 12 0x00a36663#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_0c b26 b27) (nrvc_0c b26 b27) (dec_0c m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, fun _ => rfl⟩
  change nextPc = _
  dsimp only [nextPc]
  rw [htarget_eq, hpc, pc_add_eq base 28 12 4 hboard.inRange (by decide)]

private theorem step_10 (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hpc : s.pc = base + BitVec.ofNat 64 16) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 20 ∧
      s'.reg 10#5 = s.reg 6#5 + s.reg 5#5 ∧
      (∀ r, r ≠ 10#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD))
  let v := s.reg 6#5 + s.reg 5#5
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 10 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 10 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 10 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 10 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 10 v (exec_RTYPE m1 s (hagree.next _) 5 6 10 .ADD)
  have hstep := stepScalar_of_base m m' s base 28 (paddedByte b26 b27) 16 0x00530533#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_10 b26 b27) (nrvc_10 b26 b27) (dec_10 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 28 16 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_14 (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 28 (paddedByte b26 b27) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 24 ∧
      s'.reg 11#5 = (if (s.reg 10#5).toNat < (s.reg 6#5).toNat then 1#64 else 0#64) ∧
      (∀ r, r ≠ 11#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU))
  let v : Addr := if (s.reg 10#5).toNat < (s.reg 6#5).toNat then 1 else 0
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 11 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 11 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 11 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 11 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 11 v (exec_RTYPE m1 s (hagree.next _) 6 10 11 .SLTU)
  have hstep := stepScalar_of_base m m' s base 28 (paddedByte b26 b27) 20 0x006535b3#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_14 b26 b27) (nrvc_14 b26 b27) (dec_14 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 28 20 4 hboard.inRange (by decide)]
  · change (writeRegCpu s 11 v).reg 11 = _; rw [reg_writeRegCpu_self s (by decide) v]; rfl
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_18 (m : SailMachine) (s : CPU) (base : Addr) (b26 b27 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 28 (paddedByte b26 b27) m)
    (hpc : s.pc = base + BitVec.ofNat 64 24) (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_JR (.Regidx 1#5)))) m' ∧
      RegistersAgree m' s' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = s.reg 1#5 ∧
      (∀ r, s'.reg r = s.reg r) := by
  exact step_ret_ra m s base 28 (paddedByte b26 b27) 24 hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) (lh_18 b26 b27) hra

/-! ### Machine Contract & Equivalence Proof -/

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = RegistersAgree e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.sail ∧
  e.imageRead = HasExtM e.sail ∧
  e.execRun = FnRun

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a :=
    fixEnv e ∧ Admissible [a.toNat] (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := Contract.stack
  exec := Contract.Exec
  returned e f :=
    Contract.Returned e f ∧
    f.cpu.reg 11#5 = (if 2 ^ 64 ≤ boundNat (e.cpu.reg 10#5).toNat then 1#64 else 0#64)
  samePublic := Contract.SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 8

private theorem lp64dPreserved_ne : ∀ r ∈ lp64dPreservedRegs,
    BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 := by
  decide

private theorem eval_compressed_len (e : Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible [a.toNat] (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := (f.cpu.reg 10#5).toNat
          after := f.cpu.mem
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      evs.length = (if 2 ^ 64 ≤ a.toNat + 32 then 6 else 8) ∧
      (∀ p, f.cpu.mem p = m p) ∧
      (boundNat a.toNat < 2 ^ 64 → (f.cpu.reg 10#5).toNat = boundNat a.toNat) ∧
      (2 ^ 64 ≤ boundNat a.toNat → (f.cpu.reg 10#5).toNat < 2 ^ 64) ∧
      Contract.Returned e f ∧
      f.cpu.reg 11#5 = (if 2 ^ 64 ≤ boundNat (e.cpu.reg 10#5).toNat then 1#64 else 0#64) := by
  rcases hfix with ⟨_htext, hentry, hview, hboard_eq, hplaced_eq, himg_eq, hexec⟩
  have hagree0 : RegistersAgree e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hboard0 : Board e.base e.sail := by rw [← hboard_eq]; exact hadm.board
  have hloaded0 : Loaded e.base e.sail := by rw [← hplaced_eq]; exact hadm.placed
  obtain ⟨hload_base, b26, b27, hb26, hb27⟩ := hloaded0
  have hload0 : CodeLoaded e.base 28 (paddedByte b26 b27) e.sail := loaded_padded hload_base hb26 hb27
  have hm0 : HasExtM e.sail := by rw [← himg_eq]; exact hadm.imageRead
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = a.toBitVec := by
    have hr := hadm.argRegs 0 (by simp)
    simpa using hr
  have ha_nat : a.toBitVec.toNat = a.toNat := by simp
  have hra0 : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  -- 0x00: c.li t0, 6
  obtain ⟨m1, s1, hst0, hag1, hbd1, hld1, hm1, hmm1, hsm1, hpc1, hs1_t0, hs1_keep⟩ :=
    step_00 e.sail e.cpu e.base b26 b27 hagree0 hboard0 hload0 hm0 hpc0
  -- 0x02: divu t0, a0, t0
  obtain ⟨m2, s2, hst1, hag2, hbd2, hld2, hmm2, hsm2, hpc2, hs2_t0, hs2_keep⟩ :=
    step_02 m1 s1 e.base b26 b27 hag1 hbd1 hld1 hm1 hpc1 hs1_t0
  have hs2_a0 : s2.reg 10#5 = a.toBitVec := by
    rw [hs2_keep 10#5 (by decide), hs1_keep 10#5 (by decide), ha0]
  have hs2_t0_val : s2.reg 5#5 = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs2_t0, hs1_keep 10#5 (by decide), ha0, ha_nat]
  -- 0x06: addi t1, a0, 32
  obtain ⟨m3, s3, hst2, hag3, hbd3, hld3, hmm3, hsm3, hpc3, hs3_t1, hs3_keep⟩ :=
    step_06 m2 s2 e.base b26 b27 hag2 hbd2 hld2 hpc2
  have hs3_t1_val : s3.reg 6#5 = a.toBitVec + 32#64 := by rw [hs3_t1, hs2_a0]
  -- 0x0a: c.li a1, 1
  obtain ⟨m4, s4, hst3, hag4, hbd4, hld4, hmm4, hsm4, hpc4, hs4_a1, hs4_keep⟩ :=
    step_0a m3 s3 e.base b26 b27 hag3 hbd3 hld3 hpc3
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs4_keep 5#5 (by decide), hs3_keep 5#5 (by decide), hs2_t0_val]
  have hs4_t1 : s4.reg 6#5 = a.toBitVec + 32#64 := by
    rw [hs4_keep 6#5 (by decide), hs3_t1_val]
  have hs4_a0 : s4.reg 10#5 = a.toBitVec := by
    rw [hs4_keep 10#5 (by decide), hs3_keep 10#5 (by decide), hs2_a0]
  have hs4_ra : (s4.reg 1#5).toNat % 2 = 0 := by
    rw [hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide), hs2_keep 1#5 (by decide),
      hs1_keep 1#5 (by decide)]
    exact hra0
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hne5, hne6, _, hne11⟩ := lp64dPreserved_ne r hr
    rw [hs4_keep _ hne11, hs3_keep _ hne6, hs2_keep _ hne5, hs1_keep _ hne5]
  -- 0x0c: bltu t1, a0, +12
  obtain ⟨m5, s5, hst4, hag5, hbd5, hld5, hmm5, hsm5, hpc5, hs5_keep⟩ :=
    step_0c m4 s4 e.base b26 b27 hag4 hbd4 hld4 hpc4
  have hlt1_iff : (s4.reg 6#5).toNat < (s4.reg 10#5).toNat ↔ 2 ^ 64 ≤ a.toNat + 32 := by
    rw [hs4_t1, hs4_a0, BitVec.toNat_add, ha_nat]
    change (a.toNat + 32) % 2 ^ 64 < a.toNat ↔ 2 ^ 64 ≤ a.toNat + 32
    have := a.toBitVec.isLt
    omega
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 32
  · have hlt_t : (s4.reg 6#5).toNat < (s4.reg 10#5).toNat := hlt1_iff.mpr hov1
    have hpc5' : s5.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hpc5]; simp only [hlt_t, ↓reduceIte]
    have hs5_ra : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_keep 1#5]; exact hs4_ra
    -- 0x18: c.jr ra
    obtain ⟨mf, sf, hst5, hagf, hmmf, hsmf, hpcf, hsf_keep⟩ :=
      step_18 m5 s5 e.base b26 b27 hag5 hbd5 hld5 hpc5' hs5_ra
    let evs : List Event :=
      [e.cpu, s1, s2, s3, s4, s5].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
    have hrun : e.execRun e.sail e.cpu mf sf evs := by
      rw [hexec]
      exact .step (Or.inr rfl) hst0 hag1 (fun _ => hsm1)
        (.step (Or.inr rfl) hst1 hag2 (fun _ => hsm2)
        (.step (Or.inr rfl) hst2 hag3 (fun _ => hsm3)
        (.step (Or.inr rfl) hst3 hag4 (fun _ => hsm4)
        (.step (Or.inr rfl) hst4 hag5 (fun _ => hsm5)
        (.ret rfl hst5 hagf (fun _ => hsmf))))))
    have hmem_sf : sf.mem = e.cpu.mem := by
      rw [hsmf, hsm5, hsm4, hsm3, hsm2, hsm1]
    have hs1_sp : s1.reg 2 = e.cpu.reg 2 := by simpa using hs1_keep 2#5 (by decide)
    have hs2_sp : s2.reg 2 = e.cpu.reg 2 := by rw [show s2.reg 2 = s2.reg 2#5 from rfl, hs2_keep 2#5 (by decide)]; exact hs1_sp
    have hs3_sp : s3.reg 2 = e.cpu.reg 2 := by rw [show s3.reg 2 = s3.reg 2#5 from rfl, hs3_keep 2#5 (by decide)]; exact hs2_sp
    have hs4_sp : s4.reg 2 = e.cpu.reg 2 := by rw [show s4.reg 2 = s4.reg 2#5 from rfl, hs4_keep 2#5 (by decide)]; exact hs3_sp
    have hs5_sp : s5.reg 2 = e.cpu.reg 2 := by rw [show s5.reg 2 = s5.reg 2#5 from rfl, hs5_keep 2#5]; exact hs4_sp
    have hproj : Contract.project e sf evs =
        { status := (sf.reg 10#5).toNat
          after := sf.mem
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } :=
      (project_no_data e sf [e.cpu, s1, s2, s3, s4, s5]
        (fun st hst => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact hs1_sp | exact hs2_sp | exact hs3_sp | exact hs4_sp | exact hs5_sp)).trans (by rfl)
    have hbound_ge : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    refine ⟨⟨mf, sf⟩, evs, hrun, hproj, by simp [evs, hov1], fun p => by rw [hmem_sf, hmem0], ?_, ?_, ?_, ?_⟩
    · intro hlt; omega
    · intro _; exact (sf.reg 10#5).isLt
    · refine ⟨?_, ?_⟩
      · rw [hpcf, hs5_keep 1#5, hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide),
          hs2_keep 1#5 (by decide), hs1_keep 1#5 (by decide)]; rfl
      · intro r hr
        rw [hsf_keep _, hs5_keep _, hs4_pres r hr]
    · rw [hsf_keep 11#5, hs5_keep 11#5, hs4_a1, ha0, ha_nat]
      simp [hbound_ge]
  · have hlt_f : ¬ ((s4.reg 6#5).toNat < (s4.reg 10#5).toNat) := fun h => hov1 (hlt1_iff.mp h)
    have hlt1 : a.toNat + 32 < 2 ^ 64 := by omega
    have hpc5' : s5.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hpc5]; simp only [hlt_f, ↓reduceIte]
    have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (a.toNat / 6) := by rw [hs5_keep 5#5, hs4_t0]
    have hs5_t1 : s5.reg 6#5 = a.toBitVec + 32#64 := by rw [hs5_keep 6#5, hs4_t1]
    have hs5_ra : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_keep 1#5]; exact hs4_ra
    -- 0x10: add a0, t1, t0
    obtain ⟨m6, s6, hst5, hag6, hbd6, hld6, hmm6, hsm6, hpc6, hs6_a0, hs6_keep⟩ :=
      step_10 m5 s5 e.base b26 b27 hag5 hbd5 hld5 hpc5'
    -- 0x14: sltu a1, a0, t1
    obtain ⟨m7, s7, hst6, hag7, hbd7, hld7, hmm7, hsm7, hpc7, hs7_a1, hs7_keep⟩ :=
      step_14 m6 s6 e.base b26 b27 hag6 hbd6 hld6 hpc6
    have hs7_ra : (s7.reg 1#5).toNat % 2 = 0 := by
      rw [hs7_keep 1#5 (by decide), hs6_keep 1#5 (by decide)]; exact hs5_ra
    -- 0x18: c.jr ra
    obtain ⟨mf, sf, hst7, hagf, hmmf, hsmf, hpcf, hsf_keep⟩ :=
      step_18 m7 s7 e.base b26 b27 hag7 hbd7 hld7 hpc7 hs7_ra
    have hs5_t1_nat : (s5.reg 6#5).toNat = a.toNat + 32 := by
      rw [hs5_t1, BitVec.toNat_add, ha_nat]
      change (a.toNat + 32) % 2 ^ 64 = a.toNat + 32
      exact Nat.mod_eq_of_lt hlt1
    have hs5_t0_nat : (s5.reg 5#5).toNat = a.toNat / 6 := by
      rw [hs5_t0, BitVec.toNat_ofNat]
      have : a.toNat / 6 < 2 ^ 64 := by have := a.toBitVec.isLt; omega
      exact Nat.mod_eq_of_lt this
    have hs6_a0_nat : (s6.reg 10#5).toNat = boundNat a.toNat % 2 ^ 64 := by
      rw [hs6_a0, BitVec.toNat_add, hs5_t1_nat, hs5_t0_nat]
      unfold boundNat; congr 1; omega
    have hs6_t1 : s6.reg 6#5 = s5.reg 6#5 := hs6_keep 6#5 (by decide)
    have hlt2_iff : (s6.reg 10#5).toNat < (s6.reg 6#5).toNat ↔ 2 ^ 64 ≤ boundNat a.toNat := by
      rw [hs6_a0_nat, hs6_t1, hs5_t1_nat]
      unfold boundNat
      have : a.toNat / 6 < 2 ^ 64 := by have := a.toBitVec.isLt; omega
      omega
    let evs : List Event :=
      [e.cpu, s1, s2, s3, s4, s5, s6, s7].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
    have hrun : e.execRun e.sail e.cpu mf sf evs := by
      rw [hexec]
      exact .step (Or.inr rfl) hst0 hag1 (fun _ => hsm1)
        (.step (Or.inr rfl) hst1 hag2 (fun _ => hsm2)
        (.step (Or.inr rfl) hst2 hag3 (fun _ => hsm3)
        (.step (Or.inr rfl) hst3 hag4 (fun _ => hsm4)
        (.step (Or.inr rfl) hst4 hag5 (fun _ => hsm5)
        (.step (Or.inr rfl) hst5 hag6 (fun _ => hsm6)
        (.step (Or.inr rfl) hst6 hag7 (fun _ => hsm7)
        (.ret rfl hst7 hagf (fun _ => hsmf))))))))
    have hmem_sf : sf.mem = e.cpu.mem := by
      rw [hsmf, hsm7, hsm6, hsm5, hsm4, hsm3, hsm2, hsm1]
    have hs1_sp : s1.reg 2 = e.cpu.reg 2 := by simpa using hs1_keep 2#5 (by decide)
    have hs2_sp : s2.reg 2 = e.cpu.reg 2 := by rw [show s2.reg 2 = s2.reg 2#5 from rfl, hs2_keep 2#5 (by decide)]; exact hs1_sp
    have hs3_sp : s3.reg 2 = e.cpu.reg 2 := by rw [show s3.reg 2 = s3.reg 2#5 from rfl, hs3_keep 2#5 (by decide)]; exact hs2_sp
    have hs4_sp : s4.reg 2 = e.cpu.reg 2 := by rw [show s4.reg 2 = s4.reg 2#5 from rfl, hs4_keep 2#5 (by decide)]; exact hs3_sp
    have hs5_sp : s5.reg 2 = e.cpu.reg 2 := by rw [show s5.reg 2 = s5.reg 2#5 from rfl, hs5_keep 2#5]; exact hs4_sp
    have hs6_sp : s6.reg 2 = e.cpu.reg 2 := by rw [show s6.reg 2 = s6.reg 2#5 from rfl, hs6_keep 2#5 (by decide)]; exact hs5_sp
    have hs7_sp : s7.reg 2 = e.cpu.reg 2 := by rw [show s7.reg 2 = s7.reg 2#5 from rfl, hs7_keep 2#5 (by decide)]; exact hs6_sp
    have hproj : Contract.project e sf evs =
        { status := (sf.reg 10#5).toNat
          after := sf.mem
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } :=
      (project_no_data e sf [e.cpu, s1, s2, s3, s4, s5, s6, s7]
        (fun st hst => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact hs1_sp | exact hs2_sp | exact hs3_sp | exact hs4_sp |
              exact hs5_sp | exact hs6_sp | exact hs7_sp)).trans (by rfl)
    refine ⟨⟨mf, sf⟩, evs, hrun, hproj, by simp [evs, hov1], fun p => by rw [hmem_sf, hmem0], ?_, ?_, ?_, ?_⟩
    · intro hlt
      rw [hsf_keep 10#5, hs7_keep 10#5 (by decide), hs6_a0_nat, Nat.mod_eq_of_lt hlt]
    · intro _; exact (sf.reg 10#5).isLt
    · refine ⟨?_, ?_⟩
      · rw [hpcf, hs7_keep 1#5 (by decide), hs6_keep 1#5 (by decide), hs5_keep 1#5,
          hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide), hs2_keep 1#5 (by decide),
          hs1_keep 1#5 (by decide)]; rfl
      · intro r hr
        obtain ⟨_, _, hne10, hne11⟩ := lp64dPreserved_ne r hr
        rw [hsf_keep _, hs7_keep _ hne11, hs6_keep _ hne10, hs5_keep _, hs4_pres r hr]
    · rw [hsf_keep 11#5, hs7_a1, ha0, ha_nat]
      by_cases hov2 : 2 ^ 64 ≤ boundNat a.toNat
      · have hlt2 := hlt2_iff.mpr hov2
        simp [hlt2, hov2]
      · have hlt2 : ¬ ((s6.reg 10#5).toNat < (s6.reg 6#5).toNat) := fun h => hov2 (hlt2_iff.mp h)
        simp [hlt2, hov2]

private theorem eval_compressed_len_det (e : Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible [a.toNat] (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {mf : SailMachine} {sf : CPU} {evs : List Event}
    (hrun : e.execRun e.sail e.cpu mf sf evs) :
    Contract.project e sf evs =
      { status := (sf.reg 10#5).toNat
        after := sf.mem
        reads := []
        writes := []
        calls := []
        effects := []
        stack := 0
        steps := evs.length } ∧
    evs.length = (if 2 ^ 64 ≤ a.toNat + 32 then 6 else 8) ∧
    (∀ p, sf.mem p = m p) ∧
    (boundNat a.toNat < 2 ^ 64 → (sf.reg 10#5).toNat = boundNat a.toNat) ∧
    (2 ^ 64 ≤ boundNat a.toNat → (sf.reg 10#5).toNat < 2 ^ 64) ∧
    Contract.Returned e ⟨mf, sf⟩ ∧
    sf.reg 11#5 = (if 2 ^ 64 ≤ boundNat (e.cpu.reg 10#5).toNat then 1#64 else 0#64) := by
  rcases hfix with ⟨_htext, hentry, hview, hboard_eq, hplaced_eq, himg_eq, hexec⟩
  have hagree0 : RegistersAgree e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hboard0 : Board e.base e.sail := by rw [← hboard_eq]; exact hadm.board
  have hloaded0 : Loaded e.base e.sail := by rw [← hplaced_eq]; exact hadm.placed
  obtain ⟨hload_base, b26, b27, hb26, hb27⟩ := hloaded0
  have hload0 : CodeLoaded e.base 28 (paddedByte b26 b27) e.sail := loaded_padded hload_base hb26 hb27
  have hm0 : HasExtM e.sail := by rw [← himg_eq]; exact hadm.imageRead
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = a.toBitVec := by
    have hr := hadm.argRegs 0 (by simp)
    simpa using hr
  have ha_nat : a.toBitVec.toNat = a.toNat := by simp
  have hra0 : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  rw [hexec] at hrun
  -- 0x00: c.li t0, 6
  obtain ⟨m1, s1, hst0, hag1, hbd1, hld1, hm1, hmm1, _, hpc1, hs1_t0, hs1_keep⟩ :=
    step_00 e.sail e.cpu e.base b26 b27 hagree0 hboard0 hload0 hm0 hpc0
  obtain ⟨s1', evs1, hevs1, hag1', hcm1', htail1⟩ := sailRun_step_inv (Or.inr rfl) hst0 hrun
  have hs1'_eq := registersAgree_unique hag1' hag1
  -- 0x02: divu t0, a0, t0
  obtain ⟨m2, s2, hst1, hag2, hbd2, hld2, hmm2, _, hpc2, hs2_t0, hs2_keep⟩ :=
    step_02 m1 s1 e.base b26 b27 hag1 hbd1 hld1 hm1 hpc1 hs1_t0
  obtain ⟨s2', evs2, hevs2, hag2', hcm2', htail2⟩ := sailRun_step_inv (Or.inr rfl) hst1 htail1
  have hs2'_eq := registersAgree_unique hag2' hag2
  -- 0x06: addi t1, a0, 32
  obtain ⟨m3, s3, hst2, hag3, hbd3, hld3, hmm3, _, hpc3, hs3_t1, hs3_keep⟩ :=
    step_06 m2 s2 e.base b26 b27 hag2 hbd2 hld2 hpc2
  obtain ⟨s3', evs3, hevs3, hag3', hcm3', htail3⟩ := sailRun_step_inv (Or.inr rfl) hst2 htail2
  have hs3'_eq := registersAgree_unique hag3' hag3
  -- 0x0a: c.li a1, 1
  obtain ⟨m4, s4, hst3, hag4, hbd4, hld4, hmm4, _, hpc4, hs4_a1, hs4_keep⟩ :=
    step_0a m3 s3 e.base b26 b27 hag3 hbd3 hld3 hpc3
  obtain ⟨s4', evs4, hevs4, hag4', hcm4', htail4⟩ := sailRun_step_inv (Or.inr rfl) hst3 htail3
  have hs4'_eq := registersAgree_unique hag4' hag4
  -- 0x0c: bltu t1, a0, +12
  obtain ⟨m5, s5, hst4, hag5, hbd5, hld5, hmm5, _, hpc5, hs5_keep⟩ :=
    step_0c m4 s4 e.base b26 b27 hag4 hbd4 hld4 hpc4
  obtain ⟨s5', evs5, hevs5, hag5', hcm5', htail5⟩ := sailRun_step_inv (Or.inr rfl) hst4 htail4
  have hs5'_eq := registersAgree_unique hag5' hag5
  have hmem1' := hcm1' hmm1
  have hmem2' := (hcm2' hmm2).trans hmem1'
  have hmem3' := (hcm3' hmm3).trans hmem2'
  have hmem4' := (hcm4' hmm4).trans hmem3'
  have hmem5' := (hcm5' hmm5).trans hmem4'
  have hs2_a0 : s2.reg 10#5 = a.toBitVec := by
    rw [hs2_keep 10#5 (by decide), hs1_keep 10#5 (by decide), ha0]
  have hs2_t0_val : s2.reg 5#5 = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs2_t0, hs1_keep 10#5 (by decide), ha0, ha_nat]
  have hs3_t1_val : s3.reg 6#5 = a.toBitVec + 32#64 := by rw [hs3_t1, hs2_a0]
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs4_keep 5#5 (by decide), hs3_keep 5#5 (by decide), hs2_t0_val]
  have hs4_t1 : s4.reg 6#5 = a.toBitVec + 32#64 := by
    rw [hs4_keep 6#5 (by decide), hs3_t1_val]
  have hs4_a0 : s4.reg 10#5 = a.toBitVec := by
    rw [hs4_keep 10#5 (by decide), hs3_keep 10#5 (by decide), hs2_a0]
  have hs4_ra : (s4.reg 1#5).toNat % 2 = 0 := by
    rw [hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide), hs2_keep 1#5 (by decide),
      hs1_keep 1#5 (by decide)]
    exact hra0
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hne5, hne6, _, hne11⟩ := lp64dPreserved_ne r hr
    rw [hs4_keep _ hne11, hs3_keep _ hne6, hs2_keep _ hne5, hs1_keep _ hne5]
  have hs1_sp : s1'.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1'_eq.2 2#5, hs1_keep 2#5 (by decide)]
  have hs2_sp : s2'.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2'_eq.2 2#5, hs2_keep 2#5 (by decide), hs1_keep 2#5 (by decide)]
  have hs3_sp : s3'.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3'_eq.2 2#5, hs3_keep 2#5 (by decide), hs2_keep 2#5 (by decide), hs1_keep 2#5 (by decide)]
  have hs4_sp : s4'.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4'_eq.2 2#5, hs4_keep 2#5 (by decide), hs3_keep 2#5 (by decide),
      hs2_keep 2#5 (by decide), hs1_keep 2#5 (by decide)]
  have hs5_sp : s5'.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5'_eq.2 2#5, hs5_keep 2#5, hs4_keep 2#5 (by decide), hs3_keep 2#5 (by decide),
      hs2_keep 2#5 (by decide), hs1_keep 2#5 (by decide)]
  have hlt1_iff : (s4.reg 6#5).toNat < (s4.reg 10#5).toNat ↔ 2 ^ 64 ≤ a.toNat + 32 := by
    rw [hs4_t1, hs4_a0, BitVec.toNat_add, ha_nat]
    change (a.toNat + 32) % 2 ^ 64 < a.toNat ↔ 2 ^ 64 ≤ a.toNat + 32
    have := a.toBitVec.isLt
    omega
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 32
  · have hlt_t : (s4.reg 6#5).toNat < (s4.reg 10#5).toNat := hlt1_iff.mpr hov1
    have hpc5' : s5.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hpc5]; simp only [hlt_t, ↓reduceIte]
    have hs5_ra : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_keep 1#5]; exact hs4_ra
    obtain ⟨mff, sff, hst5, hagf, hmmf, _, hpcf, hsf_keep⟩ :=
      step_18 m5 s5 e.base b26 b27 hag5 hbd5 hld5 hpc5' hs5_ra
    obtain ⟨_, hevsf, hagf', hcmf'⟩ := sailRun_ret_inv (by decide) hst5 htail5
    have hsff_eq := registersAgree_unique hagf' hagf
    have hmem_sf : sf.mem = e.cpu.mem := (hcmf' hmmf).trans hmem5'
    have hevs_eq : evs = [e.cpu, s1', s2', s3', s4', s5'].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none } := by
      rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevsf]; rfl
    have hlen_eq : evs.length = 6 := by rw [hevs_eq]; rfl
    have hproj : Contract.project e sf evs =
        { status := (sf.reg 10#5).toNat
          after := sf.mem
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } := by
      rw [hlen_eq, hevs_eq]
      refine (project_no_data e sf [e.cpu, s1', s2', s3', s4', s5'] ?_).trans (by rfl)
      intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_sp | exact hs2_sp | exact hs3_sp | exact hs4_sp | exact hs5_sp
    have hbound_ge : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    refine ⟨hproj, by rw [hevs_eq]; simp [hov1], fun p => by rw [hmem_sf, hmem0], ?_, ?_, ?_, ?_⟩
    · intro hlt; omega
    · intro _; exact (sf.reg 10#5).isLt
    · refine ⟨?_, ?_⟩
      · rw [hsff_eq.1, hpcf, hs5_keep 1#5, hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide),
          hs2_keep 1#5 (by decide), hs1_keep 1#5 (by decide)]; rfl
      · intro r hr
        rw [hsff_eq.2 _, hsf_keep _, hs5_keep _, hs4_pres r hr]
    · rw [hsff_eq.2 11#5, hsf_keep 11#5, hs5_keep 11#5, hs4_a1, ha0, ha_nat]
      simp [hbound_ge]
  · have hlt_f : ¬ ((s4.reg 6#5).toNat < (s4.reg 10#5).toNat) := fun h => hov1 (hlt1_iff.mp h)
    have hlt1 : a.toNat + 32 < 2 ^ 64 := by omega
    have hpc5' : s5.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hpc5]; simp only [hlt_f, ↓reduceIte]
    have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (a.toNat / 6) := by rw [hs5_keep 5#5, hs4_t0]
    have hs5_t1 : s5.reg 6#5 = a.toBitVec + 32#64 := by rw [hs5_keep 6#5, hs4_t1]
    have hs5_ra : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_keep 1#5]; exact hs4_ra
    -- 0x10: add a0, t1, t0
    obtain ⟨m6, s6, hst5, hag6, hbd6, hld6, hmm6, _, hpc6, hs6_a0, hs6_keep⟩ :=
      step_10 m5 s5 e.base b26 b27 hag5 hbd5 hld5 hpc5'
    obtain ⟨s6', evs6, hevs6, hag6', hcm6', htail6⟩ := sailRun_step_inv (Or.inr rfl) hst5 htail5
    have hs6'_eq := registersAgree_unique hag6' hag6
    -- 0x14: sltu a1, a0, t1
    obtain ⟨m7, s7, hst6, hag7, hbd7, hld7, hmm7, _, hpc7, hs7_a1, hs7_keep⟩ :=
      step_14 m6 s6 e.base b26 b27 hag6 hbd6 hld6 hpc6
    obtain ⟨s7', evs7, hevs7, hag7', hcm7', htail7⟩ := sailRun_step_inv (Or.inr rfl) hst6 htail6
    have hs7'_eq := registersAgree_unique hag7' hag7
    have hs7_ra : (s7.reg 1#5).toNat % 2 = 0 := by
      rw [hs7_keep 1#5 (by decide), hs6_keep 1#5 (by decide)]; exact hs5_ra
    -- 0x18: c.jr ra
    obtain ⟨mff, sff, hst7, hagf, hmmf, _, hpcf, hsf_keep⟩ :=
      step_18 m7 s7 e.base b26 b27 hag7 hbd7 hld7 hpc7 hs7_ra
    obtain ⟨_, hevsf, hagf', hcmf'⟩ := sailRun_ret_inv (by decide) hst7 htail7
    have hsff_eq := registersAgree_unique hagf' hagf
    have hmem_sf : sf.mem = e.cpu.mem :=
      (hcmf' hmmf).trans ((hcm7' hmm7).trans ((hcm6' hmm6).trans hmem5'))
    have hs6_sp : s6'.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6'_eq.2 2#5, hs6_keep 2#5 (by decide), ← hs5'_eq.2 2#5, hs5_sp]
    have hs7_sp : s7'.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7'_eq.2 2#5, hs7_keep 2#5 (by decide), ← hs6'_eq.2 2#5, hs6_sp]
    have hs5_t1_nat : (s5.reg 6#5).toNat = a.toNat + 32 := by
      rw [hs5_t1, BitVec.toNat_add, ha_nat]
      change (a.toNat + 32) % 2 ^ 64 = a.toNat + 32
      exact Nat.mod_eq_of_lt hlt1
    have hs5_t0_nat : (s5.reg 5#5).toNat = a.toNat / 6 := by
      rw [hs5_t0, BitVec.toNat_ofNat]
      have : a.toNat / 6 < 2 ^ 64 := by have := a.toBitVec.isLt; omega
      exact Nat.mod_eq_of_lt this
    have hs6_a0_nat : (s6.reg 10#5).toNat = boundNat a.toNat % 2 ^ 64 := by
      rw [hs6_a0, BitVec.toNat_add, hs5_t1_nat, hs5_t0_nat]
      unfold boundNat; congr 1; omega
    have hs6_t1 : s6.reg 6#5 = s5.reg 6#5 := hs6_keep 6#5 (by decide)
    have hlt2_iff : (s6.reg 10#5).toNat < (s6.reg 6#5).toNat ↔ 2 ^ 64 ≤ boundNat a.toNat := by
      rw [hs6_a0_nat, hs6_t1, hs5_t1_nat]
      unfold boundNat
      have : a.toNat / 6 < 2 ^ 64 := by have := a.toBitVec.isLt; omega
      omega
    have hevs_eq : evs = [e.cpu, s1', s2', s3', s4', s5', s6', s7'].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none } := by
      rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs7, hevsf]; rfl
    have hlen_eq : evs.length = 8 := by rw [hevs_eq]; rfl
    have hproj : Contract.project e sf evs =
        { status := (sf.reg 10#5).toNat
          after := sf.mem
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } := by
      rw [hlen_eq, hevs_eq]
      refine (project_no_data e sf [e.cpu, s1', s2', s3', s4', s5', s6', s7'] ?_).trans (by rfl)
      intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_sp | exact hs2_sp | exact hs3_sp | exact hs4_sp |
          exact hs5_sp | exact hs6_sp | exact hs7_sp
    refine ⟨hproj, by rw [hevs_eq]; simp [hov1], fun p => by rw [hmem_sf, hmem0], ?_, ?_, ?_, ?_⟩
    · intro hlt
      rw [hsff_eq.2 10#5, hsf_keep 10#5, hs7_keep 10#5 (by decide), hs6_a0_nat, Nat.mod_eq_of_lt hlt]
    · intro _; exact (sf.reg 10#5).isLt
    · refine ⟨?_, ?_⟩
      · rw [hsff_eq.1, hpcf, hs7_keep 1#5 (by decide), hs6_keep 1#5 (by decide), hs5_keep 1#5,
          hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide), hs2_keep 1#5 (by decide),
          hs1_keep 1#5 (by decide)]; rfl
      · intro r hr
        obtain ⟨_, _, hne10, hne11⟩ := lp64dPreserved_ne r hr
        rw [hsff_eq.2 _, hsf_keep _, hs7_keep _ hne11, hs6_keep _ hne10, hs5_keep _, hs4_pres r hr]
    · rw [hsff_eq.2 11#5, hsf_keep 11#5, hs7_a1, ha0, ha_nat]
      by_cases hov2 : 2 ^ 64 ≤ boundNat a.toNat
      · have hlt2 := hlt2_iff.mpr hov2
        simp [hlt2, hov2]
      · have hlt2 : ¬ ((s6.reg 10#5).toNat < (s6.reg 6#5).toNat) := fun h => hov2 (hlt2_iff.mp h)
        simp [hlt2, hov2]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm⟩
  obtain ⟨f, evs, hrun, hproj, hlen, _, _, _, _, _⟩ := eval_compressed_len e m a hfix hadm
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hrun, rfl⟩⟩, ?_⟩
  intro f' r hex'
  rcases hex' with ⟨evs', hr', rfl⟩
  obtain ⟨hproj'', hlen'', hmem'', hok'', hov'', hret'', ha1''⟩ :=
    eval_compressed_len_det e m a hfix hadm hr'
  have hsteps : evs'.length ≤ stepBound m a := by
    rw [hlen'']; unfold stepBound; split <;> omega
  rw [hproj'']
  refine ⟨?_, ⟨hret'', ha1''⟩⟩
  refine
    { result := ⟨hmem'', hok'', hov''⟩
      writes := fun p hp => by simp at hp
      reads := fun p hp => by simp at hp
      unchanged := fun p _ _ _ => hmem'' p
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp at hc
      stack := Nat.zero_le _
      steps := hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 _ _ ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ _ _ hex1 hex2
  rcases hex1 with ⟨evs1, hr1, rfl⟩
  rcases hex2 with ⟨evs2, hr2, rfl⟩
  obtain ⟨hproj1, hlen1, _⟩ := eval_compressed_len_det e1 m1 a hfix1 hadm1 hr1
  obtain ⟨hproj2, hlen2, _⟩ := eval_compressed_len_det e2 m2 a hfix2 hadm2 hr2
  rw [hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, hlen1.trans hlen2.symm⟩

/-! ### Non-Vacuity Concrete Witness (with `misa.M = 1` and `misa.C = 1`) -/

private def testCPU : CPU where
  pc := 0x80100000#64
  regs := fun r =>
    if r = 1#5 then 0x80200000#64
    else if r = 2#5 then 0x80010000#64
    else 0#64
  mem := fun _ => 0#8

private def testPaddedByte (i : Nat) : BitVec 8 :=
  paddedByte 0#8 0#8 i

private def baseTestSail : SailMachine :=
  mkTestSail (mkCodeMem 28 testPaddedByte) testCPU

private def testSail : SailMachine :=
  { baseTestSail with regs := baseTestSail.regs.insert .misa ((1#64 <<< 12) ||| (1#64 <<< 2)) }

private theorem testSail_agree : RegistersAgree testSail testCPU := by
  refine ⟨?_, ?_⟩
  · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro r
    refine forall_reg (P := fun r => readGpr testSail r = some (testCPU.reg r)) ?_ r
    intro n hn
    match n with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
      simp [readGpr, gpr, testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]; rfl
    | n + 32 => omega

private theorem testSail_pma_reg (m' : SailMachine) (hsys : SystemRegistersAgree testSail m') :
    m'.regs.get? .pma_regions = some testPMA := by
  rw [hsys .pma_regions ⟨by decide, by decide, rfl⟩]
  simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]

private theorem test_pma (m' : SailMachine) (hsys : SystemRegistersAgree testSail m')
    (a : BitVec 64) (n : Nat) (hn : n = 2 ∨ n = 4) (hal : a.toNat % n = 0)
    (hlo : 0x80100000 ≤ a.toNat) (hhi : a.toNat + n ≤ 0x90000000) :
    (pmaCheck (.Physaddr a) n (.InstructionFetch ()) .PBMT_PMA false).run m' =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m' := by
  have htb : to_bits (l := 64) n = BitVec.ofNat 64 n := by rcases hn with rfl | rfl <;> rfl
  have hzop : ∀ x y : BitVec 64, x.toNat ≤ y.toNat → zopz0zIzJ_u x y = true := by
    intro x y hxy
    simp only [zopz0zIzJ_u, Sail.BitVec.toNatInt]
    exact decide_eq_true (Int.ofNat_le.mpr hxy)
  have hsub : range_subset a (to_bits (l := 64) n) 0x80000000#64 0x10000000#64 = true := by
    rw [htb]
    simp only [range_subset, Bool.and_eq_true]
    have ha1 : (a - 0x80000000#64).toNat = a.toNat - 0x80000000 := by bv_omega
    have ha2 : (a + BitVec.ofNat 64 n - 0x80000000#64).toNat = a.toNat + n - 0x80000000 := by
      rcases hn with rfl | rfl <;> bv_omega
    have hb : (0x80000000#64 + 0x10000000#64 - 0x80000000#64 : BitVec 64).toNat = 0x10000000 := rfl
    refine ⟨hzop _ _ (by omega), hzop _ _ (by omega), hzop _ _ (by rcases hn with rfl | rfl <;> omega)⟩
  have hmatch : matching_pma_region testPMA (.Physaddr a) n = some testPMA.head! := by
    change (if range_subset (BitVec.setWidth 64 a) (to_bits n) 0x80000000#64 0x10000000#64 = true then
      some testPMA.head! else none) = some testPMA.head!
    rw [BitVec.setWidth_eq, hsub]; rfl
  have hal_paddr : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
    change (Int.ofNat a.toNat).tmod (Int.ofNat n) = 0
    have hmod : (Int.ofNat a.toNat).tmod (Int.ofNat n) = Int.ofNat (a.toNat % n) := rfl
    rw [hmod, hal]; rfl
  have hreg := run_readRegister m' (testSail_pma_reg m' hsys)
  simp only [pmaCheck, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, run_exceptT_lift,
    ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map, hreg,
    hmatch, override_PMA, mag_pma_check, is_mag_applicable_access,
    hal_paddr, Bool.true_or, ↓reduceIte, run_pure]
  rfl

private theorem intRange_loop_0_15 {m : SailMachine}
    (r : IntRange) (hst : r.start = 0) (hsp : r.stop = 15) (hstep : r.step = 1)
    (f : (i : Int) → i ∈ r → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i (hi : i ∈ r), (ExceptT.run (f i hi ())).run m = .ok (.ok (.yield ())) m) :
    ∀ cur : Int, 0 ≤ cur → (hmod : (cur - r.start) % r.step = 0) →
      ∀ k : Nat, (16 - cur).toNat = k →
      (ExceptT.run (IntRange.forIn'.loop r f () cur hmod)).run m = .ok (.ok ()) m := by
  intro cur h0 hmod k hk
  induction k generalizing cur with
  | zero =>
    rw [IntRange.forIn'.loop]
    have hgt : 15 < cur := by omega
    have hnot : ¬ cur ∈ r := by
      intro hc
      have := hc.1
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hsp] at this
      omega
    simp [hnot, ExceptT.run_pure]
  | succ k ih =>
    rw [IntRange.forIn'.loop]
    have hle : cur ≤ 15 := by omega
    have hmem : cur ∈ r := by
      refine ⟨?_, hmod⟩
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hst, hsp]
      omega
    simp only [hmem, ↓reduceDIte, ExceptT.run_bind, run_bind, hf cur hmem]
    exact ih (cur + r.step) (by omega) _ (by omega)

private theorem intRange_forIn_0_15 {m : SailMachine} (stop : Int) (hsp : stop = 15)
    {hpos : (1 : Int) ≠ 0}
    (f : Int → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i : Int, 0 ≤ i → i ≤ 15 → (ExceptT.run (f i ())).run m = .ok (.ok (.yield ())) m) :
    (ExceptT.run (forIn ({ stop := stop, step_pos := hpos } : IntRange) () f)).run m = .ok (.ok ()) m := by
  change (ExceptT.run (IntRange.forIn'.loop { stop := stop, step_pos := hpos }
    (fun i _ => f i) () 0 _)).run m = .ok (.ok ()) m
  exact intRange_loop_0_15 { stop := stop, step_pos := hpos } rfl hsp rfl (fun i _ => f i)
    (fun i hi => hf i hi.1.1 (by simp only [hsp] at hi; exact hi.1.2))
    0 (Int.le_refl _) rfl 16 (by omega)

private theorem test_pmp (m' : SailMachine) (hsys : SystemRegistersAgree testSail m')
    (a : BitVec 64) (n : Nat) :
    (pmpCheck (.Physaddr a) n (.InstructionFetch ()) .Machine).run m' = .ok none m' := by
  have hr1 : m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)) := by
    rw [hsys .pmpcfg_n ⟨by decide, by decide, rfl⟩]
    simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have hr2 : m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)) := by
    rw [hsys .pmpaddr_n ⟨by decide, by decide, rfl⟩]
    simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have hread : ∀ i : Nat, i < 64 →
      (pmpReadAddrReg i).run m' = .ok (0#64 : BitVec 64) m' := by
    intro i hi
    have hidx1 : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by simp [hi]
    have hidx2 : (Vector.replicate 64 (0#64 : BitVec 64))[i]! = 0#64 := by simp [hi]
    have hacc : Sail.BitVec.access (_get_Pmpcfg_ent_A 0#8) 1 = 0#1 := rfl
    have hgr : (sys_pmp_grain ≥b 1) = false := by decide
    simp only [pmpReadAddrReg, run_bind, run_readRegister m' hr1, hidx1,
      run_pure, run_readRegister m' hr2, hidx2, hacc, hgr, Bool.false_eq_true, ↓reduceIte]
  rw [pmpCheck]
  have hsysC : (sys_pmp_count == 0) = false := by decide
  rw [hsysC]; dsimp only [beq_iff_eq]
  simp only [SailME.run, PreSail.PreSailME.run, Bool.false_eq_true, ↓reduceIte,
    ExceptT.run_bind, run_bind]
  rw [intRange_forIn_0_15 (sys_pmp_count - 1) (by decide)]
  · simp only [ExceptT.run_pure]
    rfl
  · intro i hi0 hi15
    have hlt64 : i.toNat < 64 := by omega
    have hidx : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by
      change (Vector.replicate 64 (0#8 : BitVec 8))[i.toNat]! = 0#8
      simp [hlt64]
    have hmatch : ∀ prev,
        (pmpMatchAddr (.Physaddr a) (to_bits n) 0#8 0#64 prev).run m' =
          .ok .PMP_NoMatch m' := fun _ => rfl
    by_cases hgt : i > 0
    · have hb : (i>b0) = true := decide_eq_true hgt
      simp only [hb, ↓reduceIte, liftM, lift_sail, run_exceptT_lift, ExceptT.run_bind,
        ExceptT.run_pure, run_bind, run_map, hread _ (by omega : (i - 1).toNat < 64),
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]
    · have hb : (i>b0) = false := decide_eq_false hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte, liftM, lift_sail, run_exceptT_lift,
        ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map,
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]

private theorem test_mmio (m' : SailMachine) (hsys : SystemRegistersAgree testSail m')
    (a : BitVec 64) (n : Nat) (hlo : 0x80100000 ≤ a.toNat) :
    (within_mmio_readable (.Physaddr a) n).run m' = .ok false m' := by
  have hhtif : m'.regs.get? .htif_tohost_base = some none := by
    rw [hsys .htif_tohost_base ⟨by decide, by decide, rfl⟩]
    simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have hclint : (within_clint (.Physaddr a) n).run m' = .ok false m' := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hcb_le
      apply decide_eq_false
      have hcb : plat_clint_base.toNat + plat_clint_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hcb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hcb_le ⊢
      omega
  have hsig : (within_sig (.Physaddr a) n).run m' = .ok false m' := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hsb_le
      apply decide_eq_false
      have hsb : plat_sig_base.toNat + plat_sig_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hsb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hsb_le ⊢
      omega
  have hrvfi : get_config_rvfi () = false := rfl
  simp only [within_mmio_readable, hrvfi, Bool.false_eq_true, ↓reduceIte, run_orM, hclint, hsig,
    within_htif_readable, within_htif_writable, run_bind, run_readRegister m' hhtif,
    run_pure, Bool.false_and]

private theorem testSail_board : Board 0x80100000#64 testSail := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨?_, ⟨0#64, ?_, rfl⟩, ⟨(1#64 <<< 12) ||| (1#64 <<< 2), ?_, rfl⟩, ?_⟩
    · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [testSail, baseTestSail, mkTestSail]
    · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro m' hsys _ off n hn hal hoff
    have had : (0x80100000#64 + BitVec.ofNat 64 off).toNat = 0x80100000 + off := by
      have hoff64 : off < 2 ^ 64 := by omega
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
      omega
    have hmod : (0x80100000#64 + BitVec.ofNat 64 off).toNat % n = 0 := by
      rw [had]
      rcases hn with rfl | rfl <;> omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact test_pma m' hsys _ n hn hmod (by omega) (by omega)
    · exact test_pmp m' hsys _ n
    · exact test_mmio m' hsys _ n (by omega)

private theorem testSail_loaded : Loaded 0x80100000#64 testSail := by
  have hbase := mkTestSail_codeLoaded 28 testPaddedByte testCPU (by decide)
  have hmem : testSail.mem = (mkTestSail (mkCodeMem 28 testPaddedByte) testCPU).mem := rfl
  refine ⟨?_, 0#8, 0#8, ?_, ?_⟩
  · intro i hi
    have hbi := hbase i (by rw [bytes0_size] at hi; omega)
    rw [hmem]
    simpa [testPaddedByte, paddedByte, show i ≠ 26 by rw [bytes0_size] at hi; omega,
      show i ≠ 27 by rw [bytes0_size] at hi; omega] using hbi
  · rw [hmem]; simpa [testPaddedByte, paddedByte] using hbase 26 (by decide)
  · rw [hmem]; simpa [testPaddedByte, paddedByte] using hbase 27 (by decide)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := (0 : UInt64)
  let e : Env :=
    { sail := testSail
      cpu := testCPU
      base := 0x80100000#64
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree testSail testCPU
      board := Board 0x80100000#64 testSail
      placed := Loaded 0x80100000#64 testSail
      imageRead := HasExtM testSail
      canRead := fun _ _ => true
      canWrite := fun _ _ => true
      execRun := FnRun }
  refine ⟨e, fun _ => 0#8, a, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { board := testSail_board
      view := testSail_agree
      placed := testSail_loaded
      imageRead := ⟨(1#64 <<< 12) ||| (1#64 <<< 2),
        by simp [testSail, baseTestSail, mkTestSail], by decide⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        rfl
      argFit := fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := ⟨by decide, by decide⟩
      raEven := by decide
      stackApart := fun p hp => by
        simp [Contract.stack, e, testCPU, CPU.reg] at hp
        omega
      dataApart := fun _ h => False.elim h
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.Proofs.RISCV64.lantern_compressed_len

namespace Lantern.RISCV64.lantern_compressed_len

abbrev machine : Lantern.Contract.Machine Lantern.Reference.CompressedLen.Args :=
  Lantern.Proofs.RISCV64.lantern_compressed_len.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.CompressedLen.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compressed_len.stepBound

theorem equal : Lantern.Reference.CompressedLen.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compressed_len.equal

theorem publicTrace : Lantern.Reference.CompressedLen.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compressed_len.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.CompressedLen.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compressed_len.nonVacuity

end Lantern.RISCV64.lantern_compressed_len
end
