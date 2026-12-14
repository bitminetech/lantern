import LanternProofs.RISCV64.lantern_merkle_add.Prologue

/-! Scalar data and register operations from physically loaded caller words. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

theorem base_fetch_pre {caller short : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow caller 274) (baseEven : caller.toNat % 2 = 0)
    (loaded : CallerLoaded caller short s.mem)
    (hpc : s.pc = caller + BitVec.ofNat 64 off) (room : off + 4 ≤ 272) (offEven : off % 2 = 0)
    (fixed : off + 3 < 0x88 ∨ 0x90 ≤ off)
    {w : BitVec 32} (hw : fixedWordAt off = w) (hrvc : isRVC (fixedHalfAt off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have w4 := hplaced.offset (k := off) (size := 4) (by omega)
  have w2 := hplaced.offset (k := off) (size := 2) (by omega)
  have w2b : RAMWindow (caller + BitVec.ofNat 64 off + 2#64) 2 := by
    rw [BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact hplaced.offset (k := off + 2) (size := 2) (by omega)
  have hnowrap := hplaced.noWrap
  have evenPC : s.pc.toNat % 2 = 0 := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : caller.toNat + off < 2 ^ 64), Nat.add_mod, baseEven, offEven]
  refine ⟨evenPC, hpc ▸ w4, fun _ => hpc ▸ canReadSpan_of_ramWindow _ 4 w4,
    fun _ => hpc ▸ canReadSpan_of_ramWindow _ 2 w2, fun _ => hpc ▸ canReadSpan_of_ramWindow _ 2 w2b, ?_, ?_⟩
  · rw [hpc, ← hw]; exact readFixedWord loaded (by omega) fixed
  · rw [hpc, readFixedHalf loaded (by omega) (by omega), hrvc]

theorem step_base_gpr {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base 274) (hbase8 : base.toNat % 2 = 0)
    (hload : CallerLoaded base short s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ 272) (hoff2 : off % 2 = 0)
    (fixed : off + 3 < 0x88 ∨ 0x90 ≤ off)
    (w : BitVec 32) (hw : fixedWordAt off = w) (hrvc : isRVC (fixedHalfAt off) = false)
    (inst : instruction) (hdec : (ext_decode w).run m = .ok inst m)
    (dst : Reg) (val : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) dst val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 4) dst val) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 fixed hw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 inst dst val hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b w hread hr inst hdec hret, hb', hag'⟩

theorem step_ld_8 {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base 274) (hbase8 : base.toNat % 2 = 0)
    (hload : CallerLoaded base short s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ 272) (hoff2 : off % 2 = 0)
    (fixed : off + 3 < 0x88 ∨ 0x90 ≤ off)
    (w : BitVec 32) (hw : fixedWordAt off = w) (hrvc : isRVC (fixedHalfAt off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 fixed hw hrvc
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have hexec := execute_LOAD8_RAM next s rs1 rd imm
    (board.of_system (SystemRegistersAgree.setNextPC m pc))
    (agree.regs.next pc) (agree.ram.of_mem_eq rfl)
    hwin hal (canReadSpan_of_ramWindow _ 8 hwin)
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4
    (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) rd
    (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr _ hdec hret, hb', hag'⟩

theorem step_sd_8 {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base 274) (hbase8 : base.toNat % 2 = 0)
    (hload : CallerLoaded base short s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ 272) (hoff2 : off % 2 = 0)
    (fixed : off + 3 < 0x88 ∨ 0x90 ≤ off)
    (w : BitVec 32) (hw : fixedWordAt off = w) (hrvc : isRVC (fixedHalfAt off) = false)
    (imm : BitVec 12) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)))) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)))) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 fixed hw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s agree board rs2 rs1 imm hwin hal
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr _ hdec hret, hb', ?_⟩
  simpa only [cpuStep, ← store8Fun_eq_store64Mem] using hag'

end Lantern.Proofs.RISCV64.lantern_merkle_add
