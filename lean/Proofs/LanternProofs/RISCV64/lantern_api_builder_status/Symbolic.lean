import LanternProofs.RISCV64.lantern_api_builder_status.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def snap (e : Env) : Nat → CPU
  | 0 => e.cpu
  | n + 1 => cpuStep (snap e n) instrs[n]!

def expectedAccess (a : Args) : Nat → List DataAccess
  | 0 => [⟨false, addr (a.builder + withdrawableOffset), 8⟩]
  | 1 => [⟨false, addr (a.builder + depositOffset), 8⟩]
  | 2 => [⟨false, addr a.epoch, 8⟩]
  | 9 => [⟨true, addr a.out, 8⟩]
  | _ => []

def atIndex (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨e.base + addr (4 * i), e.cpu.reg 2, expectedAccess a i, none⟩

def events (e : Env) (a : Args) : List Event := (List.range 12).map (atIndex e a)

theorem snapCases {i : Nat} (hi : i ≤ 11) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega

private theorem stepPC (s : CPU) (i : Nat) (hi : i < 11) :
    (cpuStep s instrs[i]!).pc = s.pc + 4#64 := by
  rcases snapCases (Nat.le_of_lt hi) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | omega

private theorem rawPC (e : Env) (i : Nat) (hi : i ≤ 11) :
    (snap e i).pc = e.cpu.pc + addr (4 * i) := by
  induction i with
  | zero => exact (BitVec.add_zero _).symm
  | succ i ih =>
    change (cpuStep (snap e i) instrs[i]!).pc = _
    rw [stepPC _ i (by omega), ih (by omega), BitVec.add_assoc]
    exact congrArg (e.cpu.pc + ·) ((BitVec.ofNat_add (4 * i) 4).symm)

theorem snapPC {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) {i : Nat} (hi : i ≤ 11) :
    (snap e i).pc = e.base + addr (4 * i) := by
  rw [rawPC e i hi, ha.2.pc, ha.1.entryOffset, BitVec.add_zero]

theorem builderArg {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    e.cpu.reg 10 = addr a.builder := ha.2.argRegs 0 (by simp [argsList])

theorem epochArg {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    e.cpu.reg 11 = addr a.epoch := ha.2.argRegs 1 (by simp [argsList])

theorem outArg {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    e.cpu.reg 12 = addr a.out := ha.2.argRegs 2 (by simp [argsList])

private theorem stepReg (s : CPU) (i : Nat) (hi : i ≤ 11) (r : Reg)
    (n5 : r ≠ 5) (n6 : r ≠ 6) (n7 : r ≠ 7) (n10 : r ≠ 10) :
    (cpuStep s instrs[i]!).reg r = s.reg r := by
  have keep {dst : Reg} (hne : r ≠ dst) (v : Addr) :
      (cpuPut (cpuAdvance s 4) dst v).reg r = s.reg r :=
    reg_writeRegCpu_other (cpuAdvance s 4) hne v
  rcases snapCases hi with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keep n5 _
  · exact keep n6 _
  · exact keep n7 _
  · exact keep n5 _
  · exact keep n6 _
  · exact keep n7 _
  · exact keep n6 _
  · exact keep n5 _
  · exact keep n6 _
  · rfl
  · exact keep n10 _
  · rfl

theorem snapReg {e : Env} {i : Nat} (hi : i ≤ 12) (r : Reg)
    (n5 : r ≠ 5) (n6 : r ≠ 6) (n7 : r ≠ 7) (n10 : r ≠ 10) :
    (snap e i).reg r = e.cpu.reg r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (cpuStep (snap e i) instrs[i]!).reg r = _
    rw [stepReg _ i (by omega) r n5 n6 n7 n10, ih (by omega)]

theorem snapSP (e : Env) (i : Nat) (hi : i ≤ 12) : (snap e i).reg 2 = e.cpu.reg 2 :=
  snapReg hi _ (by decide) (by decide) (by decide) (by decide)

theorem snapRA (e : Env) (i : Nat) (hi : i ≤ 12) : (snap e i).reg 1 = e.cpu.reg 1 :=
  snapReg hi _ (by decide) (by decide) (by decide) (by decide)

private theorem loadAccess (s : CPU) (dst src : Reg) (imm : BitVec 12) :
    accesses s (load dst src imm) = [⟨false, s.reg src + imm.signExtend 64, 8⟩] := rfl

private theorem publishAccess (s : CPU) :
    accesses s publish = [⟨true, s.reg 12, 8⟩] := by
  change [DataAccess.mk true (s.reg 12 + 0#64) 8] = _
  rw [BitVec.add_zero]

private theorem snapAccess {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (hi : i ≤ 11) : accesses (snap e i) instrs[i]! = expectedAccess a i := by
  rcases snapCases hi with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change accesses (snap e 0) withdraw = _
    rw [loadAccess]
    change [DataAccess.mk false (e.cpu.reg 10 + 88#64) 8] =
      [DataAccess.mk false (addr (a.builder + withdrawableOffset)) 8]
    rw [builderArg ha]
    exact congrArg (fun p => [DataAccess.mk false p 8]) ((BitVec.ofNat_add a.builder 88).symm)
  · change accesses (snap e 1) deposit = _
    rw [loadAccess]
    change [DataAccess.mk false (e.cpu.reg 10 + 80#64) 8] =
      [DataAccess.mk false (addr (a.builder + depositOffset)) 8]
    rw [builderArg ha]
    exact congrArg (fun p => [DataAccess.mk false p 8]) ((BitVec.ofNat_add a.builder 80).symm)
  · change accesses (snap e 2) finalized = _
    rw [loadAccess]
    have h : (snap e 2).reg 11 = addr a.epoch :=
      (snapReg (i := 2) (by decide) 11 (by decide) (by decide) (by decide) (by decide)).trans (epochArg ha)
    change [DataAccess.mk false ((snap e 2).reg 11 + 0#64) 8] =
      [DataAccess.mk false (addr a.epoch) 8]
    rw [h, BitVec.add_zero]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change accesses (snap e 9) publish = _
    rw [publishAccess]
    have h : (snap e 9).reg 12 = addr a.out :=
      (snapReg (i := 9) (by decide) 12 (by decide) (by decide) (by decide) (by decide)).trans (outArg ha)
    change [DataAccess.mk true ((snap e 9).reg 12) 8] = [DataAccess.mk true (addr a.out) 8]
    rw [h]
  · rfl
  · rfl

theorem dataTrace {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (i : Nat)
    (hi : i ≤ 11) :
    ⟨(snap e i).pc, (snap e i).reg 2, accesses (snap e i) instrs[i]!, none⟩ = atIndex e a i := by
  rw [snapPC ha hi, snapSP _ _ (by omega), snapAccess ha i hi]
  rfl

theorem priorMemory (e : Env) (i : Nat) (hi : i ≤ 9) : (snap e i).mem = e.cpu.mem := by
  rcases snapCases (by omega : i ≤ 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | omega

theorem computed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    (snap e 9).reg 6 = addr (output m a) := by
  have hmem : e.cpu.mem = m := funext ha.2.memory
  have hw : e.cpu.reg 10 + 88#64 = addr (a.builder + withdrawableOffset) := by
    rw [builderArg ha]; exact (BitVec.ofNat_add a.builder _).symm
  have hd : e.cpu.reg 10 + 80#64 = addr (a.builder + depositOffset) := by
    rw [builderArg ha]; exact (BitVec.ofNat_add a.builder _).symm
  have hfw : Fits (a.builder + withdrawableOffset) 8 := he.builderFits
  have hfd : Fits (a.builder + depositOffset) 8 := by
    have h := he.builderFits
    unfold Fits builderBytes NodeBuilders.stride depositOffset at *
    omega
  have rwrd := read64Mem_eq_ofNat_u64At m _ hfw
  have rdrd := read64Mem_eq_ofNat_u64At m _ hfd
  have rerd := read64Mem_eq_ofNat_u64At m _ he.epochFits
  change (if (read64Mem e.cpu.mem (e.cpu.reg 10 + 80#64)).toNat <
      (read64Mem e.cpu.mem (e.cpu.reg 11 + 0#64)).toNat then 1#64 else 0#64) &&&
    ((if (read64Mem e.cpu.mem (e.cpu.reg 10 + 88#64)).toNat < 2 ^ 64 - 1 then 1#64 else 0#64) +
      18446744073709551615#64) |||
    ((if (read64Mem e.cpu.mem (e.cpu.reg 10 + 88#64)).toNat < 2 ^ 64 - 1 then 1#64 else 0#64) <<< 1) =
    addr (output m a)
  rw [hw, hd, BitVec.add_zero, epochArg ha, hmem, rwrd, rdrd, rerd]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (SaturatingSub.u64At_lt m _)]
  have hlt := SaturatingSub.u64At_lt m (a.builder + withdrawableOffset)
  rw [output_eq_words]
  by_cases h : u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1
  · by_cases c : u64At m (a.builder + depositOffset) < u64At m a.epoch <;> simp [h, c] <;> decide
  · have h' : u64At m (a.builder + withdrawableOffset) < 2 ^ 64 - 1 := by omega
    by_cases c : u64At m (a.builder + depositOffset) < u64At m a.epoch <;> simp [h, h', c] <;> decide

theorem afterMemory (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (i : Nat) (lo : 10 ≤ i) (hi : i ≤ 12) :
    (snap e i).mem = store64Mem e.cpu.mem (addr a.out) (addr (output m a)) := by
  have h : i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases h with rfl | rfl | rfl <;>
    change store64Mem (snap e 9).mem ((snap e 9).reg 12 + 0#64) ((snap e 9).reg 6) = _ <;>
    rw [BitVec.add_zero, snapReg (by decide) _ (by decide) (by decide) (by decide) (by decide),
      outArg ha, computed e m a he ha, priorMemory e _ (by decide)]

theorem callStatus (e : Env) : (snap e 12).reg 10 = 0 := rfl

theorem returnPC {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    (snap e 12).pc = e.cpu.reg 1 := by
  change (snap e 11).reg 1 &&& ~~~(1#64) = _
  rw [snapRA e 11 (by decide), evenMask _ ha.2.raEven]

theorem keepsGPR (e : Env) (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    (snap e 12).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact snapReg (by decide) _ (by decide) (by decide) (by decide) (by decide)

end Lantern.Proofs.RISCV64.lantern_api_builder_status
