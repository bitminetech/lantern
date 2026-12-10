import LanternModels.RISCV64.lantern_saturating_subImage
import LanternProofs.RISCV64.Contract
import LanternReference.SaturatingSub

/-!
Formal verification of `lantern_saturating_sub` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.SaturatingSub.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_saturating_sub.{bytes0, relocations0}`, executing on the
pinned Sail model (`Lantern.Models.RISCV64.stepScalar`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_saturating_sub

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_saturating_sub (bytes0 relocations0)
open Lantern.Proofs.RISCV64.Contract
open Lantern.Reference
open Lantern.Reference.SaturatingSub

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

/-! ## Linked built-code image (`bytes0` + `relocations0`) -/

private def linkedBytes : ByteArray :=
  if relocations0 == [⟨0x6, ".local+0xe", "R_RISCV_BRANCH"⟩] then
    ByteArray.mk (bytes0.data.set! 7 (bytes0.data[7]! ||| (0x04 : UInt8)))
  else
    bytes0

private theorem linkedBytes_size : linkedBytes.size = 20 := by decide

private def linkedByte (i : Nat) : BitVec 8 :=
  (linkedBytes.data[i]!).toBitVec

private theorem linkedByte_val_0 : linkedByte 0 = 0x14#8 := by decide
private theorem linkedByte_val_1 : linkedByte 1 = 0x61#8 := by decide
private theorem linkedByte_val_2 : linkedByte 2 = 0x98#8 := by decide
private theorem linkedByte_val_3 : linkedByte 3 = 0x61#8 := by decide
private theorem linkedByte_val_4 : linkedByte 4 = 0x81#8 := by decide
private theorem linkedByte_val_5 : linkedByte 5 = 0x47#8 := by decide
private theorem linkedByte_val_6 : linkedByte 6 = 0x63#8 := by decide
private theorem linkedByte_val_7 : linkedByte 7 = 0x74#8 := by decide
private theorem linkedByte_val_8 : linkedByte 8 = 0xd7#8 := by decide
private theorem linkedByte_val_9 : linkedByte 9 = 0x00#8 := by decide
private theorem linkedByte_val_10 : linkedByte 10 = 0xb3#8 := by decide
private theorem linkedByte_val_11 : linkedByte 11 = 0x87#8 := by decide
private theorem linkedByte_val_12 : linkedByte 12 = 0xe6#8 := by decide
private theorem linkedByte_val_13 : linkedByte 13 = 0x40#8 := by decide
private theorem linkedByte_val_14 : linkedByte 14 = 0x1c#8 := by decide
private theorem linkedByte_val_15 : linkedByte 15 = 0xe2#8 := by decide
private theorem linkedByte_val_16 : linkedByte 16 = 0x01#8 := by decide
private theorem linkedByte_val_17 : linkedByte 17 = 0x45#8 := by decide
private theorem linkedByte_val_18 : linkedByte 18 = 0x82#8 := by decide
private theorem linkedByte_val_19 : linkedByte 19 = 0x80#8 := by decide

private abbrev i0 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev i1 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev i2 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 15#5))
private abbrev i3 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 13#5, .Regidx 14#5, .BGEU))
private abbrev i4 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 15#5, .SUB))
private abbrev i5 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3))
private abbrev i6 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ## Sail register/board/RAM correspondence -/

private abbrev Gpr := { r : Register // RegisterType r = Addr }

private def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

private def gprIndex : Register → Reg
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5
  | .x6 => 6 | .x7 => 7 | .x8 => 8 | .x9 => 9 | .x10 => 10
  | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15
  | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20
  | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25
  | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30
  | .x31 => 31 | _ => 0

private theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  rcases (by omega :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  rcases (by omega :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  intro n hn
  rcases (by omega :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def readGpr (m : SailMachine) (r : Reg) : Option Addr :=
  if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

private def writeGpr (m : SailMachine) (r : Reg) (v : Addr) : SailMachine :=
  if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

private def setPC (m : SailMachine) (pc : Addr) : SailMachine :=
  { m with regs := m.regs.insert .PC pc }

private def setNextPC (m : SailMachine) (pc : Addr) : SailMachine :=
  { m with regs := m.regs.insert .nextPC pc }

private def cpuPut (s : CPU) (r : Reg) (v : Addr) : CPU :=
  if r = 0 then s else { s with regs := fun q => if q = r then v else s.regs q }

private theorem cpu_reg_zero (s : CPU) : s.reg 0 = 0 := by simp [CPU.reg]

private theorem cpu_reg_put_same (s : CPU) (r : Reg) (hne : r ≠ 0) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  have hr : (r = 0#5) = False := eq_false hne
  simp [cpuPut, CPU.reg, hr]

private theorem cpu_reg_put_ne (s : CPU) (r1 r2 : Reg) (hne : r1 ≠ r2) (v : Addr) :
    (cpuPut s r1 v).reg r2 = s.reg r2 := by
  by_cases h1 : r1 = 0
  · simp [cpuPut, h1]
  · have h1f : (r1 = 0#5) = False := eq_false h1
    have hnef : (r2 = r1) = False := eq_false hne.symm
    simp [cpuPut, CPU.reg, h1f, hnef]

private def scalarRAMRegion : PMA_Region :=
  { base := 0x80000000
    size := 0x80000000
    include_in_device_tree := false
    attributes := { (default : PMA) with
      mem_type := .MainMemory
      executable := true
      readable := true
      writable := true
      read_idempotent := true
      write_idempotent := true } }

private structure ScalarBoard (s : SailMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  privilege : s.regs.get? .cur_privilege = some .Machine
  status : s.regs.get? .mstatus = some 0
  security : s.regs.get? .mseccfg = some 0
  pmpConfig : s.regs.get? .pmpcfg_n = some (.replicate 64 0)
  pmpAddresses : s.regs.get? .pmpaddr_n = some (.replicate 64 0)
  htif : s.regs.get? .htif_tohost_base = some none
  pma : s.regs.get? .pma_regions = some [scalarRAMRegion]

private def SystemRegister : Register → Bool
  | .misa | .cur_privilege | .mstatus | .mseccfg | .pmpcfg_n | .pmpaddr_n
  | .htif_tohost_base | .pma_regions => true
  | _ => false

private def SystemRegistersAgree (a b : SailMachine) : Prop :=
  ∀ r, SystemRegister r = true → b.regs.get? r = a.regs.get? r

private theorem SystemRegistersAgree.trans {a b c : SailMachine}
    (h1 : SystemRegistersAgree a b) (h2 : SystemRegistersAgree b c) :
    SystemRegistersAgree a c := fun r hr => (h2 r hr).trans (h1 r hr)

private theorem ScalarBoard.of_system {s next : SailMachine}
    (board : ScalarBoard s) (same : SystemRegistersAgree s next) : ScalarBoard next :=
  ⟨(same .misa rfl).trans board.misa,
   (same .cur_privilege rfl).trans board.privilege,
   (same .mstatus rfl).trans board.status,
   (same .mseccfg rfl).trans board.security,
   (same .pmpcfg_n rfl).trans board.pmpConfig,
   (same .pmpaddr_n rfl).trans board.pmpAddresses,
   (same .htif_tohost_base rfl).trans board.htif,
   (same .pma_regions rfl).trans board.pma⟩

private theorem gpr_not_system (r : Reg) (hr : r ≠ 0) : SystemRegister (gpr r).val = false := by
  refine forall_reg (P := fun r => r ≠ 0 → SystemRegister (gpr r).val = false) ?_ r hr
  intro n hn hne
  rcases (by omega :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals rfl

private theorem sys_ne_pc : ∀ r, SystemRegister r = true → r ≠ .PC := by
  intro r hr heq; subst heq; cases hr

private theorem sys_ne_nextPC : ∀ r, SystemRegister r = true → r ≠ .nextPC := by
  intro r hr heq; subst heq; cases hr

private theorem sys_setPC (m : SailMachine) (pc : Addr) :
    SystemRegistersAgree m (setPC m pc) := by
  intro r hr
  have hne : r ≠ .PC := sys_ne_pc r hr
  dsimp only [setPC]
  rw [Std.ExtDHashMap.get?_insert]
  split
  · next heq => exact absurd (beq_iff_eq.mp heq).symm hne
  · rfl

private theorem sys_setNextPC (m : SailMachine) (pc : Addr) :
    SystemRegistersAgree m (setNextPC m pc) := by
  intro r hr
  have hne : r ≠ .nextPC := sys_ne_nextPC r hr
  dsimp only [setNextPC]
  rw [Std.ExtDHashMap.get?_insert]
  split
  · next heq => exact absurd (beq_iff_eq.mp heq).symm hne
  · rfl

private theorem sys_writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    SystemRegistersAgree m (writeGpr m d v) := by
  intro r hr
  by_cases hd : d = 0
  · unfold writeGpr; simp [hd]
  · have hne : (gpr d).val ≠ r := by
      intro heq; have := gpr_not_system d hd; rw [heq, hr] at this; cases this
    have hdf : (d = 0) = False := eq_false hd
    unfold writeGpr
    simp only [hdf, ↓reduceIte, Std.ExtDHashMap.get?_insert]
    split
    · next heq => exact absurd (beq_iff_eq.mp heq) hne
    · rfl

private structure RegistersAgree (m : SailMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r, readGpr m r = some (s.reg r)

private theorem RegistersAgree.setPC {m : SailMachine} {s : CPU} (h : RegistersAgree m s) (pc : Addr) :
    RegistersAgree (setPC m pc) { s with pc := pc } := by
  unfold Lantern.RISCV64.lantern_saturating_sub.setPC
  refine ⟨?_, ?_⟩
  · simp
  · intro r
    by_cases hr : r = 0
    · unfold readGpr; simp [hr, CPU.reg]
    · have hne : (gpr r).val ≠ .PC := gpr_ne_pc r
      have hrf : (r = 0) = False := eq_false hr
      have hg := h.gprs r
      unfold readGpr at hg ⊢
      simp only [CPU.reg, hrf, ↓reduceIte, Std.ExtDHashMap.get?_insert] at hg ⊢
      split
      · next heq => exact absurd (beq_iff_eq.mp heq).symm hne
      · exact hg

private theorem RegistersAgree.setNextPC {m : SailMachine} {s : CPU} (h : RegistersAgree m s) (pc : Addr) :
    RegistersAgree (setNextPC m pc) s := by
  unfold Lantern.RISCV64.lantern_saturating_sub.setNextPC
  refine ⟨?_, ?_⟩
  · simp only [Std.ExtDHashMap.get?_insert]
    split
    · next heq => cases (beq_iff_eq.mp heq)
    · exact h.pc
  · intro r
    by_cases hr : r = 0
    · unfold readGpr; simp [hr, CPU.reg]
    · have hne : (gpr r).val ≠ .nextPC := gpr_ne_nextPC r
      have hrf : (r = 0) = False := eq_false hr
      have hg := h.gprs r
      unfold readGpr at hg ⊢
      simp only [hrf, ↓reduceIte, Std.ExtDHashMap.get?_insert] at hg ⊢
      split
      · next heq => exact absurd (beq_iff_eq.mp heq).symm hne
      · exact hg

private theorem RegistersAgree.writeGpr {m : SailMachine} {s : CPU} (h : RegistersAgree m s)
    (d : Reg) (v : Addr) : RegistersAgree (writeGpr m d v) (cpuPut s d v) := by
  by_cases hd : d = 0
  · unfold Lantern.RISCV64.lantern_saturating_sub.writeGpr cpuPut; simp [hd]; exact h
  · have hdf : (d = 0) = False := eq_false hd
    unfold Lantern.RISCV64.lantern_saturating_sub.writeGpr cpuPut
    simp only [hdf, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have hne : .PC ≠ (gpr d).val := (gpr_ne_pc d).symm
      simp only [Std.ExtDHashMap.get?_insert]
      split
      · next heq => exact absurd (beq_iff_eq.mp heq).symm hne
      · exact h.pc
    · intro r
      by_cases hr : r = 0
      · unfold readGpr; simp [hr, CPU.reg]
      · have hrf : (r = 0) = False := eq_false hr
        by_cases hdr : r = d
        · subst hdr
          unfold readGpr CPU.reg
          simp only [hrf, ↓reduceIte, Std.ExtDHashMap.get?_insert]
          simp [cast_cast]
        · have hne : (gpr r).val ≠ (gpr d).val := fun eq => hdr (gpr_injective eq)
          have hne_rd : (r = d) = False := eq_false hdr
          have hg := h.gprs r
          unfold readGpr CPU.reg at hg ⊢
          simp only [hrf, hne_rd, ↓reduceIte, Std.ExtDHashMap.get?_insert] at hg ⊢
          split
          · next heq => exact absurd (beq_iff_eq.mp heq).symm hne
          · exact hg

private def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

private def RAMAgrees (m : SailMachine) (mem : Lantern.Reference.Memory)
    (canRead : Addr → Nat → Bool) : Prop :=
  ∀ p : Addr, canRead p 1 = true → m.mem.get? p.toNat = some (mem p)

private structure StateAgrees (m : SailMachine) (s : CPU) (canRead : Addr → Nat → Bool) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees m s.mem canRead

/-! ## Sail monad & register/RAM step lemmas -/

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : SailMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m' | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]; cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : SailMachine) : (pure a : SailM α).run m = .ok a m := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : SailMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m' | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]; cases a m <;> rfl

private theorem run_andM (x y : SailM Bool) (m : SailMachine) :
    ((x <&&> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => y.run m' | .ok false m' => .ok false m' | .error e m' => .error e m' := by
  simp only [andM, run_bind]; cases h : x.run m with | ok b _ => cases b <;> rfl | error _ _ => rfl

private theorem run_orM (x y : SailM Bool) (m : SailMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m' | .ok false m' => y.run m' | .error e m' => .error e m' := by
  simp only [orM, run_bind]; cases h : x.run m with | ok b _ => cases b <;> rfl | error _ _ => rfl

private theorem run_readReg (s : SailMachine) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) :
    (LeanRV64D.readReg r).run s = .ok v s := by
  simp [LeanRV64D.readReg, PreSail.readReg, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

private theorem run_writeReg (s : SailMachine) (r : Register) (v : RegisterType r) :
    (LeanRV64D.writeReg r v).run s = .ok () { s with regs := s.regs.insert r v } := rfl

private theorem run_get_arch_pc (m : SailMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m := by
  simp [get_arch_pc, run_readReg m .PC s.pc h.pc]

private theorem run_set_next_pc (m : SailMachine) (pc : Addr) :
    (set_next_pc pc).run m = .ok () (setNextPC m pc) := by
  simp [set_next_pc, run_writeReg, setNextPC]

private theorem run_tick_pc (m : SailMachine) (target : Addr)
    (ht : m.regs.get? .nextPC = some target) :
    (tick_pc ()).run m = .ok () (setPC m target) := by
  have hpc : (setPC m target).regs.get? .PC = some target := by
    dsimp only [setPC]; rw [Std.ExtDHashMap.get?_insert]; simp
  have hread := run_readReg (setPC m target) .PC target hpc
  simp [tick_pc, run_map, run_readReg m .nextPC target ht, run_writeReg,
    show { m with regs := m.regs.insert .PC target } = setPC m target from rfl,
    hread, pc_write_callback]

private theorem run_xreg_write_callback (r : regidx) (v : Addr) (s : SailMachine) :
    (xreg_write_callback r v).run s = .ok () s := by
  cases r with | Regidx w =>
  simp [xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches,
    get_config_use_abi_names, Functions.not, xreg_full_write_callback]

private theorem readGpr_cast (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (r : Reg) (hr0 : r ≠ 0) (reg : Register) (hreg : (gpr r).val = reg)
    (ht : RegisterType reg = Addr) :
    m.regs.get? reg = some (cast ht.symm (s.reg r)) := by
  have hg := h.gprs r
  have hrf : (r = 0) = False := eq_false hr0
  unfold readGpr at hg
  simp only [hrf, ↓reduceIte] at hg
  cases hget : m.regs.get? (gpr r).val with
  | none => rw [hget] at hg; cases hg
  | some v =>
    rw [hget] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    subst hreg
    have hv : v = cast ht.symm (s.reg r) := by
      rw [← hg, cast_cast, cast_eq]
    simpa [hv] using hget

private theorem run_readGpr_nz (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (n : Nat) (hpos : 0 < n) (hn : n < 32) :
    (rX_bits (.Regidx (BitVec.ofNat 5 n))).run m = .ok (s.reg (BitVec.ofNat 5 n)) m := by
  have hne0 : BitVec.ofNat 5 n ≠ 0 := by
    intro h0; have := congrArg BitVec.toNat h0
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 32)] at this; omega
  rcases (by omega :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hg := readGpr_cast m s h 1#5 hne0 .x1 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x1 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 2#5 hne0 .x2 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x2 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 3#5 hne0 .x3 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x3 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 4#5 hne0 .x4 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x4 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 5#5 hne0 .x5 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x5 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 6#5 hne0 .x6 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x6 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 7#5 hne0 .x7 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x7 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 8#5 hne0 .x8 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x8 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 9#5 hne0 .x9 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x9 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 10#5 hne0 .x10 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x10 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 11#5 hne0 .x11 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x11 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 12#5 hne0 .x12 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x12 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 13#5 hne0 .x13 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x13 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 14#5 hne0 .x14 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x14 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 15#5 hne0 .x15 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x15 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 16#5 hne0 .x16 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x16 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 17#5 hne0 .x17 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x17 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 18#5 hne0 .x18 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x18 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 19#5 hne0 .x19 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x19 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 20#5 hne0 .x20 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x20 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 21#5 hne0 .x21 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x21 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 22#5 hne0 .x22 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x22 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 23#5 hne0 .x23 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x23 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 24#5 hne0 .x24 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x24 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 25#5 hne0 .x25 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x25 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 26#5 hne0 .x26 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x26 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 27#5 hne0 .x27 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x27 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 28#5 hne0 .x28 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x28 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 29#5 hne0 .x29 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x29 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 30#5 hne0 .x30 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x30 _ hg, regval_from_reg]
  · have hg := readGpr_cast m s h 31#5 hne0 .x31 rfl rfl
    simp [rX_bits, rX, Sail.BitVec.toNatInt, run_readReg _ .x31 _ hg, regval_from_reg]

private theorem run_readGpr (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  by_cases h0 : r = 0
  · subst h0; simp [rX_bits, rX, Sail.BitVec.toNatInt, zero_reg, CPU.reg, regval_from_reg, zeros]
  · have hpos : 0 < r.toNat := Nat.pos_of_ne_zero (fun hz => h0 (BitVec.eq_of_toNat_eq hz))
    simpa using run_readGpr_nz m s h r.toNat hpos r.isLt

private theorem run_writeGpr_nz (m : SailMachine) (n : Nat) (hpos : 0 < n) (hn : n < 32) (v : Addr) :
    (wX_bits (.Regidx (BitVec.ofNat 5 n)) v).run m = .ok () (writeGpr m (BitVec.ofNat 5 n) v) := by
  have hne0 : BitVec.ofNat 5 n ≠ 0 := by
    intro h0; have := congrArg BitVec.toNat h0
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 32)] at this; omega
  have hnf : (BitVec.ofNat 5 n = 0) = False := eq_false hne0
  unfold writeGpr
  simp only [hnf, ↓reduceIte]
  rcases (by omega :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact (by
    simp [wX_bits, wX, Sail.BitVec.toNatInt, gpr, run_writeReg,
      run_xreg_write_callback, regval_into_reg]; try rfl)

private theorem run_writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    (wX_bits (.Regidx d) v).run m = .ok () (writeGpr m d v) := by
  by_cases h0 : d = 0
  · subst h0; unfold writeGpr; simp [wX_bits, wX, Sail.BitVec.toNatInt]
  · have hpos : 0 < d.toNat := Nat.pos_of_ne_zero (fun hz => h0 (BitVec.eq_of_toNat_eq hz))
    simpa using run_writeGpr_nz m d.toNat hpos d.isLt v

private theorem run_zca (s : SailMachine) (h : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readReg s .misa _ h] <;> rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_ziccif (s : SailMachine) :
    (currentlyEnabled .Ext_Ziccif).run s = .ok true s := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports]

private theorem run_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports]

private theorem run_zicfilp (s : SailMachine)
    (hpriv : s.regs.get? .cur_privilege = some .Machine)
    (hsec : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readReg s .mseccfg 0 hsec, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readReg s .cur_privilege .Machine hpriv, hartSupports, run_andM]

/-! ## Memory read/write/fetch correspondence in ordinary RAM -/

private def readValue (mem : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => mem a
  | n + 2 => (readValue mem (a + 1#64) (n + 1)).append (mem a)

private def write64 (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 0#64 then v.extractLsb' 0 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 7#64 then v.extractLsb' 56 8
    else mem p

private theorem readValue_toNat_8 (mem : Lantern.Reference.Memory) (a : Addr) (hfit : a.toNat + 8 ≤ 2 ^ 64) :
    (readValue mem a 8).toNat = u64At mem a.toNat := by
  have hadd : ∀ i : Nat, i < 8 → (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbytes : ∀ i : Nat, i < 8 → (byteAt mem (a.toNat + i)).toNat = (mem (a + BitVec.ofNat 64 i)).toNat := by
    intro i hi
    unfold byteAt addr
    change (mem (BitVec.ofNat 64 (a.toNat + i))).toNat = (mem (a + BitVec.ofNat 64 i)).toNat
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [hadd i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb0 := hbytes 0 (by omega)
  have hb1 := hbytes 1 (by omega)
  have hb2 := hbytes 2 (by omega)
  have hb3 := hbytes 3 (by omega)
  have hb4 := hbytes 4 (by omega)
  have hb5 := hbytes 5 (by omega)
  have hb6 := hbytes 6 (by omega)
  have hb7 := hbytes 7 (by omega)
  have toNat_append : ∀ {n m : Nat} (hi : BitVec n) (lo : BitVec m),
      (BitVec.append hi lo).toNat = hi.toNat * 2 ^ m + lo.toNat := by
    intro n m hi lo
    let hi' : BitVec (n + m) := hi.setWidth (n + m)
    let lo' : BitVec (n + m) := lo.setWidth (n + m)
    have hor : BitVec.append hi lo = (hi' <<< m) ||| lo' := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      change (hi +++ lo).getLsbD k = ((hi' <<< m) ||| lo').getLsbD k
      rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hkm : k < m
      · simp [hkm, lo', hk]
      · have hlo : lo'.getLsbD k = false := by
          simp only [lo', BitVec.getLsbD_setWidth, hk]
          change lo.toNat.testBit k = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hlo_b : lo'[k] = false := by simpa [lo', hk] using hlo
        simp [hkm, hi', show k - m < n + m by omega, hk, hlo_b]
    have hdisj : (hi' <<< m) &&& lo' = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      have hz : (0 : BitVec (n + m)).getLsbD k = false := BitVec.getLsbD_zero
      rw [hz]
      by_cases hkm : k < m
      · simp [hkm]
      · have hlo : lo'.getLsbD k = false := by
          simp only [lo', BitVec.getLsbD_setWidth, hk]
          change lo.toNat.testBit k = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlo]
    have hadd := BitVec.add_eq_or_of_and_eq_zero (x := hi' <<< m) (y := lo') hdisj
    have hhi_val : hi'.toNat = hi.toNat := by
      dsimp [hi']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hlo_val : lo'.toNat = lo.toNat := by
      dsimp [lo']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [hor, ← hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hhi_val, hlo_val]
    have hmul_lt : hi.toNat * 2 ^ m < 2 ^ (n + m) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hi.isLt (Nat.two_pow_pos m)
    have hsum_lt : hi.toNat * 2 ^ m + lo.toNat < 2 ^ (n + m) := by
      have hhi_le : hi.toNat + 1 ≤ 2 ^ n := hi.isLt
      have h1 : (hi.toNat + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hhi_le
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
      have hlo_lt := lo.isLt
      omega
    rw [Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hsum_lt]
  have h1 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : a + 3#64 + 1#64 = a + 4#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : a + 5#64 + 1#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  unfold readValue
  simp only [readValue, h1, h2, h3, h4, h5, h6, toNat_append, Nat.reduceMul]
  simp only [u64At, readLE]
  simp only [Nat.add_zero] at hb0
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [BitVec.add_zero]
  rw [show (2 ^ 8 : Nat) = 256 from rfl]
  omega

private theorem u64At_write64 (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (write64 mem (addr a) v) a = v.toNat := by
  unfold Fits at hfit
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      addr a + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at ht
    omega
  have hb : ∀ i : Nat, i < 8 →
      (byteAt (write64 mem (addr a) v) (a + i)).toNat = (v.toNat / 256 ^ i) % 256 := by
    intro i hi
    unfold byteAt
    have heq : addr (a + i) = addr a + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64)]
    rw [heq]
    unfold write64
    have hne_i : ∀ j : Nat, j < 8 → j ≠ i → addr a + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 j :=
      fun j hj hji => hne i j hi hj hji.symm
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb']
    · simp only [hne_i 0 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), hne_i 4 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), hne_i 4 (by omega) (by omega), hne_i 5 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), hne_i 4 (by omega) (by omega), hne_i 5 (by omega) (by omega), hne_i 6 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  have hv := v.isLt
  unfold u64At
  simp only [readLE, h0, h1, h2, h3, h4, h5, h6, h7]
  let q := fun k => v.toNat / 256 ^ k
  have hstep : ∀ k, q k % 256 + 256 * q (k + 1) = q k := fun k => by
    dsimp [q]
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ 256
  have h8 : q 8 = 0 := Nat.div_eq_of_lt hv
  have hd7 : q 7 % 256 + 256 * 0 = q 7 := by simpa [h8] using hstep 7
  have hq0 : q 0 = v.toNat := by dsimp [q]; simp
  change q 0 % 256 + 256 * (q 1 % 256 + 256 * (q 2 % 256 + 256 * (q 3 % 256 +
    256 * (q 4 % 256 + 256 * (q 5 % 256 + 256 * (q 6 % 256 + 256 * (q 7 % 256 + 256 * 0))))))) = v.toNat
  rw [hd7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0, hq0]

private theorem ordinary_mmio (s : SailMachine) (a : Addr) (n : Nat)
    (htif : s.regs.get? .htif_tohost_base = some none) (place : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have hlo := place.1
  have b1 : BitVec.toNat plat_clint_base = 33554432 := rfl
  have s1 : BitVec.toNat plat_clint_size = 786432 := rfl
  have b2 : BitVec.toNat plat_sig_base = 201326592 := rfl
  have s2 : BitVec.toNat plat_sig_size = 32 := rfl
  have hcl : (((33554432 : Int) ≤b (BitVec.toNat a : Int)) &&
      ((BitVec.toNat a : Int) + (n : Int) ≤b (34340864 : Int))) = false := by
    have ha : ((BitVec.toNat a : Int) + (n : Int) ≤b (34340864 : Int)) = false := by
      change decide ((BitVec.toNat a : Int) + (n : Int) ≤ (34340864 : Int)) = false
      rw [decide_eq_false_iff_not]; omega
    simp [ha]
  have hsig : (((201326592 : Int) ≤b (BitVec.toNat a : Int)) &&
      ((BitVec.toNat a : Int) + (n : Int) ≤b (201326624 : Int))) = false := by
    have ha : ((BitVec.toNat a : Int) + (n : Int) ≤b (201326624 : Int)) = false := by
      change decide ((BitVec.toNat a : Int) + (n : Int) ≤ (201326624 : Int)) = false
      rw [decide_eq_false_iff_not]; omega
    simp [ha]
  constructor <;>
  · simp [within_mmio_readable, within_mmio_writable, within_clint, within_sig,
      within_htif_readable, within_htif_writable, get_config_rvfi, plat_have_clint,
      plat_have_sig, Functions.not, run_orM,
      run_readReg s .htif_tohost_base none htif, Sail.BitVec.toNatInt, b1, s1, b2, s2, hcl, hsig]

private theorem pma_ram (s : SailMachine) (a : Addr) (n : Nat) (hn : n ≤ 8)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s) (place : RAMWindow a n)
    (aligned : a.toNat % n = 0)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have lower := place.1
  have upper := place.2
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64) ≤ a := by simpa [BitVec.le_def] using lower
  have endLe : (0x80000000#64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]; change 0x80000000 ≤ a.toNat + n; omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x80000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]; omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  have matched : matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
    simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
      zero_extend, Sail.BitVec.zeroExtend, to_bits, scalarRAMRegion, widthBits, region]
  have hal : is_aligned_paddr (.Physaddr a) n = true := by
    simp [is_aligned_paddr, Sail.BitVec.toNatInt, ← Int.ofNat_tmod, aligned]
  have lookup := board.pma
  have hxlen : ((n : Int) ≤b Functions.xlen_bytes) = true := by
    change decide ((n : Int) ≤ 8) = true
    exact decide_eq_true (by omega)
  have hrd : scalarRAMRegion.attributes.readable = true := rfl
  have hwr : scalarRAMRegion.attributes.writable = true := rfl
  have hex : scalarRAMRegion.attributes.executable = true := rfl
  rcases scalar with rfl | rfl | rfl <;>
    simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, matched, override_PMA, hrd, hwr, hex, Functions.not,
      PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check, is_mag_applicable_access, hal]

private theorem pmp_off (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (board : ScalarBoard s) :
    (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s := by
  have cfg := board.pmpConfig
  have adrs := board.pmpAddresses
  have cfgRead := run_readReg s .pmpcfg_n _ cfg
  have adrRead := run_readReg s .pmpaddr_n _ adrs
  have addrZero : ∀ i : Nat, i < 64 → pmpReadAddrReg i s = .ok 0 s := fun i hi => by
    simp only [EStateM.run] at cfgRead adrRead
    simp [pmpReadAddrReg, bind, EStateM.bind, pure, EStateM.pure, cfgRead, adrRead,
      sys_pmp_grain, GetElem?.getElem!, decidableGetElem?, hi]
    rfl
  have pmpOff : ∀ (n0 a0 prev : BitVec 64),
      pmpMatchAddr (.Physaddr a) n0 0#8 a0 prev = pure .PMP_NoMatch := fun _ _ _ => rfl
  have getRep : ∀ i : Fin 64, (Vector.replicate 64 (0#8)).get i = 0#8 := fun i =>
    Vector.getElem_replicate i.isLt
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn', IntRange.forIn'.loop,
    Membership.mem, cfgRead, addrZero, pmpOff, getRep, GetElem?.getElem!,
    GetElem?.getElem?, decidableGetElem?, GetElem.getElem, show (Privilege.Machine == .Machine) = true from rfl]

private theorem translate_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0 := rfl
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, hMprv, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem readBytes_ram (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (agree : RAMAgrees s mem canRead)
    (a : Addr) (n : Nat) (hfit : a.toNat + n ≤ 2 ^ 64)
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s = .ok (readValue mem a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : canRead a 1 = true := by simpa using hperm 0 (by omega)
    have hlookup := agree a h0
    change s.mem[a.toNat]? = some (mem a) at hlookup
    have hbyte : (PreSail.readByte (ue := exception) a.toNat).run s = .ok (mem a) s := by
      simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
        getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hlookup]
    change PreSail.readByte _ s = _ at hbyte
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, hbyte, pure, EStateM.pure, readValue]
    | succ n =>
      have hsucc : (a + 1#64).toNat = a.toNat + 1 := by
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + 1 < 2 ^ 64)]
      have hperm' : ∀ i : Nat, i < n + 1 → canRead (a + 1#64 + BitVec.ofNat 64 i) 1 = true := by
        intro i hi
        have hadd : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.add_mod]; omega
        rw [hadd]
        exact hperm (i + 1) (by omega)
      have rest := ih (a + 1#64) (by omega) hperm'
      rw [hsucc] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, hbyte, rest]; rfl
      · omega

private theorem read_ram_plain (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (agree : RAMAgrees s mem canRead)
    (rk : read_kind) (hrk : rk = .Read_plain ∨ rk = .Read_ifetch)
    (a : Addr) (n : Nat) (hfit : a.toNat + n ≤ 2 ^ 64)
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (Functions.read_ram rk (.Physaddr a) n false).run s =
      .ok (readValue mem a n, default_meta) s := by
  have hr := readBytes_ram mem s canRead agree a n hfit hperm
  simp only [EStateM.run] at hr
  rcases hrk with rfl | rfl <;>
    simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hr, default_meta]

private theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a; exact BitVec.add_zero a

private theorem mem_read_ram (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (board : ScalarBoard s) (agree : RAMAgrees s mem canRead)
    (a : Addr) (n : Nat) (hpos : 0 < n) (hn : n ≤ 8) (access : MemoryAccessType mem_payload)
    (place : RAMWindow a n) (aligned : a.toNat % n = 0)
    (scalar : access = .Load .Data ∨ access = .InstructionFetch ())
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue mem a n)) s := by
  have hpma := pma_ram s a n hn access board place aligned (by rcases scalar with rfl | rfl <;> simp)
  have hpmp := pmp_off s a n access board
  have hord := (ordinary_mmio s a n board.htif place).1
  have hrd_plain := read_ram_plain mem s canRead agree .Read_plain (Or.inl rfl) a n (by have := place.2; omega) hperm
  have hrd_fetch := read_ram_plain mem s canRead agree .Read_ifetch (Or.inr rfl) a n (by have := place.2; omega) hperm
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0 := rfl
  simp only [EStateM.run] at hpma hpmp hord hrd_plain hrd_fetch
  have hchk : (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue mem a n, ())) s := by
    simp [checked_mem_read, check_pma_with_pmp_priority, SailME.run, PreSailME.run, ExceptT.run,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind,
      EStateM.bind, pure, EStateM.pure, hpma, hpmp, hord, hrd_plain, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert,
      LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  simp only [EStateM.run] at hchk
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hPriv, hMprv, hchk]

private theorem fetch_bytes_ram (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (board : ScalarBoard s) (agree : RAMAgrees s mem canRead)
    (start a : Addr) (n : Nat) (hpos : 0 < n) (hn : n ≤ 8) (place : RAMWindow a n) (aligned : a.toNat % n = 0)
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue mem a n)) s := by
  have hadr := translate_bare s a (.InstructionFetch ()) board (Or.inr (Or.inr rfl))
  have hrd := mem_read_ram mem s canRead board agree a n hpos hn (.InstructionFetch ()) place aligned (Or.inr rfl) hperm
  simp only [EStateM.run] at hadr hrd
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, hadr, hrd]

/-! ## Fetch & decode for `lantern_saturating_sub` -/

private theorem xlen_eq_64 : (Functions.xlen == 64) = true := rfl
private theorem xlen_eq_32 : (Functions.xlen == 32) = false := rfl
private theorem dec_reg (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl
private theorem dec_zreg : zreg = .Regidx 0#5 := rfl
private theorem dec_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem dec_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem dec_0x6114 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x6114#16).run s = .ok i0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_andM, xlen_eq_64,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca s hm, ite_false, ite_true]
  rfl

private theorem dec_0x6198 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x6198#16).run s = .ok i1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_andM, xlen_eq_64,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca s hm, ite_false, ite_true]
  rfl

private theorem dec_0x4781 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x4781#16).run s = .ok i2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_andM, dec_reg, xlen_eq_64, xlen_eq_32,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca s hm, ite_false, ite_true]
  rfl

private theorem dec_0x00d77463 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00d77463#32).run s = .ok i3 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, dec_reg,
    xlen_eq_64, xlen_eq_32, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_bop_backwards, run_pause, run_zicfilp s hp hs, ite_false, ite_true]
  rfl

private theorem dec_0x40e687b3 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x40e687b3#32).run s = .ok i4 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, dec_reg,
    Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_pause, run_zicfilp s hp hs, ite_false, ite_true]
  rfl

private theorem dec_0xe21c (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0xe21c#16).run s = .ok i5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_andM, xlen_eq_64,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca s hm, ite_false, ite_true]
  rfl

private theorem dec_0x4501 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x4501#16).run s = .ok i6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_andM, dec_reg, xlen_eq_64, xlen_eq_32,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca s hm, ite_false, ite_true]
  rfl

private theorem dec_0x8082 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x8082#16).run s = .ok i7 s := by
  have hnz : (BitVec.extractLsb' 12 (12 - 12 + 1) 32898#16 +++ BitVec.extractLsb' 3 (4 - 3 + 1) 32898#16 +++
      BitVec.extractLsb' 5 (5 - 5 + 1) 32898#16 +++ BitVec.extractLsb' 2 (2 - 2 + 1) 32898#16 +++
      BitVec.extractLsb' 6 (6 - 6 + 1) 32898#16 != 0#6) = false := rfl
  have hreg_nz : (BitVec.extractLsb' 0 (4 - 0 + 1) (BitVec.extractLsb' 7 (11 - 7 + 1) 32898#16) != 0#5) = true := rfl
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_andM, dec_reg, dec_zreg,
    dec_reg_bne, xlen_eq_64, xlen_eq_32, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca s hm,
    hnz, hreg_nz, ite_false, ite_true]
  rfl

/-! ## Instruction execution on `SailMachine` (`stepScalar`) -/

private def putByte (s : SailMachine) (a : Nat) (v : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert a v }

private def putByteList (s : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

private theorem putByteList_regs (s : SailMachine) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

private def storeBytes (a : Addr) (v : BitVec 64) : List (Nat × BitVec 8) :=
  [ (a.toNat + 0, v.extractLsb' 0 8),
    (a.toNat + 1, v.extractLsb' 8 8),
    (a.toNat + 2, v.extractLsb' 16 8),
    (a.toNat + 3, v.extractLsb' 24 8),
    (a.toNat + 4, v.extractLsb' 32 8),
    (a.toNat + 5, v.extractLsb' 40 8),
    (a.toNat + 6, v.extractLsb' 48 8),
    (a.toNat + 7, v.extractLsb' 56 8) ]

private theorem write_ram_plain (s : SailMachine) (a : Addr) (v : BitVec 64) :
    (Functions.write_ram .Write_plain (.Physaddr a) 8 v ()).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have hw : (PreSail.writeBytes (ue := exception) (n := 8) a.toNat (v : BitVec 64)).run s =
      .ok true (putByteList s (storeBytes a v)) := by
    have hs : putByteList s (storeBytes a v) =
        putByte (putByte (putByte (putByte (putByte (putByte (putByte (putByte s
          (a.toNat + 0) (v.extractLsb' 0 8))
          (a.toNat + 1) (v.extractLsb' 8 8))
          (a.toNat + 2) (v.extractLsb' 16 8))
          (a.toNat + 3) (v.extractLsb' 24 8))
          (a.toNat + 4) (v.extractLsb' 32 8))
          (a.toNat + 5) (v.extractLsb' 40 8))
          (a.toNat + 6) (v.extractLsb' 48 8))
          (a.toNat + 7) (v.extractLsb' 56 8) := rfl
    rw [hs]
    rfl
  simp only [EStateM.run] at hw
  simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hw]

private theorem putByteList_mem_agrees (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (agree : RAMAgrees s mem canRead)
    (a : Addr) (v : BitVec 64) (hfit : a.toNat + 8 ≤ 2 ^ 64) :
    RAMAgrees (putByteList s (storeBytes a v)) (write64 mem a v) canRead := by
  have hstep : ∀ (bytes : List (Nat × BitVec 8)) (m0 : SailMachine) (mem0 : Lantern.Reference.Memory),
      RAMAgrees m0 mem0 canRead →
      (∀ p ∈ bytes, p.1 < 2 ^ 64) →
      RAMAgrees (putByteList m0 bytes)
        (bytes.foldl (fun mm (q, b) => fun x => if x = BitVec.ofNat 64 q then b else mm x) mem0)
        canRead := by
    intro bytes m0 mem0 hag hlt
    induction bytes generalizing m0 mem0 with
    | nil => exact hag
    | cons p rest ih =>
      rcases p with ⟨q, b⟩
      have hq : q < 2 ^ 64 := hlt (q, b) List.mem_cons_self
      have hag1 : RAMAgrees (putByte m0 q b) (fun x => if x = BitVec.ofNat 64 q then b else mem0 x) canRead := by
        intro r hr
        by_cases heq : r = BitVec.ofNat 64 q
        · subst heq
          simp [putByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
        · have hne : r.toNat ≠ q := by
            intro hnat; apply heq; apply BitVec.eq_of_toNat_eq; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
          simpa [putByte, Std.ExtHashMap.getElem?_insert, hne.symm, heq] using hag r hr
      exact ih _ _ hag1 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
  have hlt : ∀ p ∈ storeBytes a v, p.1 < 2 ^ 64 := by
    intro p hp
    simp only [storeBytes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  have hfold := hstep (storeBytes a v) s mem agree hlt
  have hmem_eq :
      ((storeBytes a v).foldl (fun mm (q, b) => fun x => if x = BitVec.ofNat 64 q then b else mm x) mem) =
        write64 mem a v := by
    funext x
    have ha : ∀ i : Nat, i < 8 → BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := fun i hi => by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64)]
    dsimp only [storeBytes, List.foldl]
    simp only [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
      ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
    unfold write64
    by_cases h7 : x = a + 7#64 <;>
    by_cases h6 : x = a + 6#64 <;>
    by_cases h5 : x = a + 5#64 <;>
    by_cases h4 : x = a + 4#64 <;>
    by_cases h3 : x = a + 3#64 <;>
    by_cases h2 : x = a + 2#64 <;>
    by_cases h1 : x = a + 1#64 <;>
    by_cases h0 : x = a + 0#64 <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hmem_eq] at hfold
  exact hfold

private theorem pageMask_toNat (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem split_page_8 (s : SailMachine) (a : Addr) (aligned : a.toNat % 8 = 0) :
    (split_on_page_boundary a 8).run s = .ok (8, 0) s := by
  have unshift : a + BitVec.ofNat 64 8 - 1 = a + BitVec.ofNat 64 7 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have bound := a.isLt
  have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have lower : (a.toNat % 4096) % 8 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 4096)]
      exact aligned
    omega
  have sameWidth : Sail.BitVec.addInt a (↑(8 : Nat)) = a + BitVec.ofNat 64 8 := by simp [Sail.BitVec.addInt]
  have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
  unfold split_on_page_boundary Functions.pagesize_bits
  rw [sameWidth, minusOne]
  let pageMask := Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))
  have expectedMask : pageMask = 0xfffffffffffff000#64 := rfl
  have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64)) = true :=
    beq_iff_eq.mpr page
  change (if (a &&& pageMask) == ((a + BitVec.ofNat 64 8 - 1) &&& pageMask)
    then pure (8, 0) else _ : SailM (Int × Int)).run s = _
  rw [expectedMask, inPage]
  rfl

private theorem same_bare : (SATPMode.Bare != .Bare) = false := rfl
private theorem eq_bare : (SATPMode.Bare == .Bare) = true := rfl

private theorem transformDataAddr_bare (s : SailMachine) (a : Addr) (board : ScalarBoard s)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hSec := board.security
  have hMprv : _get_Mstatus_MPRV 0#64 = 0 := rfl
  have lg0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have lg1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have lg2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have sg0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have sg1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have sg2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simp [transform_effective_address, andM, orM, toBool,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe,
      MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl,
      hStatus, hMprv, hPriv, get_pmlen, is_pmm_applicable, get_pmm, hSec, _get_Seccfg_PMM,
      pmm_mode_backwards, pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend, lg0, lg1, lg2, sg0, sg1, sg2]

private theorem exec_LOAD_8 (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead) (base dst : Reg)
    (place : RAMWindow (s.reg base) 8) (aligned : (s.reg base).toNat % 8 = 0)
    (hperm : ∀ i : Nat, i < 8 → canRead (s.reg base + BitVec.ofNat 64 i) 1 = true) :
    (execute_LOAD 0#12 (.Regidx base) (.Regidx dst) false 8).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (readValue mem (s.reg base) 8)) := by
  let a := s.reg base
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0 := rfl
  have hadr0 := run_readGpr m s regs base
  have htr := transformDataAddr_bare m a board (.Load .Data) (Or.inl rfl)
  have hta := translate_bare m a (.Load .Data) board (Or.inl rfl)
  have hrd := mem_read_ram mem m canRead board agree a 8 (by decide) (by decide) (.Load .Data) place aligned (Or.inl rfl) hperm
  have hpage := split_page_8 m a aligned
  have hal : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq]
    rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, aligned]
    rfl
  have hvma : (vmem_read (.Regidx base) 0#64 8 (.Load .Data) false false false).run m =
      .ok (.Ok (readValue mem a 8)) m := by
    simp only [EStateM.run] at hadr0 htr hta hrd hpage
    have hm1 : a + 0#64 = a := BitVec.add_zero a
    dsimp only [a] at hadr0 htr hta hrd hpage hal hm1
    simp [vmem_read, get_transformed_data_addr, ext_data_get_addr, vmem_read_addr,
      translate_and_read_value, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, Sail.BitVec.extractLsb, Functor.map,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      effectivePrivilege, translationMode, Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      hadr0, htr, hta, hrd, hpage, hal, hStatus, hMprv, hPriv,
      sys_misaligned_order_decreasing, bits_of_virtaddr]
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', a]
  have hwr := run_writeGpr m dst (readValue mem a 8)
  simp only [EStateM.run] at hvma hwr
  unfold execute_LOAD
  simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert,
    show (8 : Int) ≤ Functions.xlen_bytes from by decide,
    sign_extend, Sail.BitVec.signExtend, extend_value, hvma, hwr, RETIRE_SUCCESS, a]

private theorem exec_STORE_8 (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead) (base src : Reg)
    (place : RAMWindow (s.reg base) 8) (aligned : (s.reg base).toNat % 8 = 0) :
    let m' := putByteList m (storeBytes (s.reg base) (s.reg src))
    (execute_STORE 0#12 (.Regidx src) (.Regidx base) 8).run m =
      .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees m' (write64 mem (s.reg base) (s.reg src)) canRead := by
  let a := s.reg base
  let v := s.reg src
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0 := rfl
  have hadr0 := run_readGpr m s regs base
  have hsrc := run_readGpr m s regs src
  have htr := transformDataAddr_bare m a board (.Store .Data) (Or.inr rfl)
  have hta := translate_bare m a (.Store .Data) board (Or.inr (Or.inl rfl))
  have hpma := pma_ram m a 8 (by decide) (.Store .Data) board place aligned (Or.inr (Or.inl rfl))
  have hpmp := pmp_off m a 8 (.Store .Data) board
  have hord := (ordinary_mmio m a 8 board.htif place).2
  have hpage := split_page_8 m a aligned
  have hal : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq]
    rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, aligned]
    rfl
  have hwram := write_ram_plain m a v
  have hm1 : a + (0#12 : BitVec 12).signExtend 64 = a := by simp
  have hwea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m = .ok (.Ok ()) m := by
    simp only [EStateM.run] at hpma hpmp
    simp [mem_write_ea, check_pma_with_pmp_priority, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      hpma, hpmp, Functions.split_misaligned, Functions.bits_of_physaddr,
      Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
      untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert, write_ram_ea,
      addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      hStatus, hMprv, hPriv]
  have hwval : (mem_write_value (.Physaddr a) 8 v (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run] at hpma hpmp hord hwram
    simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, checked_mem_write,
      check_pma_with_pmp_priority,
      default_meta, effectivePrivilege, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      hStatus, hMprv, hPriv, hpma, hpmp, hord, hwram, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
      addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      Sail.BitVec.extractLsb, BitVec.extractLsb]
  refine ⟨?_, putByteList_regs m (storeBytes a v), putByteList_mem_agrees mem m canRead agree a v (by have := place.2; dsimp [a, RAMWindow] at *; omega)⟩
  simp only [EStateM.run] at hadr0 hsrc htr hta hpage hwea hwval
  unfold execute_STORE
  dsimp only [a, v] at hadr0 hsrc htr hta hpage hal hm1 hwea hwval
  simp [SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure, PreSail.sail_assert, LeanRV64D.sail_assert,
    show (8 : Int) ≤ Functions.xlen_bytes from by decide,
    is_store_conditional,
    sign_extend, Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr,
    vmem_write, vmem_write_addr, hadr0, hsrc, hpage, hal, hwea, hwval,
    RETIRE_SUCCESS, effectivePrivilege, translationMode, Functions.not,
    PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
    hStatus, hMprv, hPriv, show (Privilege.Machine == .Machine) = true from rfl, htr, hta,
    bits_of_virtaddr, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem exec_C_LI (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (d : Reg) :
    (retireScalar 2 (.Make_instruction_C (.C_LI (0#6, .Regidx d)))).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + 2#64)) d 0#64) (s.pc + 2#64)) := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := h.setNextPC _
  have hr0 := run_readGpr next s hregs 0#5
  have h0 : s.reg 0#5 = 0#64 := rfl
  have hwr := run_writeGpr next d 0#64
  have hexp : (executeSupported (.Make_instruction_C (.C_LI (0#6, .Regidx d)))).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx d, .ADDI)))) next := rfl
  have hbase : (executeSupported (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx d, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next d 0#64) := by
    change (execute_ITYPE 0#12 (.Regidx 0#5) (.Regidx d) .ADDI).run next = _
    unfold execute_ITYPE
    simp only [EStateM.run] at hr0 hwr
    simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, sign_extend, Sail.BitVec.signExtend,
      hr0, h0, hwr, RETIRE_SUCCESS]
  have htarget : (writeGpr next d 0#64).regs.get? .nextPC = some (s.pc + 2#64) := by
    by_cases hd : d = 0#5
    · unfold writeGpr; dsimp only [next]; unfold setNextPC; simp [hd]
    · unfold writeGpr; dsimp only [next]; unfold setNextPC
      simp [hd, Std.ExtDHashMap.get?_insert, gpr_ne_nextPC d]
  dsimp only [next] at hexp hbase htarget
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
    hexp, hbase, run_pure, run_tick_pc _ _ htarget]

private theorem regs_insert_idem (m : Std.ExtDHashMap Register RegisterType) (k : Register)
    (v1 v2 : RegisterType k) : (m.insert k v1).insert k v2 = m.insert k v2 := by
  apply Std.ExtDHashMap.ext_get?
  intro q
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> rfl

private theorem exec_SUB (m : SailMachine) (s : CPU) (h : RegistersAgree m s) :
    (retireScalar 4 i4).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + 4#64)) 15#5 (s.reg 13#5 - s.reg 14#5)) (s.pc + 4#64)) := by
  let next := setNextPC m (s.pc + 4#64)
  have hregs : RegistersAgree next s := h.setNextPC _
  have hr1 := run_readGpr next s hregs 13#5
  have hr2 := run_readGpr next s hregs 14#5
  have hwr := run_writeGpr next 15#5 (s.reg 13#5 - s.reg 14#5)
  have hex : (executeSupported i4).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 13#5 - s.reg 14#5)) := by
    change (execute_RTYPE (.Regidx 14#5) (.Regidx 13#5) (.Regidx 15#5) .SUB).run next = _
    unfold execute_RTYPE
    simp only [EStateM.run] at hr1 hr2 hwr
    simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hr1, hr2, hwr, RETIRE_SUCCESS]
  have htarget : (writeGpr next 15#5 (s.reg 13#5 - s.reg 14#5)).regs.get? .nextPC = some (s.pc + 4#64) := by
    unfold writeGpr; dsimp only [next]; unfold setNextPC
    simp [Std.ExtDHashMap.get?_insert, gpr_ne_nextPC 15#5]
  dsimp only [next] at hex htarget
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
    hex, run_pure, run_tick_pc _ _ htarget]

private theorem exec_BGEU (m : SailMachine) (s : CPU) (board : ScalarBoard m) (h : RegistersAgree m s)
    (hal : Sail.BitVec.access (s.pc + 8#64) 0 = 0#1) :
    let target := if s.reg 14#5 ≥ s.reg 13#5 then s.pc + 8#64 else s.pc + 4#64
    (retireScalar 4 i3).run m = .ok true (setPC (setNextPC m target) target) := by
  let next := setNextPC m (s.pc + 4#64)
  have hregs : RegistersAgree next s := h.setNextPC _
  have hmisa : next.regs.get? .misa = some 0x800000000014112d :=
    (sys_setNextPC m _ .misa rfl).trans board.misa
  have hzca := run_zca next hmisa
  have hpc := run_readReg next .PC s.pc hregs.pc
  have hr1 := run_readGpr next s hregs 13#5
  have hr2 := run_readGpr next s hregs 14#5
  have hse : (8#13 : BitVec 13).signExtend 64 = 8#64 := rfl
  have hne0 : (Sail.BitVec.access (s.pc + 8#64) 0 != 0#1) = false := by simp [hal]
  have hzca_run : (currentlyEnabled .Ext_Zca).run next = .ok true next := hzca
  simp only [EStateM.run] at hzca_run
  have hjmp : (jump_to (s.pc + 8#64)).run next = .ok (.Retire_Success ()) (setNextPC next (s.pc + 8#64)) := by
    cases hb : bit_to_bool (Sail.BitVec.access (s.pc + 8#64) 1) <;>
    simp [jump_to, ext_control_check_pc, hal, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure,
      EStateM.pure, andM, toBool, PreSail.sail_assert, LeanRV64D.sail_assert, hzca_run,
      Functions.not, hb, set_next_pc, LeanRV64D.writeReg, PreSail.writeReg,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, redirect_callback,
      setNextPC, RETIRE_SUCCESS]
  have hsn : setNextPC next (s.pc + 8#64) = setNextPC m (s.pc + 8#64) := by
    unfold setNextPC
    dsimp only [next]; unfold setNextPC
    rw [regs_insert_idem]
  rw [hsn] at hjmp
  have hex : (executeSupported i3).run next =
      .ok (.Retire_Success ()) (setNextPC m (if s.reg 14#5 ≥ s.reg 13#5 then s.pc + 8#64 else s.pc + 4#64)) := by
    change (execute_BTYPE 8#13 (.Regidx 13#5) (.Regidx 14#5) .BGEU).run next = _
    unfold execute_BTYPE
    simp only [EStateM.run] at hpc hr1 hr2 hjmp
    by_cases hge : (s.reg 13#5).toNat ≤ (s.reg 14#5).toNat
    · have hge_bv : s.reg 14#5 ≥ s.reg 13#5 := BitVec.le_def.mpr hge
      have hble : ((s.reg 13#5).toNat ≤b (s.reg 14#5).toNat) = true := Nat.ble_eq.mpr hge
      simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hr1, hr2, hpc, zopz0zKzJ_u,
        Sail.BitVec.toNatInt, sign_extend, Sail.BitVec.signExtend, hse, hble, hjmp, hge_bv]
    · have hge_bv : ¬(s.reg 14#5 ≥ s.reg 13#5) := fun h => hge (BitVec.le_def.mp h)
      have hble : ((s.reg 13#5).toNat ≤b (s.reg 14#5).toNat) = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hge)
      simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hr1, hr2,
        zopz0zKzJ_u, Sail.BitVec.toNatInt, hble, hge_bv, RETIRE_SUCCESS]; rfl
  have htarget : (setNextPC m (if s.reg 14#5 ≥ s.reg 13#5 then s.pc + 8#64 else s.pc + 4#64)).regs.get? .nextPC =
      some (if s.reg 14#5 ≥ s.reg 13#5 then s.pc + 8#64 else s.pc + 4#64) := by
    unfold setNextPC; simp
  dsimp only [next] at hex
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
    hex, run_pure, run_tick_pc _ _ htarget]

private theorem exec_C_JR (m : SailMachine) (s : CPU) (board : ScalarBoard m) (h : RegistersAgree m s)
    (hal : (s.reg 1#5).toNat % 2 = 0) :
    (retireScalar 2 i7).run m = .ok true (setPC (setNextPC m (s.reg 1#5)) (s.reg 1#5)) := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := h.setNextPC _
  have hmisa : next.regs.get? .misa = some 0x800000000014112d :=
    (sys_setNextPC m _ .misa rfl).trans board.misa
  have hpriv : next.regs.get? .cur_privilege = some .Machine :=
    (sys_setNextPC m _ .cur_privilege rfl).trans board.privilege
  have hsec : next.regs.get? .mseccfg = some 0 :=
    (sys_setNextPC m _ .mseccfg rfl).trans board.security
  have hcf := run_zicfilp next hpriv hsec
  have hr1 := run_readGpr next s hregs 1#5
  have hlink : next.regs.get? .nextPC = some (s.pc + 2#64) := by
    dsimp only [next]; unfold setNextPC; simp
  have hse0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hupd : Sail.BitVec.update (s.reg 1#5) 0 0#1 = s.reg 1#5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hj]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hal]
    · have ht : Nat.testBit 18446744073709551614 j = true :=
        (by decide : ∀ k : Fin 64, k.1 > 0 → Nat.testBit 18446744073709551614 k.1 = true) ⟨j, hj⟩ hpos
      simp [BitVec.getElem_eq_testBit_toNat, ht]
  have hal0 : Sail.BitVec.access (s.reg 1#5) 0 = 0#1 := by
    change BitVec.ofBool ((s.reg 1#5).getLsbD 0) = 0#1
    simp [BitVec.getLsbD, hal]
  have hzca_run := run_zca next hmisa
  simp only [EStateM.run] at hzca_run
  have hjmp : (jump_to (s.reg 1#5)).run next = .ok (.Retire_Success ()) (setNextPC next (s.reg 1#5)) := by
    cases hb : bit_to_bool (Sail.BitVec.access (s.reg 1#5) 1) <;>
    simp [jump_to, ext_control_check_pc, hal0, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure,
      EStateM.pure, andM, toBool, PreSail.sail_assert, LeanRV64D.sail_assert, hzca_run,
      Functions.not, hb, set_next_pc, LeanRV64D.writeReg, PreSail.writeReg,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, redirect_callback,
      setNextPC, RETIRE_SUCCESS]
  have hsn : setNextPC next (s.reg 1#5) = setNextPC m (s.reg 1#5) := by
    unfold setNextPC; dsimp only [next]; unfold setNextPC; rw [regs_insert_idem]
  rw [hsn] at hjmp
  have hexp : (executeSupported i7).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg)))) next := rfl
  have hbase : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg)))).run next =
      .ok (.Retire_Success ()) (setNextPC m (s.reg 1#5)) := by
    change (execute_JALR 0#12 (.Regidx 1#5) (.Regidx 0#5)).run next = _
    unfold execute_JALR
    have hrnpc := run_readReg next .nextPC (s.pc + 2#64) hlink
    have hwr0 := run_writeGpr (setNextPC m (s.reg 1#5)) 0#5 (s.pc + 2#64)
    simp only [EStateM.run] at hcf hr1 hrnpc hjmp hwr0
    simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, update_elp_state, hcf,
      get_next_pc, hrnpc, hr1, sign_extend, Sail.BitVec.signExtend, hse0, hupd, hjmp, hwr0, writeGpr]
  have htarget : (setNextPC m (s.reg 1#5)).regs.get? .nextPC = some (s.reg 1#5) := by
    unfold setNextPC; simp
  dsimp only [next] at hexp hbase
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
    hexp, hbase, run_pure, run_tick_pc _ _ htarget]

private theorem exec_C_LD (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead)
    (crs1 crd : BitVec 3) (rs1 rd : Reg)
    (h1 : creg2reg_idx (.Cregidx crs1) = .Regidx rs1)
    (h2 : creg2reg_idx (.Cregidx crd) = .Regidx rd)
    (place : RAMWindow (s.reg rs1) 8) (aligned : (s.reg rs1).toNat % 8 = 0)
    (hperm : ∀ i : Nat, i < 8 → canRead (s.reg rs1 + BitVec.ofNat 64 i) 1 = true) :
    (retireScalar 2 (.Make_instruction_C (.C_LD (0#5, .Cregidx crs1, .Cregidx crd)))).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + 2#64)) rd (readValue mem (s.reg rs1) 8)) (s.pc + 2#64)) := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := regs.setNextPC _
  have hboard : ScalarBoard next := board.of_system (sys_setNextPC m _)
  have hagree : RAMAgrees next mem canRead := by
    intro p hp; exact agree p hp
  have hload := exec_LOAD_8 mem next s canRead hboard hregs hagree rs1 rd place aligned hperm
  have hexp : (executeSupported (.Make_instruction_C (.C_LD (0#5, .Cregidx crs1, .Cregidx crd)))).run next =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx rs1, .Regidx rd, false, 8)))) next := by
    dsimp only [executeSupported, executeScalar]
    simp [h1, h2, zero_extend, Sail.BitVec.zeroExtend]
  have hbase : (executeSupported (.Make_instruction_L (.LOAD (0#12, .Regidx rs1, .Regidx rd, false, 8)))).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (readValue mem (s.reg rs1) 8)) := hload
  have htarget : (writeGpr next rd (readValue mem (s.reg rs1) 8)).regs.get? .nextPC = some (s.pc + 2#64) := by
    by_cases hrd : rd = 0#5
    · unfold writeGpr; dsimp only [next]; unfold setNextPC; simp [hrd]
    · unfold writeGpr; dsimp only [next]; unfold setNextPC
      simp [hrd, Std.ExtDHashMap.get?_insert, gpr_ne_nextPC rd]
  dsimp only [next] at hexp hbase htarget
  simp only [retireScalar, run_bind, run_get_arch_pc m s regs, run_set_next_pc,
    hexp, hbase, run_pure, run_tick_pc _ _ htarget]

private theorem exec_C_SD (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead)
    (crs1 crs2 : BitVec 3) (rs1 rs2 : Reg)
    (h1 : creg2reg_idx (.Cregidx crs1) = .Regidx rs1)
    (h2 : creg2reg_idx (.Cregidx crs2) = .Regidx rs2)
    (place : RAMWindow (s.reg rs1) 8) (aligned : (s.reg rs1).toNat % 8 = 0) :
    let next := setNextPC m (s.pc + 2#64)
    let m1 := putByteList next (storeBytes (s.reg rs1) (s.reg rs2))
    (retireScalar 2 (.Make_instruction_C (.C_SD (0#5, .Cregidx crs1, .Cregidx crs2)))).run m =
      .ok true (setPC m1 (s.pc + 2#64)) ∧
      m1.regs = next.regs ∧
      RAMAgrees m1 (write64 mem (s.reg rs1) (s.reg rs2)) canRead := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := regs.setNextPC _
  have hboard : ScalarBoard next := board.of_system (sys_setNextPC m _)
  have hagree : RAMAgrees next mem canRead := by intro p hp; exact agree p hp
  obtain ⟨hstore, hmregs, hmr⟩ := exec_STORE_8 mem next s canRead hboard hregs hagree rs1 rs2 place aligned
  have hexp : (executeSupported (.Make_instruction_C (.C_SD (0#5, .Cregidx crs1, .Cregidx crs2)))).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx rs2, .Regidx rs1, 8)))) next := by
    dsimp only [executeSupported, executeScalar]
    simp [h1, h2, zero_extend, Sail.BitVec.zeroExtend]
  have hbase : (executeSupported (.Make_instruction_S (.STORE (0#12, .Regidx rs2, .Regidx rs1, 8)))).run next =
      .ok (.Retire_Success ()) (putByteList next (storeBytes (s.reg rs1) (s.reg rs2))) := hstore
  have htarget : (putByteList next (storeBytes (s.reg rs1) (s.reg rs2))).regs.get? .nextPC =
      some (s.pc + 2#64) := by
    rw [hmregs]
    dsimp only [next]; unfold setNextPC; simp
  refine ⟨?_, hmregs, hmr⟩
  dsimp only [next] at hexp hbase htarget
  simp only [retireScalar, run_bind, run_get_arch_pc m s regs, run_set_next_pc,
    hexp, hbase, run_pure, run_tick_pc _ _ htarget]

/-! ## `stepScalar` driver & contract environment binding (`fixEnv`) -/

private def accessOf (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) => [⟨false, s.reg 10, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) => [⟨false, s.reg 11, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3)) => [⟨true, s.reg 12, 8⟩]
  | _ => []

private structure ImagePlaced (base : Addr) (mem : Lantern.Reference.Memory)
    (canRead canWrite : Addr → Nat → Bool) : Prop where
  window : RAMWindow base 20
  aligned : base.toNat % 4 = 0
  codeBytes : ∀ i : Nat, i < 20 →
    canRead (base + BitVec.ofNat 64 i) 1 = true ∧
    canWrite (base + BitVec.ofNat 64 i) 1 = false ∧
    mem (base + BitVec.ofNat 64 i) = linkedByte i
  ramBound : ∀ p : Addr, canRead p 1 = true → RAMWindow p 1

private inductive SailStep (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (m' : SailMachine) (s' : CPU) (ev : Event) : Prop where
  | mk (board : ScalarBoard m)
      (view : StateAgrees m s canRead)
      (inImage : Lantern.Reference.Within base.toNat 20 s.pc)
      (ast : instruction)
      (sailStep : stepScalar.run m = .ok (some ast) m')
      (board' : ScalarBoard m')
      (view' : StateAgrees m' s' canRead)
      (evEq : ev = ⟨s.pc, s.reg 2, accessOf s ast, none⟩)
      (permitted : ∀ a ∈ accessOf s ast,
        if a.write then
          ∀ i : Nat, i < a.bytes → canRead (a.address + BitVec.ofNat 64 i) 1 = true ∧
            canWrite (a.address + BitVec.ofNat 64 i) 1 = true
        else
          ∀ i : Nat, i < a.bytes → canRead (a.address + BitVec.ofNat 64 i) 1 = true)
      (memUnchanged : ∀ p : Addr,
        (∀ a ∈ accessOf s ast, a.write = true → ∀ i : Nat, i < a.bytes → p ≠ a.address + BitVec.ofNat 64 i) →
        s'.mem p = s.mem p) :
      SailStep base canRead canWrite m s m' s' ev

private inductive SailExec (base ra : Addr) (canRead canWrite : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | done {m s} : s.pc = ra → SailExec base ra canRead canWrite m s m s []
  | step {m s m1 s1 m' s' ev evs} :
      s.pc ≠ ra →
      SailStep base canRead canWrite m s m1 s1 ev →
      SailExec base ra canRead canWrite m1 s1 m' s' evs →
      SailExec base ra canRead canWrite m s m' s' (ev :: evs)

private def fixEnv (e : Env) : Prop :=
  e.textBytes = 20 ∧
  e.entryOffset = 0 ∧
  e.bound = 0 ∧
  ¬Lantern.Reference.Within e.base.toNat 20 (e.cpu.reg 1) ∧
  (e.view ↔ StateAgrees e.sail e.cpu e.canRead) ∧
  (e.board ↔ ScalarBoard e.sail) ∧
  (e.placed ↔ ImagePlaced e.base e.cpu.mem e.canRead e.canWrite) ∧
  (e.imageRead ↔ (∀ i : Nat, i < 20 → e.canRead (e.base + BitVec.ofNat 64 i) 1 = true)) ∧
  e.execRun = SailExec e.base (e.cpu.reg 1) e.canRead e.canWrite

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

private theorem fetch_at_aligned4 (base : Addr) (mem : Lantern.Reference.Memory)
    (canRead canWrite : Addr → Nat → Bool) (pl : ImagePlaced base mem canRead canWrite)
    (m : SailMachine) (board : ScalarBoard m) (agree : RAMAgrees m mem canRead)
    (pc : Addr) (off : Nat) (hoff : off % 4 = 0) (hoff_lt : off + 4 ≤ 20)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hregs : m.regs.get? .PC = some pc) :
    (fetch ()).run m =
      .ok (if isRVC (readValue mem pc 2) then .F_RVC (readValue mem pc 2) else .F_Base (readValue mem pc 4)) m := by
  have hwin := pl.window
  unfold RAMWindow at hwin
  have hbal := pl.aligned
  have hpc_nat : pc.toNat = base.toNat + off := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have heven : Sail.BitVec.access pc 0 = 0#1 := by
    change BitVec.ofBool (pc.getLsbD 0) = 0#1
    simp [BitVec.getLsbD, hpc_nat, show (base.toNat + off) % 2 = 0 by omega]
  have hbit1 : (Sail.BitVec.access pc 1 != 0#1) = false := by
    change (BitVec.ofBool (pc.getLsbD 1) != 0#1) = false
    have ht1 : pc.toNat.testBit 1 = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpc_nat]
      simp [show (base.toNat + off) / 2 % 2 = 0 by omega]
    simp [BitVec.getLsbD, ht1]
  have hal4 : is_aligned_vaddr (.Virtaddr pc) 4 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
      hpc_nat, show (base.toNat + off) % 4 = 0 by omega]
    rfl
  have hwin4 : RAMWindow pc 4 := ⟨by rw [hpc_nat]; omega, by rw [hpc_nat]; omega⟩
  have hperm4 : ∀ i : Nat, i < 4 → canRead (pc + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    have heq : pc + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
      rw [hpc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    rw [heq]
    exact (pl.codeBytes (off + i) (by omega)).1
  have hfb := fetch_bytes_ram mem m canRead board agree pc pc 4 (by decide) (by decide) hwin4 (by rw [hpc_nat]; omega) hperm4
  have hextr : Sail.BitVec.extractLsb (readValue mem pc 4) 15 0 = readValue mem pc 2 := by
    have hadd : pc + 1#64 + 1#64 = pc + 2#64 := by
      rw [BitVec.add_assoc]; rfl
    simp only [readValue, hadd, Sail.BitVec.extractLsb, BitVec.extractLsb]
    change ((readValue mem (pc + 2#64) 2 ++ mem (pc + 1#64)) ++ mem pc).extractLsb' 0 16 =
      mem (pc + 1#64) ++ mem pc
    rw [BitVec.append_assoc]
    exact BitVec.extractLsb'_append_eq_right
  have hzic := run_ziccif m
  have hpc_read := run_readReg m .PC pc hregs
  simp only [EStateM.run] at hfb hzic hpc_read
  cases hrvc : isRVC (readValue mem pc 2) <;>
    simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc,
      hpc_read, heven, hbit1, hzic, hal4, hfb, hextr, hrvc, Functions.not]

private theorem fetch_at_half2 (base : Addr) (mem : Lantern.Reference.Memory)
    (canRead canWrite : Addr → Nat → Bool) (pl : ImagePlaced base mem canRead canWrite)
    (m : SailMachine) (board : ScalarBoard m) (agree : RAMAgrees m mem canRead)
    (pc : Addr) (off : Nat) (hoff_mod : off % 4 = 2) (hoff_lt : off + 2 ≤ 20)
    (hlong : isRVC (readValue mem pc 2) = false → off + 4 ≤ 20)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hregs : m.regs.get? .PC = some pc) :
    (fetch ()).run m =
      .ok (if isRVC (readValue mem pc 2) then .F_RVC (readValue mem pc 2)
           else .F_Base (readValue mem (pc + 2#64) 2 ++ readValue mem pc 2)) m := by
  have hwin := pl.window
  unfold RAMWindow at hwin
  have hbal := pl.aligned
  have hpc_nat : pc.toNat = base.toNat + off := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have heven : Sail.BitVec.access pc 0 = 0#1 := by
    change BitVec.ofBool (pc.getLsbD 0) = 0#1
    simp [BitVec.getLsbD, hpc_nat, show (base.toNat + off) % 2 = 0 by omega]
  have hal4 : is_aligned_vaddr (.Virtaddr pc) 4 = false := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
      hpc_nat, show (base.toNat + off) % 4 = 2 by omega]
    rfl
  have hbit1 : (Sail.BitVec.access pc 1 != 0#1) = true := by
    change (BitVec.ofBool (pc.getLsbD 1) != 0#1) = true
    have ht1 : pc.toNat.testBit 1 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpc_nat]
      simp [show (base.toNat + off) / 2 % 2 = 1 by omega]
    simp [BitVec.getLsbD, ht1]
  have hwin2 : RAMWindow pc 2 := ⟨by rw [hpc_nat]; omega, by rw [hpc_nat]; omega⟩
  have hperm2 : ∀ i : Nat, i < 2 → canRead (pc + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    have heq : pc + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
      rw [hpc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    rw [heq]
    exact (pl.codeBytes (off + i) (by omega)).1
  have hfb_lo := fetch_bytes_ram mem m canRead board agree pc pc 2 (by decide) (by decide) hwin2 (by rw [hpc_nat]; omega) hperm2
  have hzca := run_zca m board.misa
  have hpc_read := run_readReg m .PC pc hregs
  simp only [EStateM.run] at hfb_lo hzca hpc_read
  cases hrvc : isRVC (readValue mem pc 2)
  · have hoff4 := hlong hrvc
    have hpc2_nat : (pc + 2#64).toNat = base.toNat + (off + 2) := by
      rw [hpc, BitVec.add_assoc]
      have h2 : BitVec.ofNat 64 off + 2#64 = BitVec.ofNat 64 (off + 2) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
      rw [h2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hwin_hi : RAMWindow (pc + 2#64) 2 :=
      ⟨by rw [hpc2_nat]; omega, by rw [hpc2_nat]; omega⟩
    have hperm_hi : ∀ i : Nat, i < 2 → canRead (pc + 2#64 + BitVec.ofNat 64 i) 1 = true := by
      intro i hi
      have heq : pc + 2#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + 2 + i) := by
        rw [hpc, BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 + i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : off + (2 + i) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : off + 2 + i < 2 ^ 64)]
        omega
      rw [heq]
      exact (pl.codeBytes (off + 2 + i) (by omega)).1
    have hfb_hi := fetch_bytes_ram mem m canRead board agree pc (pc + 2#64) 2 (by decide) (by decide)
      hwin_hi (by rw [hpc2_nat]; omega) hperm_hi
    have hadd2 : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
    simp only [EStateM.run] at hfb_hi
    simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc,
      hpc_read, heven, hbit1, hzca, hal4, hfb_lo, hrvc, hadd2, hfb_hi, Functions.not]
  · simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc,
      hpc_read, heven, hbit1, hzca, hal4, hfb_lo, hrvc, Functions.not]

/-! ## Soundness (`equal`), confidentiality (`publicTrace`), non-vacuity (`nonVacuity`) -/

private theorem accessOf_eq_of_reg {s1 s2 : CPU} (hreg : ∀ r, s1.reg r = s2.reg r) (ast : instruction) :
    accessOf s1 ast = accessOf s2 ast := by
  cases ast with
  | Make_instruction_C c =>
    cases c with
    | C_LD x => rcases x with ⟨imm, crs1, crd⟩; simp [accessOf, hreg]
    | C_SD x => rcases x with ⟨imm, crs1, crs2⟩; simp [accessOf, hreg]
    | _ => simp [accessOf]
  | _ => simp [accessOf]

private theorem exec_unique_gen {base ra : Addr} {cr cw : Addr → Nat → Bool}
    {m : SailMachine} {s1 s2 : CPU} {m1 m2 : SailMachine} {f1 f2 : CPU} {evs1 evs2 : List Event}
    (h1 : SailExec base ra cr cw m s1 m1 f1 evs1)
    (h2 : SailExec base ra cr cw m s2 m2 f2 evs2)
    (hpc : s1.pc = s2.pc) (hreg : ∀ r, s1.reg r = s2.reg r) (hmem : s1.mem = s2.mem) :
    m1 = m2 ∧ f1.pc = f2.pc ∧ (∀ r, f1.reg r = f2.reg r) ∧ f1.mem = f2.mem ∧ evs1 = evs2 := by
  induction h1 generalizing s2 m2 f2 evs2 with
  | done hpc1 =>
    cases h2 with
    | done _ => exact ⟨rfl, hpc, hreg, hmem, rfl⟩
    | step hne _ _ => rw [← hpc] at hne; exact absurd hpc1 hne
  | @step m s1 ma sa m1 f1 ev1 evs1 hne1 hs1 hrest1 ih =>
    cases h2 with
    | done hpc2 => rw [← hpc] at hpc2; exact absurd hpc2 hne1
    | @step _ s2 mb sb _ _ ev2 evs2 _ hs2 hrest2 =>
      rcases hs1 with ⟨_, _, _, ast1, hstep1, _, vw1', hev1, hperm1, hmem1⟩
      rcases hs2 with ⟨_, _, _, ast2, hstep2, _, vw2', hev2, hperm2, hmem2⟩
      have hast : ast1 = ast2 ∧ ma = mb := by
        rw [hstep1] at hstep2
        injection hstep2 with hopt hm
        exact ⟨Option.some.inj hopt, hm⟩
      rcases hast with ⟨hast_eq, rfl⟩
      have hev_eq : ev1 = ev2 := by
        rw [hev1, hev2, hpc, hreg 2, hast_eq, accessOf_eq_of_reg hreg ast2]
      have hpc_eq : sa.pc = sb.pc := by
        have h1' := vw1'.regs.pc; have h2' := vw2'.regs.pc
        rw [h1'] at h2'; exact Option.some.inj h2'
      have hreg_eq : ∀ r, sa.reg r = sb.reg r := fun r => by
        have h1' := vw1'.regs.gprs r; have h2' := vw2'.regs.gprs r
        rw [h1'] at h2'; exact Option.some.inj h2'
      have hmem_eq : sa.mem = sb.mem := by
        funext p
        by_cases hcr : cr p 1 = true
        · have h1' := vw1'.ram p hcr; have h2' := vw2'.ram p hcr
          rw [h1'] at h2'; exact Option.some.inj h2'
        · have hn1 : ∀ a ∈ accessOf s1 ast1, a.write = true → ∀ i < a.bytes, p ≠ a.address + BitVec.ofNat 64 i := by
            intro a ha hw i hi heq
            subst heq
            have hrw := hperm1 a ha
            simp [hw] at hrw
            exact hcr (hrw i hi).1
          have hn2 : ∀ a ∈ accessOf s2 ast2, a.write = true → ∀ i < a.bytes, p ≠ a.address + BitVec.ofNat 64 i := by
            intro a ha hw i hi heq
            subst heq
            have hrw := hperm2 a ha
            simp [hw] at hrw
            exact hcr (hrw i hi).1
          rw [hmem1 p hn1, hmem2 p hn2, hmem]
      rcases ih hrest2 hpc_eq hreg_eq hmem_eq with ⟨hm, hfp, hfr, hfm, hevs⟩
      exact ⟨hm, hfp, hfr, hfm, by rw [hev_eq, hevs]⟩


private theorem within_of_eq_add {a : Nat} (hfit : Fits a 8) {j : Nat} (hj : j < 8) :
    Within a 8 (addr a + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 64)]
  omega

private theorem within_base_20 {base : Addr} (hwin : RAMWindow base 20) {off : Nat} (hoff : off < 20) :
    Within base.toNat 20 (base + BitVec.ofNat 64 off) := by
  unfold Within
  have h2 := hwin.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mem_after_eq_write64 (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64) :
    (fun p => if (∀ i : Nat, i < 8 → p ≠ addr a + BitVec.ofNat 64 i) then m p else write64 m (addr a) v p) =
      write64 m (addr a) v := by
  funext p
  by_cases h : ∀ i : Nat, i < 8 → p ≠ addr a + BitVec.ofNat 64 i
  · have hn : ∀ i : Nat, i < 8 → (p = addr a + BitVec.ofNat 64 i) = False := fun i hi => eq_false (h i hi)
    have ht : (∀ i : Nat, i < 8 → p ≠ addr a + BitVec.ofNat 64 i) = True := eq_true h
    simp only [ht, ↓reduceIte, write64, hn 0 (by omega), hn 1 (by omega), hn 2 (by omega),
      hn 3 (by omega), hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), hn 7 (by omega)]
  · simp [h]

private theorem add_offset_step (base : Addr) (j k : Nat) :
    base + BitVec.ofNat 64 j + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (j + k) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

private theorem fetch_readValue_2 {base : Addr} {mem : Lantern.Reference.Memory}
    {cr cw : Addr → Nat → Bool} (pl : ImagePlaced base mem cr cw) (off : Nat) (hoff : off + 2 ≤ 20) :
    readValue mem (base + BitVec.ofNat 64 off) 2 =
      (linkedByte (off + 1)).append (linkedByte off) := by
  have h0 := (pl.codeBytes off (by omega)).2.2
  have h1 := (pl.codeBytes (off + 1) (by omega)).2.2
  simp only [readValue, add_offset_step]
  rw [h0, h1]

private theorem fetch_readValue_4 {base : Addr} {mem : Lantern.Reference.Memory}
    {cr cw : Addr → Nat → Bool} (pl : ImagePlaced base mem cr cw) (off : Nat) (hoff : off + 4 ≤ 20) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      (((linkedByte (off + 3)).append (linkedByte (off + 2))).append (linkedByte (off + 1))).append (linkedByte off) := by
  have h0 := (pl.codeBytes off (by omega)).2.2
  have h1 := (pl.codeBytes (off + 1) (by omega)).2.2
  have h2 := (pl.codeBytes (off + 2) (by omega)).2.2
  have h3 := (pl.codeBytes (off + 3) (by omega)).2.2
  simp only [readValue, add_offset_step]
  rw [h0, h1, h2, h3]

private theorem step_retire_2 {m m' : SailMachine} {bv : BitVec 16} {ast : instruction}
    (hf : (fetch ()).run m = .ok (.F_RVC bv) m)
    (hz : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (hdec : (ext_decode_compressed bv).run m = .ok ast m)
    (hret : (retireScalar 2 ast).run m = .ok true m') :
    stepScalar.run m = .ok (some ast) m' := by
  unfold stepScalar
  simp only [run_bind, hf, hz, hdec, run_pure, hret, Bool.not_true, Bool.false_eq_true, eq_self, ↓reduceIte]

private theorem step_retire_4 {m m' : SailMachine} {bv : BitVec 32} {ast : instruction}
    (hf : (fetch ()).run m = .ok (.F_Base bv) m)
    (hdec : (ext_decode bv).run m = .ok ast m)
    (hret : (retireScalar 4 ast).run m = .ok true m') :
    stepScalar.run m = .ok (some ast) m' := by
  unfold stepScalar
  simp only [run_bind, hf, hdec, run_pure, hret, eq_self, ↓reduceIte]

private theorem run_and_unique (e : Env) (m : Lantern.Reference.Memory) (x : Args)
    (ent : spec.entry m x) (adm : machine.admissible e m x) :
    ∃ f : Final, ∃ evs,
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      f.cpu.pc = e.cpu.reg 1 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (f.cpu.reg 10).toNat = Status.OK ∧
      f.cpu.mem = write64 m (addr x.out) (BitVec.ofNat 64 (saturatingSub (UInt64.ofNat (u64At m x.a)) (UInt64.ofNat (u64At m x.b))).toNat) ∧
      evs.length = (if u64At m x.b < u64At m x.a then 8 else 7) ∧
      (evs.flatMap Event.accesses) =
        [⟨false, addr x.a, 8⟩, ⟨false, addr x.b, 8⟩, ⟨true, addr x.out, 8⟩] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) := by
  rcases ent with ⟨ha_al, hb_al, ho_al, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨⟨htext, heoff, hbound, hra_out, hview_iff, hboard_iff, hplaced_iff, _himr_iff, hexec⟩, hadm⟩
  have hview0 : StateAgrees e.sail e.cpu e.canRead := hview_iff.mp hadm.view
  have hboard0 : ScalarBoard e.sail := hboard_iff.mp hadm.board
  have hpl0 : ImagePlaced e.base e.cpu.mem e.canRead e.canWrite := hplaced_iff.mp hadm.placed
  have ha0 : e.cpu.reg 10 = addr x.a := by simpa [argsList, addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11 = addr x.b := by simpa [argsList, addr] using hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12 = addr x.out := by simpa [argsList, addr] using hadm.argRegs 2 (by simp [argsList])
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have hperm_a : ∀ i : Nat, i < 8 → e.canRead (addr x.a + BitVec.ofNat 64 i) 1 = true :=
    fun i hi => hadm.readPerm _ (Or.inl (within_of_eq_add ha_fit hi))
  have hperm_b : ∀ i : Nat, i < 8 → e.canRead (addr x.b + BitVec.ofNat 64 i) 1 = true :=
    fun i hi => hadm.readPerm _ (Or.inr (within_of_eq_add hb_fit hi))
  have hperm_out : ∀ i : Nat, i < 8 →
      e.canRead (addr x.out + BitVec.ofNat 64 i) 1 = true ∧
      e.canWrite (addr x.out + BitVec.ofNat 64 i) 1 = true :=
    fun i hi => hadm.writePerm _ (within_of_eq_add ho_fit hi)
  have hwin_a : RAMWindow (addr x.a) 8 :=
    ⟨by have h0 := (hpl0.ramBound _ (hperm_a 0 (by omega))).1; rw [BitVec.add_zero] at h0; exact h0, by
      have h7 := (hpl0.ramBound _ (hperm_a 7 (by omega))).2
      have ha7 : (addr x.a + BitVec.ofNat 64 7).toNat = (addr x.a).toNat + 7 := by
        unfold Fits at ha_fit
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.a < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x.a + 7 < 2 ^ 64)]
      omega⟩
  have hwin_b : RAMWindow (addr x.b) 8 :=
    ⟨by have h0 := (hpl0.ramBound _ (hperm_b 0 (by omega))).1; rw [BitVec.add_zero] at h0; exact h0, by
      have h7 := (hpl0.ramBound _ (hperm_b 7 (by omega))).2
      have hb7 : (addr x.b + BitVec.ofNat 64 7).toNat = (addr x.b).toNat + 7 := by
        unfold Fits at hb_fit
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.b < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x.b + 7 < 2 ^ 64)]
      omega⟩
  have hwin_out : RAMWindow (addr x.out) 8 :=
    ⟨by have h0 := (hpl0.ramBound _ (hperm_out 0 (by omega)).1).1; rw [BitVec.add_zero] at h0; exact h0, by
      have h7 := (hpl0.ramBound _ (hperm_out 7 (by omega)).1).2
      have ho7 : (addr x.out + BitVec.ofNat 64 7).toNat = (addr x.out).toNat + 7 := by
        unfold Fits at ho_fit
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.out < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x.out + 7 < 2 ^ 64)]
      omega⟩
  have hal_a : (addr x.a).toNat % 8 = 0 := by
    unfold Fits at ha_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.a < 2 ^ 64), ha_al]
  have hal_b : (addr x.b).toNat % 8 = 0 := by
    unfold Fits at hb_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.b < 2 ^ 64), hb_al]
  have hal_out : (addr x.out).toNat % 8 = 0 := by
    unfold Fits at ho_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.out < 2 ^ 64), ho_al]
  have hne_pc : ∀ off : Nat, off < 20 → e.base + BitVec.ofNat 64 off ≠ e.cpu.reg 1 := fun off hoff heq =>
    hra_out (heq ▸ within_base_20 hpl0.window hoff)
  have preserved_put : ∀ (s : CPU) (d : Reg) (v : Addr),
      d ∉ ([1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Nat).map (BitVec.ofNat 5) →
      (cpuPut s d v).reg 1 = s.reg 1 ∧
      ∀ r ∈ lp64dPreservedRegs, (cpuPut s d v).reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r) := by
    intro s d v hd
    refine ⟨cpu_reg_put_ne s d 1 (fun eq => hd (by simp [eq])) v, fun r hr => ?_⟩
    apply cpu_reg_put_ne
    intro eq
    apply hd
    rw [eq]
    exact List.mem_map.mpr ⟨r, by simpa [lp64dPreservedRegs] using Or.inr hr, rfl⟩
  -- Step 0: off = 0, C_LD a3, 0(a0)
  let va : BitVec 64 := readValue m (addr x.a) 8
  let vb : BitVec 64 := readValue m (addr x.b) 8
  have hva_nat : va.toNat = u64At m x.a := by
    have ha_eq : (addr x.a).toNat = x.a := by
      unfold Fits at ha_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.a < 2 ^ 64)]
    rw [← ha_eq]; apply readValue_toNat_8; rw [ha_eq]; exact ha_fit
  have hvb_nat : vb.toNat = u64At m x.b := by
    have hb_eq : (addr x.b).toNat = x.b := by
      unfold Fits at hb_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.b < 2 ^ 64)]
    rw [← hb_eq]; apply readValue_toNat_8; rw [hb_eq]; exact hb_fit
  have hram0 : RAMAgrees e.sail m e.canRead := by
    intro p hp; rw [← hmem0 p]; exact hview0.ram p hp
  let m1 := setPC (writeGpr (setNextPC e.sail (e.base + 2#64)) 13 va) (e.base + 2#64)
  let s1 : CPU := { cpuPut e.cpu 13 va with pc := e.base + 2#64 }
  have hm1_step : stepScalar.run e.sail = .ok (some i0) m1 := by
    have hf := fetch_at_aligned4 e.base e.cpu.mem e.canRead e.canWrite hpl0 e.sail hboard0 hview0.ram
      e.cpu.pc 0 (by decide) (by decide) hpc0 hview0.regs.pc
    have hrv : readValue e.cpu.mem e.cpu.pc 2 = 0x6114#16 := by
      rw [hpc0, fetch_readValue_2 hpl0 0 (by decide), linkedByte_val_0, linkedByte_val_1]; rfl
    rw [hrv] at hf
    have hrvc : isRVC 0x6114#16 = true := by decide
    simp only [hrvc, ↓reduceIte] at hf
    have hret := exec_C_LD e.cpu.mem e.sail e.cpu e.canRead hboard0 hview0.regs hview0.ram
      2#3 5#3 10 13 rfl rfl (by rw [ha0]; exact hwin_a) (by rw [ha0]; exact hal_a)
      (by rw [ha0]; exact hperm_a)
    have hram_eq : readValue e.cpu.mem (e.cpu.reg 10) 8 = va := by
      rw [ha0]; dsimp only [va]; simp only [readValue, hmem0]
    have hpc_eq : e.cpu.pc + 2#64 = e.base + 2#64 := by rw [hpc0, BitVec.add_zero]
    rw [hpc_eq, hram_eq] at hret
    exact step_retire_2 hf (run_zca e.sail hboard0.misa) (dec_0x6114 e.sail hboard0.misa) hret
  have hboard1 : ScalarBoard m1 :=
    hboard0.of_system (((sys_setNextPC _ _).trans (sys_writeGpr _ _ _)).trans (sys_setPC _ _))
  have hview1 : StateAgrees m1 s1 e.canRead :=
    ⟨((hview0.regs.setNextPC _).writeGpr 13 va).setPC _,
     fun p hp => hview0.ram p hp⟩
  have hs0 : SailStep e.base e.canRead e.canWrite e.sail e.cpu m1 s1 ⟨e.base + 0#64, e.cpu.reg 2, [⟨false, addr x.a, 8⟩], none⟩ :=
    ⟨hboard0, hview0, hpc0 ▸ within_base_20 hpl0.window (by decide), i0, hm1_step, hboard1, hview1,
     by have ha0' : e.cpu.reg 10#5 = addr x.a := ha0; simp [accessOf, hpc0, ha0'],
     fun a ha => by have ha0' : e.cpu.reg 10#5 = addr x.a := ha0; simp [accessOf, ha0'] at ha; subst ha; exact hperm_a,
     fun _ _ => rfl⟩
  -- Step 1: off = 2, C_LD a4, 0(a1)
  have hs1_a1 : s1.reg 11 = addr x.b := (cpu_reg_put_ne e.cpu 13 11 (by decide) va).trans ha1
  have hs1_a2 : s1.reg 12 = addr x.out := (cpu_reg_put_ne e.cpu 13 12 (by decide) va).trans ha2
  have hs1_a3 : s1.reg 13 = va := cpu_reg_put_same e.cpu 13 (by decide) va
  have hs1_pres := preserved_put e.cpu 13 va (by decide)
  let m2 := setPC (writeGpr (setNextPC m1 (e.base + 4#64)) 14 vb) (e.base + 4#64)
  let s2 : CPU := { cpuPut s1 14 vb with pc := e.base + 4#64 }
  have hm2_step : stepScalar.run m1 = .ok (some i1) m2 := by
    have hf := fetch_at_half2 e.base e.cpu.mem e.canRead e.canWrite hpl0 m1 hboard1
      (fun p hp => hview1.ram p hp) s1.pc 2 (by decide) (by decide)
      (by intro h; change isRVC (readValue e.cpu.mem (e.base + 2#64) 2) = false at h; simp [fetch_readValue_2 hpl0 2 (by decide), linkedByte_val_2, linkedByte_val_3] at h; revert h; decide) rfl hview1.regs.pc
    have hrv : readValue e.cpu.mem s1.pc 2 = 0x6198#16 := by
      change readValue e.cpu.mem (e.base + 2#64) 2 = 0x6198#16
      rw [fetch_readValue_2 hpl0 2 (by decide), linkedByte_val_2, linkedByte_val_3]; rfl
    rw [hrv] at hf
    have hrvc : isRVC 0x6198#16 = true := by decide
    simp only [hrvc, ↓reduceIte] at hf
    have hret := exec_C_LD s1.mem m1 s1 e.canRead hboard1 hview1.regs hview1.ram
      3#3 6#3 11 14 rfl rfl (by rw [hs1_a1]; exact hwin_b) (by rw [hs1_a1]; exact hal_b)
      (by rw [hs1_a1]; exact hperm_b)
    have hram_eq : readValue s1.mem (s1.reg 11) 8 = vb := by
      rw [hs1_a1]; change readValue e.cpu.mem (addr x.b) 8 = vb; dsimp only [vb]; simp only [readValue, hmem0]
    have hpc_eq : s1.pc + 2#64 = e.base + 4#64 := by dsimp [s1]; rw [add_offset_step]
    rw [hram_eq, hpc_eq] at hret
    exact step_retire_2 hf (run_zca m1 hboard1.misa) (dec_0x6198 m1 hboard1.misa) hret
  have hboard2 : ScalarBoard m2 :=
    hboard1.of_system (((sys_setNextPC _ _).trans (sys_writeGpr _ _ _)).trans (sys_setPC _ _))
  have hview2 : StateAgrees m2 s2 e.canRead :=
    ⟨((hview1.regs.setNextPC _).writeGpr 14 vb).setPC _,
     fun p hp => hview1.ram p hp⟩
  have hs1 : SailStep e.base e.canRead e.canWrite m1 s1 m2 s2 ⟨e.base + 2#64, e.cpu.reg 2, [⟨false, addr x.b, 8⟩], none⟩ :=
    ⟨hboard1, hview1, within_base_20 hpl0.window (by decide), i1, hm2_step, hboard2, hview2,
     by dsimp only [i1, accessOf]; rw [show s1.reg 11 = addr x.b from hs1_a1, show s1.reg 2 = e.cpu.reg 2 from hs1_pres.2 2 (by simp [lp64dPreservedRegs])]; rfl,
     fun a ha => by have h11 : s1.reg 11#5 = addr x.b := hs1_a1; simp [accessOf, h11] at ha; subst ha; exact hperm_b,
     fun _ _ => rfl⟩
  -- Step 2: off = 4, C_LI a5, 0
  have hs2_a2 : s2.reg 12 = addr x.out := (cpu_reg_put_ne s1 14 12 (by decide) vb).trans hs1_a2
  have hs2_a3 : s2.reg 13 = va := (cpu_reg_put_ne s1 14 13 (by decide) vb).trans hs1_a3
  have hs2_a4 : s2.reg 14 = vb := cpu_reg_put_same s1 14 (by decide) vb
  have hs2_pres : s2.reg 1 = e.cpu.reg 1 ∧ ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have h := preserved_put s1 14 vb (by decide)
    exact ⟨h.1.trans hs1_pres.1, fun r hr => (h.2 r hr).trans (hs1_pres.2 r hr)⟩
  let m3 := setPC (writeGpr (setNextPC m2 (e.base + 6#64)) 15 0#64) (e.base + 6#64)
  let s3 : CPU := { cpuPut s2 15 0#64 with pc := e.base + 6#64 }
  have hm3_step : stepScalar.run m2 = .ok (some i2) m3 := by
    have hf := fetch_at_aligned4 e.base e.cpu.mem e.canRead e.canWrite hpl0 m2 hboard2
      (fun p hp => hview2.ram p hp) s2.pc 4 (by decide) (by decide) rfl hview2.regs.pc
    have hrv : readValue e.cpu.mem s2.pc 2 = 0x4781#16 := by
      change readValue e.cpu.mem (e.base + 4#64) 2 = 0x4781#16
      rw [fetch_readValue_2 hpl0 4 (by decide), linkedByte_val_4, linkedByte_val_5]; rfl
    rw [hrv] at hf
    have hrvc : isRVC 0x4781#16 = true := by decide
    simp only [hrvc, ↓reduceIte] at hf
    have hret := exec_C_LI m2 s2 hview2.regs 15
    have hpc_eq : s2.pc + 2#64 = e.base + 6#64 := by dsimp [s2]; rw [add_offset_step]
    rw [hpc_eq] at hret
    exact step_retire_2 hf (run_zca m2 hboard2.misa) (dec_0x4781 m2 hboard2.misa) hret
  have hboard3 : ScalarBoard m3 :=
    hboard2.of_system (((sys_setNextPC _ _).trans (sys_writeGpr _ _ _)).trans (sys_setPC _ _))
  have hview3 : StateAgrees m3 s3 e.canRead :=
    ⟨((hview2.regs.setNextPC _).writeGpr 15 0#64).setPC _,
     fun p hp => hview2.ram p hp⟩
  have hs2 : SailStep e.base e.canRead e.canWrite m2 s2 m3 s3 ⟨e.base + 4#64, e.cpu.reg 2, [], none⟩ :=
    ⟨hboard2, hview2, within_base_20 hpl0.window (by decide), i2, hm3_step, hboard3, hview3,
     by have h2 := hs2_pres.2 2 (by simp [lp64dPreservedRegs]); simp [accessOf, s2]; exact h2.symm,
     fun a ha => by simp [accessOf] at ha,
     fun _ _ => rfl⟩
  -- Step 3: off = 6, BGEU a4, a3, +8
  have hs3_a2 : s3.reg 12 = addr x.out := (cpu_reg_put_ne s2 15 12 (by decide) 0#64).trans hs2_a2
  have hs3_a3 : s3.reg 13 = va := (cpu_reg_put_ne s2 15 13 (by decide) 0#64).trans hs2_a3
  have hs3_a4 : s3.reg 14 = vb := (cpu_reg_put_ne s2 15 14 (by decide) 0#64).trans hs2_a4
  have hs3_a5 : s3.reg 15 = 0#64 := cpu_reg_put_same s2 15 (by decide) 0#64
  have hs3_pres : s3.reg 1 = e.cpu.reg 1 ∧ ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have h := preserved_put s2 15 0#64 (by decide)
    exact ⟨h.1.trans hs2_pres.1, fun r hr => (h.2 r hr).trans (hs2_pres.2 r hr)⟩
  have hf3 : (fetch ()).run m3 = .ok (.F_Base 0x00d77463#32) m3 := by
    have hf := fetch_at_half2 e.base e.cpu.mem e.canRead e.canWrite hpl0 m3 hboard3
      (fun p hp => hview3.ram p hp) s3.pc 6 (by decide) (by decide) (fun _ => by decide) rfl hview3.regs.pc
    have hrv2 : readValue e.cpu.mem s3.pc 2 = 0x7463#16 := by
      change readValue e.cpu.mem (e.base + 6#64) 2 = 0x7463#16
      rw [fetch_readValue_2 hpl0 6 (by decide), linkedByte_val_6, linkedByte_val_7]; rfl
    have hrv_hi : readValue e.cpu.mem (s3.pc + 2#64) 2 = 0x00d7#16 := by
      change readValue e.cpu.mem (e.base + 6#64 + 2#64) 2 = 0x00d7#16
      rw [add_offset_step, fetch_readValue_2 hpl0 8 (by decide), linkedByte_val_8, linkedByte_val_9]; rfl
    rw [hrv2, hrv_hi] at hf
    have hrvc : isRVC 0x7463#16 = false := by decide
    simp only [hrvc, Bool.false_eq_true, ↓reduceIte] at hf
    exact hf
  have hal3 : Sail.BitVec.access (s3.pc + 8#64) 0 = 0#1 := by
    change BitVec.ofBool ((e.base + 6#64 + 8#64).getLsbD 0) = 0#1
    rw [add_offset_step]
    have hwin := hpl0.window
    unfold RAMWindow at hwin
    have hnat : (e.base + BitVec.ofNat 64 14).toNat = e.base.toNat + 14 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hbal := hpl0.aligned
    simp [BitVec.getLsbD, hnat, show (e.base.toNat + 14) % 2 = 0 by omega]
  -- Helper tail: from off = 14 (with a5 = resVal) -> C_SD -> C_LI -> C_JR
  have finish_from_14 : ∀ (mA : SailMachine) (sA : CPU) (resVal : BitVec 64),
      ScalarBoard mA →
      StateAgrees mA sA e.canRead →
      sA.pc = e.base + 14#64 →
      sA.reg 12 = addr x.out →
      sA.reg 15 = resVal →
      sA.reg 1 = e.cpu.reg 1 →
      (∀ r ∈ lp64dPreservedRegs, sA.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      sA.mem = m →
      ∃ f : Final, ∃ evs_tail,
        SailExec e.base (e.cpu.reg 1) e.canRead e.canWrite mA sA f.sail f.cpu evs_tail ∧
        f.cpu.pc = e.cpu.reg 1 ∧
        (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (f.cpu.reg 10).toNat = Status.OK ∧
        f.cpu.mem = write64 m (addr x.out) resVal ∧
        evs_tail.length = 3 ∧
        (evs_tail.flatMap Event.accesses) = [⟨true, addr x.out, 8⟩] ∧
        (∀ ev ∈ evs_tail, ev.sp = e.cpu.reg 2 ∧ ev.target = none) := by
    intro mA sA resVal hboardA hviewA hpcA ha2A ha5A hspA_ra hpresA hmemA
    have hmemA_bytes : ∀ i : Nat, i < 20 → sA.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by
      rw [hmemA, ← hmem0]; exact (hpl0.codeBytes i hi).2.2
    -- Step 5 (off = 14): C_SD a5, 0(a2)
    let mB_inner := putByteList (setNextPC mA (e.base + 16#64)) (storeBytes (addr x.out) resVal)
    let mB := setPC mB_inner (e.base + 16#64)
    let sB : CPU := { sA with pc := e.base + 16#64, mem := write64 m (addr x.out) resVal }
    have hmB_step : stepScalar.run mA = .ok (some i5) mB := by
      have hramA : RAMAgrees mA e.cpu.mem e.canRead := by
        intro p hp; rw [hmem0, ← hmemA]; exact hviewA.ram p hp
      have hf := fetch_at_half2 e.base e.cpu.mem e.canRead e.canWrite hpl0 mA hboardA hramA
        sA.pc 14 (by decide) (by decide) (by intro h; rw [hpcA] at h; simp [fetch_readValue_2 hpl0 14 (by decide), linkedByte_val_14, linkedByte_val_15] at h; revert h; decide) hpcA hviewA.regs.pc
      have hrv : readValue e.cpu.mem sA.pc 2 = 0xe21c#16 := by
        rw [hpcA, fetch_readValue_2 hpl0 14 (by decide), linkedByte_val_14, linkedByte_val_15]; rfl
      rw [hrv] at hf
      have hrvc : isRVC 0xe21c#16 = true := by decide
      simp only [hrvc, ↓reduceIte] at hf
      obtain ⟨hret, hmB_regs, hmr⟩ := exec_C_SD m mA sA e.canRead hboardA hviewA.regs
        (by rw [← hmemA]; exact hviewA.ram) 4#3 7#3 12 15 rfl rfl
        (by rw [ha2A]; exact hwin_out) (by rw [ha2A]; exact hal_out)
      have hpc_eq : sA.pc + 2#64 = e.base + 16#64 := by rw [hpcA, add_offset_step]
      rw [hpc_eq, ha2A, ha5A] at hret
      exact step_retire_2 hf (run_zca mA hboardA.misa) (dec_0xe21c mA hboardA.misa) hret
    have hmB_sys : SystemRegistersAgree mA mB := by
      intro r hr
      have hne_pc : r ≠ .PC := sys_ne_pc r hr
      have hne_npc : r ≠ .nextPC := sys_ne_nextPC r hr
      dsimp only [mB, setPC]
      rw [Std.ExtDHashMap.get?_insert]
      split
      · next heq => exact absurd (beq_iff_eq.mp heq).symm hne_pc
      · rw [putByteList_regs]
        dsimp only [setNextPC]
        rw [Std.ExtDHashMap.get?_insert]
        split
        · next heq => exact absurd (beq_iff_eq.mp heq).symm hne_npc
        · rfl
    have hboardB : ScalarBoard mB := hboardA.of_system hmB_sys
    have hviewB : StateAgrees mB sB e.canRead := by
      have hmB_regs_eq : mB_inner.regs = (setNextPC mA (e.base + 16#64)).regs := by
        dsimp only [mB_inner]; exact putByteList_regs _ _
      have hregs_inner : RegistersAgree mB_inner sA := by
        have hsn := hviewA.regs.setNextPC (e.base + 16#64)
        refine ⟨by rw [hmB_regs_eq]; exact hsn.pc, fun r => ?_⟩
        by_cases hrz : r = 0
        · simp [readGpr, hrz, CPU.reg]
        · simpa [readGpr, hrz, hmB_regs_eq] using hsn.gprs r
      have hregsB : RegistersAgree mB sB := by
        have hpc' := (hregs_inner.setPC (e.base + 16#64))
        exact ⟨hpc'.pc, fun r => hpc'.gprs r⟩
      have hramB : RAMAgrees mB sB.mem e.canRead := by
        intro p hp
        dsimp only [mB, setPC, sB]
        obtain ⟨_, _, hmr⟩ := exec_C_SD m mA sA e.canRead hboardA hviewA.regs
          (by rw [← hmemA]; exact hviewA.ram) 4#3 7#3 12 15 rfl rfl
          (by rw [ha2A]; exact hwin_out) (by rw [ha2A]; exact hal_out)
        rw [ha2A, ha5A] at hmr
        have hpc_eq : sA.pc + 2#64 = e.base + 16#64 := by rw [hpcA, add_offset_step]
        rw [hpc_eq] at hmr
        exact hmr p hp
      exact ⟨hregsB, hramB⟩
    have hsA : SailStep e.base e.canRead e.canWrite mA sA mB sB ⟨e.base + 14#64, e.cpu.reg 2, [⟨true, addr x.out, 8⟩], none⟩ :=
      ⟨hboardA, hviewA, hpcA ▸ within_base_20 hpl0.window (by decide), i5, hmB_step, hboardB, hviewB,
       by have h2 := hpresA 2 (by simp [lp64dPreservedRegs]); have ha2A' : sA.reg 12#5 = addr x.out := ha2A; simp [accessOf, hpcA, ha2A']; exact h2.symm,
       fun a ha => by have ha2A' : sA.reg 12#5 = addr x.out := ha2A; simp [accessOf, ha2A'] at ha; subst ha; exact hperm_out,
       fun p hp => by
         have ha2A' : sA.reg 12#5 = addr x.out := ha2A
         simp [accessOf, ha2A'] at hp
         have hp0 := hp 0 (by omega); rw [BitVec.add_zero] at hp0
         dsimp [sB, write64]
         rw [hmemA]
         simp [hp0, hp 1 (by omega), hp 2 (by omega), hp 3 (by omega),
               hp 4 (by omega), hp 5 (by omega), hp 6 (by omega), hp 7 (by omega)]⟩
    -- Step 6 (off = 16): C_LI a0, 0
    let mC := setPC (writeGpr (setNextPC mB (e.base + 18#64)) 10 0#64) (e.base + 18#64)
    let sC : CPU := { cpuPut sB 10 0#64 with pc := e.base + 18#64 }
    have hmemB_img : ∀ i : Nat, i < 20 → sB.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by
      have hnot : ∀ j : Nat, j < 8 → e.base + BitVec.ofNat 64 i ≠ addr x.out + BitVec.ofNat 64 j := by
        intro j hj heq
        have hw1 := (hpl0.codeBytes i hi).2.1
        rw [heq] at hw1
        have hw2 := (hperm_out j hj).2
        rw [hw1] at hw2
        cases hw2
      dsimp only [sB, write64]
      simp only [hnot 0 (by omega), hnot 1 (by omega), hnot 2 (by omega),
        hnot 3 (by omega), hnot 4 (by omega), hnot 5 (by omega), hnot 6 (by omega),
        hnot 7 (by omega), ↓reduceIte]
      rw [← hmem0]; exact (hpl0.codeBytes i hi).2.2
    have hplB : ImagePlaced e.base sB.mem e.canRead e.canWrite :=
      ⟨hpl0.window, hpl0.aligned, fun i hi => ⟨(hpl0.codeBytes i hi).1, (hpl0.codeBytes i hi).2.1, hmemB_img i hi⟩, hpl0.ramBound⟩
    have hmC_step : stepScalar.run mB = .ok (some i6) mC := by
      have hf := fetch_at_aligned4 e.base sB.mem e.canRead e.canWrite hplB mB hboardB hviewB.ram
        sB.pc 16 (by decide) (by decide) rfl hviewB.regs.pc
      have hrv : readValue sB.mem sB.pc 2 = 0x4501#16 := by
        change readValue sB.mem (e.base + 16#64) 2 = 0x4501#16
        rw [fetch_readValue_2 hplB 16 (by decide), linkedByte_val_16, linkedByte_val_17]; rfl
      rw [hrv] at hf
      have hrvc : isRVC 0x4501#16 = true := by decide
      simp only [hrvc, ↓reduceIte] at hf
      have hret := exec_C_LI mB sB hviewB.regs 10
      have hpc_eq : sB.pc + 2#64 = e.base + 18#64 := by dsimp [sB]; rw [add_offset_step]
      rw [hpc_eq] at hret
      exact step_retire_2 hf (run_zca mB hboardB.misa) (dec_0x4501 mB hboardB.misa) hret
    have hboardC : ScalarBoard mC :=
      hboardB.of_system (((sys_setNextPC _ _).trans (sys_writeGpr _ _ _)).trans (sys_setPC _ _))
    have hviewC : StateAgrees mC sC e.canRead :=
      ⟨((hviewB.regs.setNextPC _).writeGpr 10 0#64).setPC _,
       fun p hp => hviewB.ram p hp⟩
    have hsB_pres : sB.reg 1 = e.cpu.reg 1 ∧ ∀ r ∈ lp64dPreservedRegs, sB.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      ⟨hspA_ra, hpresA⟩
    have hsB : SailStep e.base e.canRead e.canWrite mB sB mC sC ⟨e.base + 16#64, e.cpu.reg 2, [], none⟩ :=
      ⟨hboardB, hviewB, within_base_20 hpl0.window (by decide), i6, hmC_step, hboardC, hviewC,
       by have h2 := hsB_pres.2 2 (by simp [lp64dPreservedRegs]); simp [accessOf, sB]; exact h2.symm,
       fun a ha => by simp [accessOf] at ha,
       fun _ _ => rfl⟩
    -- Step 7 (off = 18): C_JR ra
    have hsC_pres : sC.reg 1 = e.cpu.reg 1 ∧ ∀ r ∈ lp64dPreservedRegs, sC.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have h := preserved_put sB 10 0#64 (by decide)
      exact ⟨h.1.trans hsB_pres.1, fun r hr => (h.2 r hr).trans (hsB_pres.2 r hr)⟩
    have hsC_a0 : sC.reg 10 = 0#64 := cpu_reg_put_same sB 10 (by decide) 0#64
    let mD := setPC (setNextPC mC (e.cpu.reg 1)) (e.cpu.reg 1)
    let sD : CPU := { sC with pc := e.cpu.reg 1 }
    have hplC : ImagePlaced e.base sC.mem e.canRead e.canWrite :=
      ⟨hplB.window, hplB.aligned, hplB.codeBytes, hplB.ramBound⟩
    have hmD_step : stepScalar.run mC = .ok (some i7) mD := by
      have hf := fetch_at_half2 e.base sC.mem e.canRead e.canWrite hplC mC hboardC hviewC.ram
        sC.pc 18 (by decide) (by decide) (by intro h; change isRVC (readValue sC.mem (e.base + 18#64) 2) = false at h; simp [fetch_readValue_2 hplC 18 (by decide), linkedByte_val_18, linkedByte_val_19] at h; revert h; decide) rfl hviewC.regs.pc
      have hrv : readValue sC.mem sC.pc 2 = 0x8082#16 := by
        change readValue sC.mem (e.base + 18#64) 2 = 0x8082#16
        rw [fetch_readValue_2 hplC 18 (by decide), linkedByte_val_18, linkedByte_val_19]; rfl
      rw [hrv] at hf
      have hrvc : isRVC 0x8082#16 = true := by decide
      simp only [hrvc, ↓reduceIte] at hf
      have hal_ra : (sC.reg 1#5).toNat % 2 = 0 := by change (sC.reg 1).toNat % 2 = 0; rw [hsC_pres.1]; exact hadm.raEven
      have hret := exec_C_JR mC sC hboardC hviewC.regs hal_ra
      have h1' : sC.reg 1#5 = e.cpu.reg 1 := hsC_pres.1
      rw [h1'] at hret
      exact step_retire_2 hf (run_zca mC hboardC.misa) (dec_0x8082 mC hboardC.misa) hret
    have hboardD : ScalarBoard mD :=
      hboardC.of_system ((sys_setNextPC _ _).trans (sys_setPC _ _))
    have hviewD : StateAgrees mD sD e.canRead :=
      ⟨(hviewC.regs.setNextPC _).setPC _, fun p hp => hviewC.ram p hp⟩
    have hsC : SailStep e.base e.canRead e.canWrite mC sC mD sD ⟨e.base + 18#64, e.cpu.reg 2, [], none⟩ :=
      ⟨hboardC, hviewC, within_base_20 hpl0.window (by decide), i7, hmD_step, hboardD, hviewD,
       by have h2 := hsC_pres.2 2 (by simp [lp64dPreservedRegs]); simp [accessOf, sC]; exact h2.symm,
       fun a ha => by simp [accessOf] at ha,
       fun _ _ => rfl⟩
    have hexec_tail : SailExec e.base (e.cpu.reg 1) e.canRead e.canWrite mA sA mD sD
        [⟨e.base + 14#64, e.cpu.reg 2, [⟨true, addr x.out, 8⟩], none⟩,
         ⟨e.base + 16#64, e.cpu.reg 2, [], none⟩,
         ⟨e.base + 18#64, e.cpu.reg 2, [], none⟩] :=
      SailExec.step (hpcA ▸ hne_pc 14 (by decide)) hsA
        (SailExec.step (hne_pc 16 (by decide)) hsB
          (SailExec.step (hne_pc 18 (by decide)) hsC
            (SailExec.done rfl)))
    refine ⟨⟨mD, sD⟩, _, hexec_tail, rfl, hsC_pres.2, by rw [show sD.reg 10 = 0#64 from hsC_a0]; rfl, rfl, rfl, rfl, ?_⟩
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  -- Split on u64At m x.b < u64At m x.a (i.e. ¬ (va ≤ vb))
  by_cases hlt : u64At m x.b < u64At m x.a
  · -- BGEU NOT taken -> executes SUB at off = 10 -> off = 14
    have hnot_ge : ¬(s3.reg 14 ≥ s3.reg 13) := by
      rw [hs3_a3, hs3_a4]
      intro hge
      have := BitVec.le_def.mp hge
      rw [hva_nat, hvb_nat] at this
      omega
    let m4 := setPC (setNextPC m3 (e.base + 10#64)) (e.base + 10#64)
    let s4 : CPU := { s3 with pc := e.base + 10#64 }
    have hm4_step : stepScalar.run m3 = .ok (some i3) m4 := by
      have hret := exec_BGEU m3 s3 hboard3 hview3.regs hal3
      have hnot_ge' : ¬(s3.reg 14#5 ≥ s3.reg 13#5) := hnot_ge
      simp only [hnot_ge', ↓reduceIte] at hret
      have hpc_eq : s3.pc + 4#64 = e.base + 10#64 := by dsimp [s3]; rw [add_offset_step]
      rw [hpc_eq] at hret
      exact step_retire_4 hf3 (dec_0x00d77463 m3 hboard3.privilege hboard3.security) hret
    have hboard4 : ScalarBoard m4 := hboard3.of_system ((sys_setNextPC _ _).trans (sys_setPC _ _))
    have hview4 : StateAgrees m4 s4 e.canRead := ⟨(hview3.regs.setNextPC _).setPC _, fun p hp => hview3.ram p hp⟩
    have hs3 : SailStep e.base e.canRead e.canWrite m3 s3 m4 s4 ⟨e.base + 6#64, e.cpu.reg 2, [], none⟩ :=
      ⟨hboard3, hview3, within_base_20 hpl0.window (by decide), i3, hm4_step, hboard4, hview4,
       by have h2 := hs3_pres.2 2 (by simp [lp64dPreservedRegs]); simp [accessOf, s3]; exact h2.symm,
       fun a ha => by simp [accessOf] at ha, fun _ _ => rfl⟩
    -- Step 4 (off = 10): SUB a5, a3, a4
    let m5 := setPC (writeGpr (setNextPC m4 (e.base + 14#64)) 15 (va - vb)) (e.base + 14#64)
    let s5 : CPU := { cpuPut s4 15 (va - vb) with pc := e.base + 14#64 }
    have hm5_step : stepScalar.run m4 = .ok (some i4) m5 := by
      have hf := fetch_at_half2 e.base e.cpu.mem e.canRead e.canWrite hpl0 m4 hboard4
        (fun p hp => hview4.ram p hp) s4.pc 10 (by decide) (by decide) (fun _ => by decide) rfl hview4.regs.pc
      have hrv2 : readValue e.cpu.mem s4.pc 2 = 0x87b3#16 := by
        change readValue e.cpu.mem (e.base + 10#64) 2 = 0x87b3#16
        rw [fetch_readValue_2 hpl0 10 (by decide), linkedByte_val_10, linkedByte_val_11]; rfl
      have hrv_hi : readValue e.cpu.mem (s4.pc + 2#64) 2 = 0x40e6#16 := by
        change readValue e.cpu.mem (e.base + 10#64 + 2#64) 2 = 0x40e6#16
        rw [add_offset_step, fetch_readValue_2 hpl0 12 (by decide), linkedByte_val_12, linkedByte_val_13]; rfl
      rw [hrv2, hrv_hi] at hf
      have hrvc : isRVC 0x87b3#16 = false := by decide
      simp only [hrvc, Bool.false_eq_true, ↓reduceIte] at hf
      have hret := exec_SUB m4 s4 hview4.regs
      have hpc_eq : s4.pc + 4#64 = e.base + 14#64 := by dsimp [s4]; rw [add_offset_step]
      have hsub_eq : s4.reg 13#5 - s4.reg 14#5 = va - vb := by change s3.reg 13 - s3.reg 14 = va - vb; rw [hs3_a3, hs3_a4]
      rw [hpc_eq, hsub_eq] at hret
      exact step_retire_4 hf (dec_0x40e687b3 m4 hboard4.privilege hboard4.security) hret
    have hboard5 : ScalarBoard m5 :=
      hboard4.of_system (((sys_setNextPC _ _).trans (sys_writeGpr _ _ _)).trans (sys_setPC _ _))
    have hview5 : StateAgrees m5 s5 e.canRead :=
      ⟨((hview4.regs.setNextPC _).writeGpr 15 (va - vb)).setPC _, fun p hp => hview4.ram p hp⟩
    have hs5_pres : s5.reg 1 = e.cpu.reg 1 ∧ ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have h := preserved_put s4 15 (va - vb) (by decide)
      exact ⟨h.1.trans hs3_pres.1, fun r hr => (h.2 r hr).trans (hs3_pres.2 r hr)⟩
    have hs4 : SailStep e.base e.canRead e.canWrite m4 s4 m5 s5 ⟨e.base + 10#64, e.cpu.reg 2, [], none⟩ :=
      ⟨hboard4, hview4, within_base_20 hpl0.window (by decide), i4, hm5_step, hboard5, hview5,
       by have h2 := hs3_pres.2 2 (by simp [lp64dPreservedRegs]); simp [accessOf, s4]; exact h2.symm,
       fun a ha => by simp [accessOf] at ha, fun _ _ => rfl⟩
    obtain ⟨f, evs_tail, hexec_tail, hpc_f, hpres_f, ha0_f, hmem_f, hlen_t, hacc_t, hev_t⟩ :=
      finish_from_14 m5 s5 (va - vb) hboard5 hview5 rfl
        ((cpu_reg_put_ne s4 15 12 (by decide) (va - vb)).trans hs3_a2)
        (cpu_reg_put_same s4 15 (by decide) (va - vb))
        hs5_pres.1 hs5_pres.2 (funext hmem0)
    have hval_eq : va - vb = BitVec.ofNat 64 (saturatingSub (UInt64.ofNat (u64At m x.a)) (UInt64.ofNat (u64At m x.b))).toNat := by
      rw [saturatingSub_u64At]
      have hle : vb.toNat ≤ va.toNat := by rw [hva_nat, hvb_nat]; omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat, hva_nat, hvb_nat,
        Nat.mod_eq_of_lt (by have := va.isLt; omega)]
    rw [hval_eq] at hmem_f
    have hfull : e.execRun e.sail e.cpu f.sail f.cpu
        (⟨e.base + 0#64, e.cpu.reg 2, [⟨false, addr x.a, 8⟩], none⟩ ::
         ⟨e.base + 2#64, e.cpu.reg 2, [⟨false, addr x.b, 8⟩], none⟩ ::
         ⟨e.base + 4#64, e.cpu.reg 2, [], none⟩ ::
         ⟨e.base + 6#64, e.cpu.reg 2, [], none⟩ ::
         ⟨e.base + 10#64, e.cpu.reg 2, [], none⟩ :: evs_tail) := by
      rw [hexec]
      exact SailExec.step (hpc0 ▸ hne_pc 0 (by decide)) hs0
        (SailExec.step (hne_pc 2 (by decide)) hs1
          (SailExec.step (hne_pc 4 (by decide)) hs2
            (SailExec.step (hne_pc 6 (by decide)) hs3
              (SailExec.step (hne_pc 10 (by decide)) hs4 hexec_tail))))
    refine ⟨f, _, hfull, hpc_f, hpres_f, ha0_f, hmem_f, by simp [hlt, hlen_t],
      by simp [hacc_t], fun ev hev => ?_⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    exact hev_t ev hev
  · -- BGEU TAKEN -> jumps directly from off = 6 to off = 14
    have hge : s3.reg 14 ≥ s3.reg 13 := by
      rw [hs3_a3, hs3_a4]
      exact BitVec.le_def.mpr (by rw [hva_nat, hvb_nat]; omega)
    let m4 := setPC (setNextPC m3 (e.base + 14#64)) (e.base + 14#64)
    let s4 : CPU := { s3 with pc := e.base + 14#64 }
    have hm4_step : stepScalar.run m3 = .ok (some i3) m4 := by
      have hret := exec_BGEU m3 s3 hboard3 hview3.regs hal3
      have hge' : s3.reg 14#5 ≥ s3.reg 13#5 := hge
      simp only [hge', ↓reduceIte] at hret
      have hpc_eq : s3.pc + 8#64 = e.base + 14#64 := by dsimp [s3]; rw [add_offset_step]
      rw [hpc_eq] at hret
      exact step_retire_4 hf3 (dec_0x00d77463 m3 hboard3.privilege hboard3.security) hret
    have hboard4 : ScalarBoard m4 := hboard3.of_system ((sys_setNextPC _ _).trans (sys_setPC _ _))
    have hview4 : StateAgrees m4 s4 e.canRead := ⟨(hview3.regs.setNextPC _).setPC _, fun p hp => hview3.ram p hp⟩
    have hs3 : SailStep e.base e.canRead e.canWrite m3 s3 m4 s4 ⟨e.base + 6#64, e.cpu.reg 2, [], none⟩ :=
      ⟨hboard3, hview3, within_base_20 hpl0.window (by decide), i3, hm4_step, hboard4, hview4,
       by have h2 := hs3_pres.2 2 (by simp [lp64dPreservedRegs]); simp [accessOf, s3]; exact h2.symm,
       fun a ha => by simp [accessOf] at ha, fun _ _ => rfl⟩
    obtain ⟨f, evs_tail, hexec_tail, hpc_f, hpres_f, ha0_f, hmem_f, hlen_t, hacc_t, hev_t⟩ :=
      finish_from_14 m4 s4 0#64 hboard4 hview4 rfl hs3_a2 hs3_a5 hs3_pres.1 hs3_pres.2 (funext hmem0)
    have hval_eq : 0#64 = BitVec.ofNat 64 (saturatingSub (UInt64.ofNat (u64At m x.a)) (UInt64.ofNat (u64At m x.b))).toNat := by
      rw [saturatingSub_u64At, show u64At m x.a - u64At m x.b = 0 by omega]
    rw [hval_eq] at hmem_f
    have hfull : e.execRun e.sail e.cpu f.sail f.cpu
        (⟨e.base + 0#64, e.cpu.reg 2, [⟨false, addr x.a, 8⟩], none⟩ ::
         ⟨e.base + 2#64, e.cpu.reg 2, [⟨false, addr x.b, 8⟩], none⟩ ::
         ⟨e.base + 4#64, e.cpu.reg 2, [], none⟩ ::
         ⟨e.base + 6#64, e.cpu.reg 2, [], none⟩ :: evs_tail) := by
      rw [hexec]
      exact SailExec.step (hpc0 ▸ hne_pc 0 (by decide)) hs0
        (SailExec.step (hne_pc 2 (by decide)) hs1
          (SailExec.step (hne_pc 4 (by decide)) hs2
            (SailExec.step (hne_pc 6 (by decide)) hs3 hexec_tail)))
    refine ⟨f, _, hfull, hpc_f, hpres_f, ha0_f, hmem_f, by simp [hlt, hlen_t],
      by simp [hacc_t], fun ev hev => ?_⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    exact hev_t ev hev

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m x ent adm
  let e' : Env := e
  obtain ⟨f, evs, hex, hpc_f, hpres_f, ha0_f, hmem_f, hlen, hacc, hev⟩ :=
    run_and_unique e' m x ent adm
  have ha_fit := ent.2.2.2.1
  have hb_fit := ent.2.2.2.2.1
  have ho_fit := ent.2.2.2.2.2
  have hexec_eq := adm.1.2.2.2.2.2.2.2.2
  have hr_eq : dataBytes e' false evs =
      (DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩).filter
        fun p => !decide (stack e' p) && !decide (image e' p) := by
    unfold dataBytes
    rw [hacc]
    simp [List.flatMap_cons, List.flatMap_nil, List.filter_nil]
  have hw_eq : dataBytes e' true evs =
      (DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
        fun p => !decide (stack e' p) && !decide (image e' p) := by
    unfold dataBytes
    rw [hacc]
    simp [List.flatMap_cons, List.flatMap_nil, List.filter_nil]
  refine ⟨⟨f, project e' f.cpu evs, ⟨evs, hex, rfl⟩⟩, ?_⟩
  intro (f' : Final) r' ⟨evs', hex', hr'⟩
  rw [hexec_eq] at hex hex'
  obtain ⟨hm_eq, hpc_eq, hreg_eq, hmem_eq, hevs_eq⟩ := exec_unique_gen hex hex' rfl (fun _ => rfl) rfl
  subst hevs_eq hr'
  have ha0_f' : (f'.cpu.reg 10).toNat = Status.OK := by rw [← hreg_eq 10]; exact ha0_f
  have hmem_f' : f'.cpu.mem = write64 m (addr x.out) (BitVec.ofNat 64 (saturatingSub (UInt64.ofNat (u64At m x.a)) (UInt64.ofNat (u64At m x.b))).toNat) := by
    rw [← hmem_eq]; exact hmem_f
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨ha0_f', ?_⟩
    simp only [project, hmem_f']
    rw [u64At_write64 m x.out _ ho_fit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [saturatingSub_u64At]; have := u64At_lt m x.a; omega)]
  · intro p hp
    change p ∈ dataBytes e' true evs at hp
    simp only [hw_eq, List.mem_filter] at hp
    rcases List.mem_map.mp hp.1 with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_eq_add ho_fit (List.mem_range.mp hj))
  · intro p hp
    change p ∈ dataBytes e' false evs at hp
    simp only [hr_eq, List.mem_filter, List.mem_append] at hp
    rcases hp.1 with hpa | hpb
    · rcases List.mem_map.mp hpa with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_of_eq_add ha_fit (List.mem_range.mp hj)))
    · rcases List.mem_map.mp hpb with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (within_of_eq_add hb_fit (List.mem_range.mp hj)))
  · intro p hp _ _
    simp only [project, hmem_f']
    unfold write64
    have hne : ∀ j : Nat, j < 8 → p ≠ addr x.out + BitVec.ofNat 64 j := by
      intro j hj heq; apply hp; rw [heq]; exact within_of_eq_add ho_fit hj
    have hne0 := hne 0 (by omega); rw [BitVec.add_zero] at hne0
    simp [hne0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
          hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega)]
  · intro hne; exact absurd ha0_f' hne
  · intro hne; exact absurd ha0_f' hne
  · intro c hc
    simp only [project, calls, List.mem_filterMap] at hc
    rcases hc with ⟨ev, hev', hsome⟩
    rw [(hev ev hev').2] at hsome
    cases hsome
  · change stackUse e' evs ≤ spec.stackBound .riscv64 m x
    simp only [stackUse]
    have hzero : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e'.cpu.reg 2) →
        (xs.map fun ev => (e'.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons, List.foldl_cons, hxs y List.mem_cons_self, BitVec.sub_self,
          BitVec.toNat_ofNat, Nat.zero_mod, Nat.max_self]
        exact ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    rw [hzero evs fun ev h => (hev ev h).1]
    exact Nat.zero_le _
  · change evs.length ≤ stepBound m x
    rw [hlen]
    split <;> simp [stepBound]
  · rfl
  · refine ⟨by rw [← hpc_eq]; exact hpc_f, fun r hr => ?_⟩
    rw [← hreg_eq (BitVec.ofNat 5 r)]
    exact hpres_f r hr

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ x _f₁ _f₂ _r₁ _r₂ ent₁ ent₂ adm₁ adm₂ hpub hpubBytes hrun₁ hrun₂
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  obtain ⟨f₁, evs₁, hex₁, _, _, _, _, hlen₁, hacc₁, hev₁⟩ := run_and_unique e₁' m₁ x ent₁ adm₁
  obtain ⟨f₂, evs₂, hex₂, _, _, _, _, hlen₂, hacc₂, hev₂⟩ := run_and_unique e₂' m₂ x ent₂ adm₂
  rcases hrun₁ with ⟨evs₁', hex₁', rfl⟩
  rcases hrun₂ with ⟨evs₂', hex₂', rfl⟩
  rw [adm₁.1.2.2.2.2.2.2.2.2] at hex₁ hex₁'
  rw [adm₂.1.2.2.2.2.2.2.2.2] at hex₂ hex₂'
  obtain ⟨_, _, _, _, rfl⟩ := exec_unique_gen hex₁ hex₁' rfl (fun _ => rfl) rfl
  obtain ⟨_, _, _, _, rfl⟩ := exec_unique_gen hex₂ hex₂' rfl (fun _ => rfl) rfl
  have ha_fit := ent₁.2.2.2.1
  have hb_fit := ent₁.2.2.2.2.1
  have ha_eq : u64At m₁ x.a = u64At m₂ x.a :=
    u64At_of_sameBytes (fun k hk =>
      hpubBytes (BitVec.ofNat 64 (x.a + k))
        (Or.inl ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ha_fit; omega)]; omega,
                 by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ha_fit; omega)]; omega⟩)
        (by simp [spec]))
  have hb_eq : u64At m₁ x.b = u64At m₂ x.b :=
    u64At_of_sameBytes (fun k hk =>
      hpubBytes (BitVec.ofNat 64 (x.b + k))
        (Or.inr ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hb_fit; omega)]; omega,
                 by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hb_fit; omega)]; omega⟩)
        (by simp [spec]))
  rcases hpub with ⟨hbase, htext, heoff, hbound, _, _, hsp, _⟩
  have hstack_eq : ∀ p, stack e₁' p ↔ stack e₂' p := fun p => by
    unfold stack; rw [hsp, hbound]
  have himg_eq : ∀ p, image e₁' p ↔ image e₂' p := fun p => by
    unfold image; rw [hbase, htext]
  have hpred : (fun p => !decide (stack e₁' p) && !decide (image e₁' p)) =
      (fun p => !decide (stack e₂' p) && !decide (image e₂' p)) := by
    funext p
    simp [hstack_eq p, himg_eq p]
  have hr1 : dataBytes e₁' false evs₁ =
      (DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩).filter
        fun p => !decide (stack e₁' p) && !decide (image e₁' p) := by
    unfold dataBytes; rw [hacc₁]; simp [List.flatMap_cons, List.flatMap_nil, List.filter_nil]
  have hr2 : dataBytes e₂' false evs₂ =
      (DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩).filter
        fun p => !decide (stack e₂' p) && !decide (image e₂' p) := by
    unfold dataBytes; rw [hacc₂]; simp [List.flatMap_cons, List.flatMap_nil, List.filter_nil]
  have hw1 : dataBytes e₁' true evs₁ =
      (DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
        fun p => !decide (stack e₁' p) && !decide (image e₁' p) := by
    unfold dataBytes; rw [hacc₁]; simp [List.flatMap_cons, List.flatMap_nil, List.filter_nil]
  have hw2 : dataBytes e₂' true evs₂ =
      (DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
        fun p => !decide (stack e₂' p) && !decide (image e₂' p) := by
    unfold dataBytes; rw [hacc₂]; simp [List.flatMap_cons, List.flatMap_nil, List.filter_nil]
  have hcalls : ∀ (e : Env) (evs : List Event), (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) →
      calls e evs = [] := by
    intro e evs h; induction evs with
    | nil => rfl
    | cons y ys ih => simp only [calls, List.filterMap_cons, (h y List.mem_cons_self).2, Option.map_none]; exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁' false evs₁ = dataBytes e₂' false evs₂; rw [hr1, hr2, hpred]
  · change dataBytes e₁' true evs₁ = dataBytes e₂' true evs₂; rw [hw1, hw2, hpred]
  · change calls e₁' evs₁ = calls e₂' evs₂; rw [hcalls e₁' evs₁ hev₁, hcalls e₂' evs₂ hev₂]
  · change evs₁.length = evs₂.length; rw [hlen₁, hlen₂, ha_eq, hb_eq]

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80008000#64
private def nvRa : Addr := 0x80000800#64
private def nvX : Args := ⟨0x80002000, 0x80002010, 0x80002020⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < 20 then linkedByte (p - nvBase).toNat else 0#8

private def nvAddrs : List Nat :=
  (List.range 20).map (0x80001000 + ·) ++
  (List.range 8).map (0x80002000 + ·) ++
  (List.range 8).map (0x80002010 + ·) ++
  (List.range 8).map (0x80002020 + ·)

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001014) ||
    (0x80002000 ≤ q && q < 0x80002008) ||
    (0x80002010 ≤ q && q < 0x80002018) ||
    (0x80002020 ≤ q && q < 0x80002028)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    0x80002020 ≤ q && q < 0x80002028

private def nvSail : SailMachine :=
  let s0 : SailMachine := default
  let regs := s0.regs
    |>.insert .x1 0
    |>.insert .x2 0
    |>.insert .x3 0
    |>.insert .x4 0
    |>.insert .x5 0
    |>.insert .x6 0
    |>.insert .x7 0
    |>.insert .x8 0
    |>.insert .x9 0
    |>.insert .x10 0
    |>.insert .x11 0
    |>.insert .x12 0
    |>.insert .x13 0
    |>.insert .x14 0
    |>.insert .x15 0
    |>.insert .x16 0
    |>.insert .x17 0
    |>.insert .x18 0
    |>.insert .x19 0
    |>.insert .x20 0
    |>.insert .x21 0
    |>.insert .x22 0
    |>.insert .x23 0
    |>.insert .x24 0
    |>.insert .x25 0
    |>.insert .x26 0
    |>.insert .x27 0
    |>.insert .x28 0
    |>.insert .x29 0
    |>.insert .x30 0
    |>.insert .x31 0
    |>.insert .PC nvBase
    |>.insert .x1 nvRa
    |>.insert .x2 nvSp
    |>.insert .x10 (addr nvX.a)
    |>.insert .x11 (addr nvX.b)
    |>.insert .x12 (addr nvX.out)
    |>.insert .misa 0x800000000014112d
    |>.insert .cur_privilege .Machine
    |>.insert .mstatus 0
    |>.insert .mseccfg 0
    |>.insert .pmpcfg_n (.replicate 64 0)
    |>.insert .pmpaddr_n (.replicate 64 0)
    |>.insert .htif_tohost_base none
    |>.insert .pma_regions [scalarRAMRegion]
  let mem := Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))
  { s0 with regs := regs, mem := mem }

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1 then nvRa
      else if r = 2 then nvSp
      else if r = 10 then addr nvX.a
      else if r = 11 then addr nvX.b
      else if r = 12 then addr nvX.out
      else 0
    mem := nvMem }

private def nvEnv : Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := 20
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees nvSail nvCpu nvCanRead
    board := ScalarBoard nvSail
    placed := ImagePlaced nvBase nvMem nvCanRead nvCanWrite
    imageRead := ∀ i : Nat, i < 20 → nvCanRead (nvBase + BitVec.ofNat 64 i) 1 = true
    canRead := nvCanRead
    canWrite := nvCanWrite
    execRun := SailExec nvBase nvRa nvCanRead nvCanWrite }

theorem nonVacuity : ∃ e m x, spec.entry m x ∧ machine.admissible e m x := by
  have hboard : ScalarBoard nvSail := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [nvSail]; simp [Std.ExtDHashMap.get?_insert]
  have hpc : nvSail.regs.get? .PC = some nvBase := by
    dsimp only [nvSail]; simp [Std.ExtDHashMap.get?_insert]
  have hgprs : ∀ r : Reg, readGpr nvSail r = some (nvCpu.reg r) := by
    intro r
    refine forall_reg (P := fun r => readGpr nvSail r = some (nvCpu.reg r)) ?_ r
    intro n hn
    rcases (by omega :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
      n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
      n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [readGpr, CPU.reg]
    all_goals
      dsimp only [readGpr, gpr, nvSail, nvCpu, CPU.reg]
      simp [Std.ExtDHashMap.get?_insert]; rfl
  have hnodup : nvAddrs.Pairwise (fun a b => (a == b) = false) := by decide
  have hram : RAMAgrees nvSail nvCpu.mem nvCanRead := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008) ∨
               (0x80002010 ≤ p.toNat ∧ p.toNat < 0x80002018) ∨
               (0x80002020 ≤ p.toNat ∧ p.toNat < 0x80002028) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, or_assoc] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h | h
      · left; left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; left; right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80002010, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80002020, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise (fun a b => (a.1 == b.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat = (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hview : StateAgrees nvSail nvCpu nvCanRead := ⟨⟨hpc, hgprs⟩, hram⟩
  have hplaced : ImagePlaced nvBase nvMem nvCanRead nvCanWrite := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_, fun p hp => ?_⟩
    · have hoff : (nvBase + BitVec.ofNat 64 i - nvBase).toNat = i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · simp [nvCanRead, hnat]; omega
      · simp [nvCanWrite, hnat]; omega
      · simp [nvMem, hoff, hi]
    · have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ∨
                 (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008) ∨
                 (0x80002010 ≤ p.toNat ∧ p.toNat < 0x80002018) ∨
                 (0x80002020 ≤ p.toNat ∧ p.toNat < 0x80002028) := by
        simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, or_assoc] using hp
      rcases hp' with h | h | h | h <;> exact ⟨by omega, by omega⟩
  refine ⟨nvEnv, nvMem, nvX, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by unfold Fits nvX; decide, by unfold Fits nvX; decide, by unfold Fits nvX; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, by decide, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩, ?_⟩
    refine ⟨hboard, hview, hplaced, fun i hi => (hplaced.codeBytes i hi).1, fun _ => rfl, rfl,
      by decide, fun i hi => ?_, fun a ha => ?_, by decide, rfl, by decide, by decide,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · match i with
      | 0 => rfl | 1 => rfl | 2 => rfl
      | n + 3 => simp [argsList] at hi; omega
    · simp [argsList, nvX] at ha; rcases ha with rfl | rfl | rfl <;> decide
    · simp [stack, nvEnv, nvCpu, nvSp] at hp; omega
    · dsimp only [nvX] at hp
      have hlo : 0x80002020 ≤ p.toNat := hp.1
      have hhi : p.toNat < 0x80002020 + 8 := hp.2
      intro himg
      have himg2 : p.toNat < 0x80001000 + 20 := himg.2
      omega
    · simp [stack, nvEnv, nvCpu, nvSp] at hp; omega
    · rcases hp with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> dsimp only [nvX] at lo hi <;>
        (dsimp only [nvEnv, nvCanRead]; rw [show List.range 1 = [0] from rfl];
         simp [Nat.mod_eq_of_lt p.isLt]; omega)
    · rcases hp with ⟨lo, hi⟩
      dsimp only [nvX] at lo hi
      exact ⟨by dsimp only [nvEnv, nvCanRead]; rw [show List.range 1 = [0] from rfl]; simp [Nat.mod_eq_of_lt p.isLt]; omega,
        by dsimp only [nvEnv, nvCanWrite]; rw [show List.range 1 = [0] from rfl]; simp [Nat.mod_eq_of_lt p.isLt]; omega⟩

end Lantern.RISCV64.lantern_saturating_sub
end
