import LanternProofs.RISCV64.CheckpointBlock.Layout


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


theorem read16_linked (s : CPU) (base : Addr) (k : Bool) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < len k)
    (hCode : ∀ i < len k, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte k hi lo (off + 1)).append (linkedByte k hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

theorem read32_linked (s : CPU) (base : Addr) (k : Bool) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < len k)
    (hCode : ∀ i < len k, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte k hi lo (off + 3)).append (linkedByte k hi lo (off + 2))).append
        (linkedByte k hi lo (off + 1))).append (linkedByte k hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

theorem caller_rvc_pre {k : Bool} {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (len k+2)) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ len k) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin2, hWin4, fun _ => hSpan 2 (by decide), fun _ => hSpan 4 (by decide)⟩

theorem caller_base_pre {k : Bool} {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (len k+2)) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ len k) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 4 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.canReadSpan_of; intro j hj; apply hImgRead48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin4, fun _ => hSpan 4 (by decide), fun _ => hSpan 2 (by decide), fun _ => hSpan2b⟩


theorem step_sdsp_gen {k : Bool} {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ len k) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len k+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

theorem step_ldsp_gen {k : Bool} {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ len k) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len k+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) next s 2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)) hexpand hex
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]; exact hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

end Lantern.Proofs.RISCV64.CheckpointBlock
