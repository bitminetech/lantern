import LanternProofs.RISCV64.CheckpointBlock.Stack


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

abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
abbrev iJalr (lo : BitVec 12)  : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))

theorem auipcfalse {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < (len false), s.mem (base + BitVec.ofNat 64 i) = linkedByte false hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len false) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_auipc m s hBoard hAgree base (len false) (linkedByte false hi lo)
    18 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc hi rfl rfl rfl rfl
  exact ⟨m',st,b,a⟩

theorem jalrfalse {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < (len false), s.mem (base + BitVec.ofNat 64 i) = linkedByte false hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 22)
    (even : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len false) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_jalr m s hBoard hAgree base (len false) (linkedByte false hi lo)
    22 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc lo rfl rfl rfl rfl even
  refine ⟨m',st,b,?_⟩
  change StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with
    pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 }
  rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even]
  exact a

theorem auipctrue {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < (len true), s.mem (base + BitVec.ofNat 64 i) = linkedByte true hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len true) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_auipc m s hBoard hAgree base (len true) (linkedByte true hi lo)
    18 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc hi rfl rfl rfl rfl
  exact ⟨m',st,b,a⟩

theorem jalrtrue {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < (len true), s.mem (base + BitVec.ofNat 64 i) = linkedByte true hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 22)
    (even : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len true) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_jalr m s hBoard hAgree base (len true) (linkedByte true hi lo)
    22 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc lo rfl rfl rfl rfl even
  refine ⟨m',st,b,?_⟩
  change StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with
    pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 }
  rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even]
  exact a



theorem stept30 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 30) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some t30) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t30) := by
  have code : halfAt (linkedByte true hi lo) 30 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc,read16_linked s base true hi lo 30 (by decide) hCode]
    exact code
  have dec := dect30 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported t30).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 t30 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s t30 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) t30 dec hret, hboard', hagree'⟩

theorem stepf30 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 30) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some f30) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f30) := by
  have code : halfAt (linkedByte false hi lo) 30 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc,read16_linked s base false hi lo 30 (by decide) hCode]
    exact code
  have dec := decf30 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f30).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 f30 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s f30 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) f30 dec hret, hboard', hagree'⟩

theorem stept38 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 38) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some t38) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t38) := by
  have code : halfAt (linkedByte true hi lo) 38 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc,read16_linked s base true hi lo 38 (by decide) hCode]
    exact code
  have dec := dect38 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported t38).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 t38 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s t38 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) t38 dec hret, hboard', hagree'⟩

theorem stepf38 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 38) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some f38) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f38) := by
  have code : halfAt (linkedByte false hi lo) 38 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc,read16_linked s base false hi lo 38 (by decide) hCode]
    exact code
  have dec := decf38 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f38).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 f38 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s f38 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) f38 dec hret, hboard', hagree'⟩

theorem stepf10 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 10) :
    ∃ m', stepScalar.run m = .ok (some f10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f10) := by
  have code : halfAt (linkedByte false hi lo) 10 = 0xeb19#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xeb19#16 := by
    rw [hPc,read16_linked s base false hi lo 10 (by decide) hCode]
    exact code
  have dec := decf10 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let imm9 : BitVec 9 := (11#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 14#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f10).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [f10, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 22#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 14#5 ≠ 0#64) then setNextPC next (s.pc + 22#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 14#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 f10 exp (decide (s.reg 14#5 ≠ 0#64)) (s.pc + 22#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 14#5 ≠ 0#64) = true then s.pc + 22#64 else pc' } = cpuStep s f10 := by
    change _ = {s with pc := if s.reg 14#5 ≠ 0#64 then s.pc + 22#64 else (cpuAdvance s 2).pc}
    simp [pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xeb19#16 hw16 (by decide) f10 dec hret, hboard', hagree'⟩

theorem stept10 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 10) :
    ∃ m', stepScalar.run m = .ok (some t10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t10) := by
  have code : halfAt (linkedByte true hi lo) 10 = 0xeb19#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xeb19#16 := by
    rw [hPc,read16_linked s base true hi lo 10 (by decide) hCode]
    exact code
  have dec := dect10 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let imm9 : BitVec 9 := (11#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 14#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported t10).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [t10, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 22#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 14#5 ≠ 0#64) then setNextPC next (s.pc + 22#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 14#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 t10 exp (decide (s.reg 14#5 ≠ 0#64)) (s.pc + 22#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 14#5 ≠ 0#64) = true then s.pc + 22#64 else pc' } = cpuStep s t10 := by
    change _ = {s with pc := if s.reg 14#5 ≠ 0#64 then s.pc + 22#64 else (cpuAdvance s 2).pc}
    simp [pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xeb19#16 hw16 (by decide) t10 dec hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.CheckpointBlock
