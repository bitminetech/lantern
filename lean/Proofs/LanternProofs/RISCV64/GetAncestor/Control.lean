import LanternProofs.RISCV64.GetAncestor.Stack


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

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

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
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
    (hPc : s.pc = base + BitVec.ofNat 64 24) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len false) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_auipc m s hBoard hAgree base (len false) (linkedByte false hi lo)
    24 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc hi rfl rfl rfl rfl
  exact ⟨m',st,b,a⟩

theorem jalrfalse {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < (len false), s.mem (base + BitVec.ofNat 64 i) = linkedByte false hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 28)
    (even : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len false) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_jalr m s hBoard hAgree base (len false) (linkedByte false hi lo)
    28 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc lo rfl rfl rfl rfl even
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
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len true) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_auipc m s hBoard hAgree base (len true) (linkedByte true hi lo)
    4 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc hi rfl rfl rfl rfl
  exact ⟨m',st,b,a⟩

theorem jalrtrue {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < (len true), s.mem (base + BitVec.ofNat 64 i) = linkedByte true hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 8)
    (even : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base (len true) := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_jalr m s hBoard hAgree base (len true) (linkedByte true hi lo)
    8 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc lo rfl rfl rfl rfl even
  refine ⟨m',st,b,?_⟩
  change StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with
    pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 }
  rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even]
  exact a



theorem stept16 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 16) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some t16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t16) := by
  have code : halfAt (linkedByte true hi lo) 16 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc,read16_linked s base true hi lo 16 (by decide) hCode]
    exact code
  have dec := dect16 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported t16).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 t16 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s t16 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) t16 dec hret, hboard', hagree'⟩

theorem stepf48 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 48) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some f48) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f48) := by
  have code : halfAt (linkedByte false hi lo) 48 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc,read16_linked s base false hi lo 48 (by decide) hCode]
    exact code
  have dec := decf48 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f48).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 f48 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s f48 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) f48 dec hret, hboard', hagree'⟩

theorem stepf32 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 32) :
    ∃ m', stepScalar.run m = .ok (some f32) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f32) := by
  have code : halfAt (linkedByte false hi lo) 32 = 0xe119#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe119#16 := by
    rw [hPc,read16_linked s base false hi lo 32 (by decide) hCode]
    exact code
  have dec := decf32 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let imm9 : BitVec 9 := (3#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f32).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [f32, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 6#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 6#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 f32 exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 6#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 6#64 else pc' } = cpuStep s f32 := by
    change _ = {s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 6#64 else (cpuAdvance s 2).pc}
    simp [pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xe119#16 hw16 (by decide) f32 dec hret, hboard', hagree'⟩

theorem stepf38 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 38) :
    ∃ m', stepScalar.run m = .ok (some f38) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f38) := by
  have code : halfAt (linkedByte false hi lo) 38 = 0xe119#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe119#16 := by
    rw [hPc,read16_linked s base false hi lo 38 (by decide) hCode]
    exact code
  have dec := decf38 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let imm9 : BitVec 9 := (3#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f38).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [f38, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 6#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 6#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 f38 exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 6#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 6#64 else pc' } = cpuStep s f38 := by
    change _ = {s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 6#64 else (cpuAdvance s 2).pc}
    simp [pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xe119#16 hw16 (by decide) f38 dec hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.GetAncestor
