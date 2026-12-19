import LanternProofs.RISCV64.BeaconStateCopy.Start

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


theorem blockAdd (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos} {z : Part}, Stable m a b → pos < cap → z.allotted+7 < cap → (backend e m a).round b h pos z s →
    ∃ t, (if pos+z.space < cap then (backend e m a).turnAt b h (pos+z.space) t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (advance .riscv64) := by
  intro b s h pos z _stable hp good hs
  let s144 := s.cpu
  let u144 := s.sail
  obtain ⟨h144,r0,r1,r2,r3,r4,r5,mem⟩ := hs
  obtain ⟨u148,s148,h148,w144,v144,k144,m144⟩ := writeReg h144 (by decide) (by decide)
    (shift 6 6 3 .SRLI) (tailWide (by decide) (by decide)) (decode344 _ _ h144.ready.board)
    (lantern_store_size.retireSrl _ _ h144.ready.agree h144.ready.board 6 6 3) rfl 6 (by decide) (addr (z.allotted+7) >>> 3) (by
        change cpuPut (cpuAdvance s144 4) 6 (s144.reg 6 >>> 3) = _
        rw [r5] <;> rfl) rfl
  obtain ⟨u152,s152,h152,w148,v148,k148,m148⟩ := writeReg h148 (by decide) (by decide)
    (shift 6 6 3 .SLLI) (tailWide (by decide) (by decide)) (decode348 _ _ h148.ready.board)
    (lantern_store_size.retireSll _ _ h148.ready.agree h148.ready.board 6 6 3) rfl 6 (by decide) (addr z.space) (by
        change cpuPut (cpuAdvance s148 4) 6 (s148.reg 6 <<< 3) = _
        rw [v144,rounded _ good] <;> rfl) rfl
  obtain ⟨u156,s156,h156,w152,v152,k152,m152⟩ := writeReg h152 (by decide) (by decide)
    (alu 5 5 6 .ADD) (tailWide (by decide) (by decide)) (decode352 _ _ h152.ready.board)
    (lantern_store_size.retireAdd _ _ h152.ready.agree h152.ready.board 5 5 6) rfl 5 (by decide) (addr (pos+z.space)) (by
        change cpuPut (cpuAdvance s152 4) 5 (s152.reg 5 + s152.reg 6) = _
        rw [((k148 5 (by decide)).trans ((k144 5 (by decide)).trans r4)),v148,addrPlus] <;> rfl) rfl
  have test : (s156.reg 5).toNat < (s156.reg 6).toNat ↔ cap ≤ pos+z.space := by
    rw [v152,((k152 6 (by decide)).trans v148),← addrPlus,addrNat (spaceLt good)]
    exact sumOver _ _ hp (spaceLt good)
  by_cases hz : pos+z.space < cap
  · simp only [ite_eq_left hz]
    obtain ⟨u160,s160,h160,w156,k156,m156⟩ := jumpStep h156 (by decide) (by decide)
      (br 5 6 (36) .BLTU) (tailWide (by decide) (by decide)) (decode356 _ _ h156.ready.board)
      (lantern_store_size.retireBltu _ _ h156.ready.agree h156.ready.board 5 6 (36) (by apply access0_of_mod2; change (s156.pc + addr 36).toNat%2 = 0;rw [h156.ready.pc,BitVec.add_assoc,addrPlus,pcNat h156.ready.code (by decide)];have := h156.ready.code.aligned;omega)) 360 rfl (by
        change (if decide ((s156.reg 5).toNat < (s156.reg 6).toNat) then ({s156 with pc := s156.pc + (36 : Addr)} : CPU) else cpuAdvance s156 4) = _
        simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s156.pc + 4#64 = e.base + addr 360 := advanceAt h156.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u160,s160⟩,⟨h160,
      ((k156 10).trans ((k152 10 (by decide)).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans r0)))),
      ((k156 11).trans ((k152 11 (by decide)).trans ((k148 11 (by decide)).trans ((k144 11 (by decide)).trans r1)))),
      ((k156 12).trans ((k152 12 (by decide)).trans ((k148 12 (by decide)).trans ((k144 12 (by decide)).trans r2)))),
      ((k156 13).trans ((k152 13 (by decide)).trans ((k148 13 (by decide)).trans ((k144 13 (by decide)).trans r3)))),
      ((k156 5).trans v152),
      (((m156).trans ((m152).trans ((m148).trans m144)))).trans mem⟩,
      ((w144).join ((w148).join ((w152).join w156)))⟩
  · simp only [ite_eq_right hz]
    have dest156 : s156.pc + (36 : Addr) = e.base + addr 392 := by rw [h156.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u180,s180,h180,w156,k156,m156⟩ := jumpStep h156 (by decide) (by decide)
      (br 5 6 (36) .BLTU) (tailWide (by decide) (by decide)) (decode356 _ _ h156.ready.board)
      (lantern_store_size.retireBltu _ _ h156.ready.agree h156.ready.board 5 6 (36) (by apply access0_of_mod2; change (s156.pc + addr 36).toNat%2 = 0;rw [h156.ready.pc,BitVec.add_assoc,addrPlus,pcNat h156.ready.code (by decide)];have := h156.ready.code.aligned;omega)) 392 rfl (by
        change (if decide ((s156.reg 5).toNat < (s156.reg 6).toNat) then ({s156 with pc := s156.pc + (36 : Addr)} : CPU) else cpuAdvance s156 4) = _
        simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
        rw [dest156]) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
      (((m156).trans ((m152).trans ((m148).trans m144)))).trans mem⟩,
      ((w144).join ((w148).join ((w152).join w156)))⟩


end Lantern.Proofs.RISCV64.BeaconStateCopy
