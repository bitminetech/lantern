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


theorem blockTurn (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos}, Stable m a b → (backend e m a).turnAt b h pos s → ∃ t, (backend e m a).row b (h+48) pos t ∧ (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.turn .riscv64) := by
  intro b s h pos _stable hs
  let s160 := s.cpu
  let u160 := s.sail
  obtain ⟨h160,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨u164,s164,h164,w160,v160,k160,m160⟩ := writeReg h160 (by decide) (by decide)
    (addi 13 13 48) (tailWide (by decide) (by decide)) (decode360 _ _ h160.ready.board)
    (lantern_store_size.retireAddi _ _ h160.ready.agree h160.ready.board 13 13 (48)) rfl 13 (by decide) (addr (a.table+(h+48))) (by
        change cpuPut (cpuAdvance s160 4) 13 (s160.reg 13 + addr 48) = _
        rw [r3,addrPlus,Nat.add_assoc] <;> rfl) rfl
  have dest164 : s164.pc + (-320 : Addr) = e.base + addr 44 := by rw [h164.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u16,s16,h16,w164,k164,m164⟩ := jumpStep h164 (by decide) (by decide)
    (jump (-320)) (tailWide (by decide) (by decide)) (decode364 _ _ h164.ready.board)
    (ProduceInSlashing.retireJump _ _ h164.ready.agree h164.ready.board (-320) (by decide) (h164.ready.even (by decide) (by decide))) 44 rfl (by
      change ({s164 with pc := s164.pc + (-320 : Addr)} : CPU) = _; rw [dest164]) rfl
  exact ⟨⟨u16,s16⟩,⟨h16,
    ((k164 10).trans ((k160 10 (by decide)).trans r0)),
    ((k164 11).trans ((k160 11 (by decide)).trans r1)),
    ((k164 12).trans ((k160 12 (by decide)).trans r2)),
    ((k164 13).trans v160),
    ((k164 5).trans ((k160 5 (by decide)).trans r4)),
    (((m164).trans m160)).trans mem⟩,
    ((w160).join w164)⟩


end Lantern.Proofs.RISCV64.BeaconStateCopy
