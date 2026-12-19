import LanternProofs.RISCV64.UpgradeSize.Byte

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

def charge (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pos i n : Nat) (s : Final) : Prop :=
    Live e m a (if a.other = 0 then 252 else 208) s.sail s.cpu ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 29 = addr (a.item i) ∧
    s.cpu.reg 28 = addr n ∧
    (a.other ≠ 0 → s.cpu.reg 6 = addr (a.pay i)) ∧
    (a.other ≠ 0 → s.cpu.reg 16 = addr a.threshold) ∧
    s.cpu.mem = m

def inspected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pos i n : Nat) (s : Final) :=
  if a.queued i then charge e m a pos i n s else (backend e m a).advanceAt pos i n s

theorem boundedCount (he : Entry m a) {i n : Nat} (h : i+(n+1) = a.count) :
    n+1 < cap := by
  have ne : a.field ≠ 0 := by intro eq;have := he.source.empty eq;omega
  have q : a.count < cap := he.source.length ne ▸ SaturatingSub.u64At_lt m _
  omega

theorem actBound (he : Entry m a) {i : Nat} (hz : a.other ≠ 0) (lt : i < a.count) :
    (a.record i).activation < cap :=
  he.source.activation hz i lt ▸ SaturatingSub.u64At_lt m _

theorem amountBound (he : Entry m a) {i : Nat} (hz : a.other ≠ 0) (lt : i < a.count) :
    (a.record i).balance < cap :=
  he.source.balance hz i lt ▸ SaturatingSub.u64At_lt m _

theorem thresholdBound (a : Args) : a.threshold < cap := by
  unfold Args.threshold
  split
  · exact UInt64.toNat_lt _
  · decide

theorem activeEq (x : Nat) (lt : x < cap) :
    addr x = 18446744073709551615 ↔ x = 18446744073709551615 := by
  constructor
  · intro h;have := addrNat lt;rw [h] at this;exact this.symm
  · intro h;rw [h];rfl

theorem byteNe (x v : BitVec 8) :
    x.zeroExtend 64 ≠ v.zeroExtend 64 ↔ x ≠ v := by
  constructor
  · intro h e;exact h (congrArg _ e)
  · intro h eq;apply h
    have := congrArg (fun s : BitVec 64 => s.setWidth 8) eq
    simpa [BitVec.zeroExtend] using this

theorem subNeWord (x y : BitVec 64) : x-y ≠ 0 ↔ x ≠ y := by bv_omega

end Lantern.Proofs.RISCV64.UpgradeSize
