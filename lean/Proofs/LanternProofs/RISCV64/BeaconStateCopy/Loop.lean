import LanternProofs.RISCV64.BeaconStateCopy.SingleWord
import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Pairs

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



open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

theorem addrEven {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



structure Kept (s t : CPU) : Prop where
  r10 : t.reg 10 = s.reg 10
  r11 : t.reg 11 = s.reg 11
  r12 : t.reg 12 = s.reg 12
  r13 : t.reg 13 = s.reg 13
  r5 : t.reg 5 = s.reg 5
  r7 : t.reg 7 = s.reg 7

theorem Kept.refl : Kept s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Kept.trans {b : CPU} (k : Kept s t) (l : Kept t b) : Kept s b :=
  ⟨l.r10.trans k.r10,l.r11.trans k.r11,l.r12.trans k.r12,l.r13.trans k.r13,l.r5.trans k.r5,l.r7.trans k.r7⟩

structure Pointers (s : CPU) (src dst len idx : Nat) : Prop where
  srcReg : s.reg 15 = addr (src + idx)
  dstReg : s.reg 16 = addr (dst + idx)
  count : s.reg 17 = addr (len - idx)


theorem tinyMove (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+1 ≤ len) (h : Live e m a 260 u s)
    (rs : s.reg 15 = addr (src + idx)) (rd : s.reg 16 = addr (dst + idx)) :
    ∃ v t, Live e m a 268 v t ∧ Segment e u s v t [byteEv e 260 false (src + idx),byteEv e 264 true (dst + idx)] ∧
      Moved s.mem t.mem (src + idx) (dst + idx) 1 ∧
      ∀ j : Reg, j ≠ 28 → j ≠ 29 → j ≠ 30 → j ≠ 31 → t.reg j = s.reg j := by
  have g := source (p:=src + idx) (n:=1) v he (by omega) (by omega)
  have d := dest (p:=dst + idx) (n:=1) v he (by omega) (by omega)
  obtain ⟨u1,s1,h1,p1,v1,k1,m1⟩ := loadOne ha h g rs
  obtain ⟨u2,s2,h2,p2,k2,v2,m2⟩ := storeOne ha h1 d ((k1 _ (by decide)).trans rd)
  refine ⟨u2,s2,h2,p1.join p2,⟨?_,fun q nq => (m2 q nq).trans (by rw [m1])⟩,
    fun j hj _ _ _ => (k2 j).trans (k1 j hj)⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  simp only [Nat.add_zero,v2,v1,BitVec.zeroExtend]
  simp

end Lantern.Proofs.RISCV64.BeaconStateCopy
