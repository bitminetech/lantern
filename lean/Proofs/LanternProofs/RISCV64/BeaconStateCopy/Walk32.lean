import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Step32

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

private theorem branchEven {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



theorem walk32 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (fit : idx+n*32 ≤ len) (last : len < idx+n*32+32)
    (al : idx%8 = 0) (h : Live e m a 172 u s) (pt : Pointers s src dst len idx)
    (width : s.reg 14 = addr 32) :
    ∃ v t, Live e m a 172 v t ∧ Segment e u s v t ((series (fun i => bulk src dst i .riscv64) 32 idx n).map (observe e)) ∧
      Moved s.mem t.mem (src + idx) (dst + idx) (n*32) ∧ Kept s t ∧
      Pointers t src dst len (idx+n*32) ∧ t.reg 14 = addr 32 := by
  induction n generalizing idx u s with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at last
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,Moved.empty ..,Kept.refl,pt,width⟩
  | succ n ih =>
    have hi : idx+32 ≤ len := by omega

    obtain ⟨u1,s1,h1,p1,m1,k1,r1,w1⟩ := take32 ha he v hi al h pt width
    obtain ⟨v2,t,h2,p2,m2,k2,r2,w2⟩ :=
      ih (idx:=idx+32) (by omega) (by omega) (by omega) h1 r1 w1
    have mv := v.join he (i:=idx) (n:=32) (k:=n*32) (by omega) m1 m2
    rw [show 32+n*32 = (n+1)*32 by omega] at mv
    rw [show idx+32+n*32 = idx+(n+1)*32 by omega] at r2
    rw [series,List.map_append]
    exact ⟨v2,t,h2,p1.join p2,mv,k1.trans k2,r2,w2⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
