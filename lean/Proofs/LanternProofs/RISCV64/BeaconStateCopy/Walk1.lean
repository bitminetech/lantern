import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Step1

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



theorem walk1 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (fit : idx+n*1 ≤ len) (last : len < idx+n*1+1)
    (h : Live e m a (if idx+1 ≤ len then 260 else 284) u s) (pt : Pointers s src dst len idx)
    :
    ∃ v t, Live e m a 284 v t ∧ Segment e u s v t ((series (fun i => byteStep src dst i .riscv64) 1 idx n).map (observe e)) ∧
      Moved s.mem t.mem (src + idx) (dst + idx) (n*1) ∧ Kept s t ∧
      Pointers t src dst len (idx+n*1) := by
  induction n generalizing idx u s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,Moved.empty ..,Kept.refl,pt⟩
  | succ n ih =>
    have hi : idx+1 ≤ len := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨u1,s1,h1,p1,m1,k1,r1⟩ := take1 ha he v hi h pt
    obtain ⟨v2,t,h2,p2,m2,k2,r2⟩ :=
      ih (idx:=idx+1) (by omega) (by omega) h1 r1
    have mv := v.join he (i:=idx) (n:=1) (k:=n*1) (by omega) m1 m2
    rw [show 1+n*1 = (n+1)*1 by omega] at mv
    rw [show idx+1+n*1 = idx+(n+1)*1 by omega] at r2
    rw [series,List.map_append]
    exact ⟨v2,t,h2,p1.join p2,mv,k1.trans k2,r2⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
