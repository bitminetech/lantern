import LanternProofs.ARM64.BeaconStateCopy.Step8

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


theorem walk8 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (fit : idx+n*8 ≤ len) (last : len < idx+n*8+8)
    (h : Ready e m a (if idx+8 ≤ len then 56 else 63) s) (pt : Pointers s src dst len idx)
    :
    ∃ t, Ready e m a 63 t ∧ Prefix e s t (series (fun i => Lantern.Proofs.BeaconStateCopy.word src dst i .arm64) 8 idx n) ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) (n*8) ∧ Kept s t ∧
      Pointers t src dst len (idx+n*8) := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    exact ⟨s,h,fun _ _ w => w,Moved.empty ..,Kept.refl,pt⟩
  | succ n ih =>
    have hi : idx+8 ≤ len := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,m1,k1,r1⟩ := take8 ha he v hi h pt
    obtain ⟨t,h2,p2,m2,k2,r2⟩ :=
      ih (idx:=idx+8) (by omega) (by omega) h1 r1
    have mv := v.join he (i:=idx) (n:=8) (k:=n*8) (by omega) m1 m2
    rw [show 8+n*8 = (n+1)*8 by omega] at mv
    rw [show idx+8+n*8 = idx+(n+1)*8 by omega] at r2
    rw [series]
    exact ⟨t,h2,p1.join p2,mv,k1.trans k2,r2⟩

end Lantern.ARM64.BeaconStateCopy
