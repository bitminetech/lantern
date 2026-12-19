import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.BulkStep

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

variable {site : Site}

theorem walkBulk (ha : admitted e m a) (he : Entry m a) (vld : Valid a (region a site))
    (fuel : idx+n*32+(region a site).len%32 = (region a site).len) (al : idx%8 = 0)
    (h : Ready e a.preset (front site ((region a site).len-(idx))) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (baseOf site+52) v t ∧
      Segment e u s v t (eventsLog e a (chunks 32 site n idx)) ∧
      Moved s.mem t.mem ((region a site).src + idx) ((region a site).dst + idx) (n*32) ∧
      Held e t ∧
      Keeps s t ∧
      Pointers t (region a site) (idx+n*32) := by
  induction n generalizing idx u s with
  | zero =>
    have z : (region a site).len - idx < 32 := by omega
    rw [front,ite_eq_left z] at h
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,Moved.empty ..,keep,Keeps.refl,ptr⟩
  | succ n ih =>
    have hi : idx+32 ≤ (region a site).len := by omega
    rw [front,ite_eq_right (by omega)] at h
    obtain ⟨u1,s1,h1,p1,m1,k1,r1,t1⟩ :=
      runBulk ha he vld hi al h keep ptr
    obtain ⟨v,t,h2,p2,m2,k2,r2,t2⟩ :=
      ih (idx:=idx+32) (by omega) (by omega) h1 k1 t1
    have mv := vld.join he (i:=idx) (n:=32) (k:=n*32) (by omega) m1 m2
    rw [show 32+n*32 = (n+1)*32 by omega] at mv
    rw [show idx+32+n*32 = idx+(n+1)*32 by omega] at t2
    exact ⟨v,t,h2,p1.join p2,mv,k2,r1.trans r2,t2⟩

end Lantern.Proofs.RISCV64.StoreCopy
