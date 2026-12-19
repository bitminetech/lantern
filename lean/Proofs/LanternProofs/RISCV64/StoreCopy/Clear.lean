import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Safe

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

theorem clear (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (lo : a.count ≤ idx) (fuel : idx+n = a.validators)
    (prg : Progress m a s.mem idx)
    (h : Ready e a.preset (if idx < a.validators then 372 else 400) u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators - idx))
    (g17 : s.reg 17 = addr (cell a idx))
    (g14 : s.reg 14 = addr (2^64-1)) :
    ∃ v t, Ready e a.preset 400 v t ∧
      Segment e u s v t (eventsLog e a (clearCells n idx)) ∧
      Progress m a t.mem a.validators ∧
      Held e t := by
  induction n generalizing idx u s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    rw [Nat.add_zero] at fuel
    rw [fuel] at prg
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,prg,keep⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_15,v1_17,v1_14⟩ := runBlank0 ha he en hi h keep g15 g17 g14
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_15,v2_17,v2_14⟩ := runBlank1 ha he en hi h1 k1 v1_15 v1_17 v1_14
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_15,v3_17,v3_14⟩ := runBlank2 ha he en hi h2 k2 v2_15 v2_17 v2_14
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_15,v4_17,v4_14⟩ := runBlank3 ha he en hi h3 k3 v3_15 v3_17 v3_14
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_15,v5_17,v5_14⟩ := runNext ha he en hi h4 k4 v4_15 v4_17 v4_14
    have fit : Fits (cell a idx) 32 := by
      have := bounds he
      have := enough en
      unfold Fits cell StoreSize.validatorStride
      omega
    have z := filled fit b1 b2 b3 b4
    have next : Progress m a s5.mem (idx+1) := by
      rw [b5];exact prg.push he en lo hi z.1 z.2
    obtain ⟨u6,s6,h6,p6,b6,k6⟩ := ih (idx:=idx+1) (by omega) (by omega) next h5 k5 v5_15 v5_17 v5_14
    exact ⟨u6,s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,k6⟩

theorem complete (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (prg : Progress m a s.mem a.count)
    (h : Ready e a.preset 364 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators-a.count))
    (g17 : s.reg 17 = addr (cell a a.count)) :
    ∃ v t, Ready e a.preset 400 v t ∧
      Segment e u s v t (eventsLog e a (spare a)) ∧
      Progress m a t.mem a.validators ∧
      Held e t := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_15,v1_17⟩ := runCheck ha he en h keep g15 g17
  rw [spare]
  by_cases done : a.count = a.validators
  · rw [ite_eq_left done] at h1 ⊢
    exact ⟨u1,s1,h1,p1,by rw [b1,← done];exact prg,k1⟩
  rw [ite_eq_right done] at h1 ⊢
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_15,v2_17,v2_14⟩ := runInit ha he h1 k1 v1_15 v1_17
  have next : Progress m a s2.mem a.count := by rw [b2,b1];exact prg
  have lt : a.count < a.validators := by have := en.2.1;omega
  obtain ⟨u3,s3,h3,p3,b3,k3⟩ := clear ha he en (idx:=a.count) (n:=a.validators-a.count)
    (by omega) (by omega) next (by rw [ite_eq_left lt];exact h2) k2 v2_15 v2_17 v2_14
  exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3⟩

end Lantern.Proofs.RISCV64.StoreCopy
