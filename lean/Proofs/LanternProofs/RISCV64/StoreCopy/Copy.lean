import LanternProofs.RISCV64.StoreCopy.WalkWord
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.WalkBulk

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

theorem runCopy (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (site : Site)
    (h : Ready e a.preset (baseOf site) u s) (keep : Held e s)
    (ptrs : Pointers s (region a site) 0) :
    ∃ v t, Ready e a.preset (endOf site) v t ∧
      Segment e u s v t (eventsLog e a (copyPath 32 a site)) ∧
      Moved s.mem t.mem (region a site).src (region a site).dst (region a site).len ∧
      Held e t ∧
      Keeps s t ∧
      Pointers t (region a site) (region a site).len := by

  have vld := validRegion he en site
  let q := region a site
  obtain ⟨u1,s1,h1,p1,b1,k1,r1,t1⟩ :=
    runGate ha he vld h keep ptrs
  have multiple : q.len%8 = 0 := vld.length
  have eq : q.len = (region a site).len := rfl
  obtain ⟨u2,s2,h2,p2,b2,k2,r2,t2⟩ :=
    walkBulk ha he vld (n:=q.len/32) (idx:=0) (by omega) (by decide) h1 k1 t1

  have no : site = .votes → q.len%32 = 0 := by
    rintro rfl
    change (a.count*32)%32 = 0
    omega
  obtain ⟨u3,s3,h3,p3,b3,k3,r3,t3⟩ :=
    runTail ha he (fun hv => by have := no hv;omega) vld h2 k2 t2
  obtain ⟨v,t,h4,p4,b4,k4,r4,t4⟩ :=
    walkWord ha he vld (n:=q.len%32/8) (idx:=0+q.len/32*32) (by omega) (by omega)
      (fun hv => by have := no hv;omega) h3 k3 t3
  rw [b1] at b2
  rw [b3] at b4
  have mv := vld.join he (i:=0) (n:=q.len/32*32) (k:=q.len%32/8*8) (by omega) b2 b4
  rw [show q.len/32*32+q.len%32/8*8 = (region a site).len by omega] at mv
  rw [show 0+q.len/32*32+q.len%32/8*8 = (region a site).len by omega] at t4
  refine ⟨v,t,h4,?_,mv,k4,r1.trans (r2.trans (r3.trans r4)),t4⟩
  simp only [copyPath,appLog,Nat.zero_add] at p3 p4 ⊢
  exact p1.join (p2.join (p3.join p4))

end Lantern.Proofs.RISCV64.StoreCopy
