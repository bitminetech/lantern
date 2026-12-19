import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Pointers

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

def front (site : Site) (n : Nat) :=
  if n < 32 then baseOf site+52 else baseOf site+4

def rear (site : Site) (n : Nat) :=
  if n = 0 then endOf site else baseOf site+56

theorem runGate (_ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (h : Ready e a.preset (baseOf site) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (front site ((region a site).len - idx)) v t ∧
      Segment e u s v t (gateLog e a site) ∧
      t.mem = s.mem ∧ Held e t ∧
      Keeps s t ∧ Pointers t (region a site) idx := by
  have small : ((region a site).len - idx) < 2^64 := by have := (vld.fits he).2.2;omega
  have step : ∃ v t, Ready e a.preset (front site ((region a site).len - idx)) v t ∧
      Segment e u s v t [quiet e (baseOf site)] ∧ t.mem = s.mem ∧ ∀ j, t.reg j = s.reg j := by
    cases site
    · exact jump92 h _ (by rw [ptr.len,ptr.width,addrVal small];rfl)
    · exact jump208 h _ (by rw [ptr.len,ptr.width,addrVal small];rfl)
    · exact jump312 h _ (by rw [ptr.len,ptr.width,addrVal small];rfl)
  obtain ⟨v,t,h1,p0,m0,eq⟩ := step
  exact ⟨v,t,h1,p0,m0,fun d hd ne => (eq _).trans (keep d hd ne),
    ⟨eq _,eq _,eq _,eq _,eq _,eq _⟩,
    ⟨(eq _).trans ptr.src,(eq _).trans ptr.dst,(eq _).trans ptr.len,(eq _).trans ptr.width⟩⟩

theorem runTail (_ha : admitted e m a) (he : Entry m a)
    (hidx : site = .votes → idx = (region a site).len) (vld : Valid a (region a site)) (h : Ready e a.preset (baseOf site+52) u s) (keep : Held e s)
    (ptr : Pointers s (region a site) idx) :
    ∃ v t, Ready e a.preset (rear site ((region a site).len - idx)) v t ∧
      Segment e u s v t (tailLog e a site) ∧
      t.mem = s.mem ∧ Held e t ∧
      Keeps s t ∧ Pointers t (region a site) idx := by
  have small : ((region a site).len - idx) < 2^64 := by have := (vld.fits he).2.2;omega
  by_cases hv : site = .votes
  · subst site
    have zero : ((region a .votes).len - idx) = 0 := by
      have left : idx = (region a .votes).len := by exact hidx rfl
      omega
    rw [rear,ite_eq_left zero]
    exact ⟨_,_,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,rfl,keep,Keeps.refl,ptr⟩
  have step : ∃ v t, Ready e a.preset (rear site ((region a site).len - idx)) v t ∧
      Segment e u s v t [quiet e (baseOf site+52)] ∧ t.mem = s.mem ∧ ∀ j, t.reg j = s.reg j := by
    cases site
    · exact jump144 h _ (by rw [ptr.len,show s.reg 0 = 0 from rfl];exact addrZero small)
    · exact jump260 h _ (by rw [ptr.len,show s.reg 0 = 0 from rfl];exact addrZero small)
    · contradiction
  obtain ⟨v,t,h1,p0,m0,eq⟩ := step
  exact ⟨v,t,h1,by rw [tailLog,ite_eq_right hv];exact p0,m0,fun d hd ne => (eq _).trans (keep d hd ne),
    ⟨eq _,eq _,eq _,eq _,eq _,eq _⟩,
    ⟨(eq _).trans ptr.src,(eq _).trans ptr.dst,(eq _).trans ptr.len,(eq _).trans ptr.width⟩⟩

end Lantern.Proofs.RISCV64.StoreCopy
