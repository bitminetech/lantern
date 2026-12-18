import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def goodLog (e : Env) (_a : Args) := [entry e 254 i254]
def goodData (_e : Env) (_a : Args) : List DataAccess := []

theorem runGood (ha : admitted e m a) (_he : Entry m a) (w : Words)
    (h : Ready e a s 254) (bank : Bank m a s.mem.read (w)) :
    ∃ t, Ready e a t 256 ∧
      Segment e s t (goodLog e a) (goodData e a) ∧
      Bank m a t.mem.read (w) ∧
      t.regs.get .rax = addr 0 := by
  let s254 := s
  have h254 : Ready e a s254 254 := h
  have b254 : Bank m a s254.mem.read (w) := bank
  generalize st254 : step i254 s254 = s256
  obtain ⟨pc254,l254,df254,m254,d254,r254⟩ := exec254 h254.live st254.symm
  have p254 := single ha h254 i254 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st254.symm (xs:=[]) rfl
  have h256 : Ready e a s256 256 := h254.move pc254 l254 df254 m254 .rax (by simp [sysvCalleeSaved])
    r254 (by rw [r254 _ (by decide)];exact h254.slot)
  have x254 : s256.regs.get .rax = addr 0 := by exact d254
  have b256 : Bank m a s256.mem.read (w) := by rw [m254]; exact b254
  exact ⟨_,
    h256,
    p254,
    b256,
    x254⟩

end Lantern.Proofs.X86_64.OnTick
