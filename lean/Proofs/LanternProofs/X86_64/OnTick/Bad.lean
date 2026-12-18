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
def badLog (e : Env) (_a : Args) := [entry e 257 i257, entry e 264 i264]
def badData (_e : Env) (a : Args) : List DataAccess := [wr (loc a 0) 8]

theorem runBad (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 257) (bank : Bank m a s.mem.read (w))
    (grdx : s.regs.get .rdx = addr a.verdict) :
    ∃ t, Ready e a t 266 ∧
      Segment e s t (badLog e a) (badData e a) ∧
      Bank m a t.mem.read (set w 0 4) ∧
      Wrote s.mem.read t.mem.read a.verdict 8 4 ∧
      t.regs.get .rax = addr 0 := by
  let s257 := s
  have h257 : Ready e a s257 257 := h
  have b257 : Bank m a s257.mem.read (w) := bank
  generalize st257 : step i257 s257 = s264
  obtain ⟨pc257,l257,df257,m257,r257⟩ := exec257 h257.live st257.symm
  have loc257 : s257.regs.get .rdx = addr (loc a 0) := by rw [grdx];rfl
  rw [loc257] at m257
  have p257 := single ha h257 i257 rfl (by decide) (by decide) st257.symm
    (xs:=[wr (loc a 0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i257,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc257)
  obtain ⟨fr257,data257,same257⟩ := publish (t:=s264) h257.frame (fit he (i:=0) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=4) (by decide) m257
  have wr257 : Wrote s257.mem.read s264.mem.read (loc a 0) 8 4 := ⟨data257.2,same257⟩
  have h264 : Ready e a s264 264 := h257.store pc257 l257 df257 r257 fr257 rfl
  have b264 := b257.put he (i:=0) (by decide) wr257
  generalize st264 : step i264 s264 = s266
  obtain ⟨pc264,l264,df264,m264,d264,r264⟩ := exec264 h264.live st264.symm
  have p264 := single ha h264 i264 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st264.symm (xs:=[]) rfl
  have h266 : Ready e a s266 266 := h264.move pc264 l264 df264 m264 .rax (by simp [sysvCalleeSaved])
    r264 (by rw [r264 _ (by decide)];exact h264.slot)
  have x264 : s266.regs.get .rax = addr 0 := by exact d264
  have b266 : Bank m a s266.mem.read (set (w) 0 4) := by rw [m264]; exact b264
  exact ⟨_,
    h266,
    (p257.join p264),
    b266,
    by rw [m264];exact wr257,
    x264⟩

end Lantern.Proofs.X86_64.OnTick
