import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Basic
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def beforeLog (e : Env) (_a : Args) := [quiet e 20]

theorem runBefore (_ha : admitted e m a) (_he : Entry m a) (w : Words)
    (h : Ready e a.preset 20 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store)
    (g12 : s.reg 12 = addr a.verdict)
    (g13 : s.reg 13 = addr (w 53))
    (g14 : s.reg 14 = addr (w 2))
    (g15 : s.reg 15 = addr (w 1))
    (g16 : s.reg 16 = addr (w 52)) :
    ∃ v t, Ready e a.preset (if w 1 < w 2 then 184 else 24) v t ∧
      Segment e u s v t (beforeLog e a) ∧
      Bank m a t.mem (w) ∧
      Held e t ∧
      t.mem = s.mem ∧
      t.reg 10 = addr a.store ∧
      t.reg 12 = addr a.verdict ∧
      t.reg 13 = addr (w 53) ∧
      t.reg 14 = addr (w 2) ∧
      t.reg 15 = addr (w 1) ∧
      t.reg 16 = addr (w 52) := by
  let s20 := s
  have h20 : Ready e a.preset 20 u s20 := h
  have k20 : Held e s20 := keep
  have b20 : Bank m a s20.mem (w) := bank
  obtain ⟨u24,s24,h24,p20,m20,r20⟩ := jump20 h20 (w 1 < w 2)
    (by rw [g15,g14,val (bound (i:=1) bank (by decide)),val (bound (i:=2) bank (by decide))])
  have k24 : Held e s24 := fun d hd ne => (r20 _).trans (k20 d hd ne)
  have b24 : Bank m a s24.mem (w) := by rw [m20]; exact b20
  exact ⟨_,
    _,
    h24,
    p20,
    b24,
    k24,
    by rw [m20],
    (by rw [r20 10, g10]),
    (by rw [r20 12, g12]),
    (by rw [r20 13, g13]),
    (by rw [r20 14, g14]),
    (by rw [r20 15, g15]),
    (by rw [r20 16, g16])⟩

end Lantern.Proofs.RISCV64.OnTick
