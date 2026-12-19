import LanternProofs.StoreResizeArithmetic
import LanternProofs.RISCV64.StoreCopy.CpuLemmas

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
def fixthirdLog (e : Env) (a : Args) : List Event := [
    rwEvent e 188 true (a.out+288) 8]


theorem runFixThird (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a.preset 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset))
    (g30 : s.reg 30 = addr (32))
    (g17 : s.reg 17 = addr (a.out+2224)) :
    ∃ v t, Ready e a.preset 192 v t ∧
      Segment e u s v t (fixthirdLog e a) ∧
      Wrote s.mem t.mem (a.out+288) 8 (a.validators) ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) ∧
      t.reg 30 = addr (32) ∧
      t.reg 17 = addr (a.out+2224) := by
  let s188 := s
  have h188 : Ready e a.preset 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨u192,s192,h192,p188,r188,wr188⟩ := storeOutput ha h188 (by decide) (by decide)
    15 12 288 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board)
    (outSpan he en (off:=288) (by decide) (by decide) (by decide)).fit ((outSpan he en (off:=288) (by decide) (by decide) (by decide)).aligned) (by rw [g12];apply plusAddr (y:=288);omega)
    (outSpan he en (off:=288) (by decide) (by decide) (by decide)).wr (x:=a.validators) g15 (by have := bounds he;omega)
  have k192 : Held e s192 := fun d hd ne => (r188 _).trans (k188 d hd ne)
  rw [b188] at wr188
  have b192 := wr188
  exact ⟨_,
    _,
    h192,
    p188,
    b192,
    k192,
    (by rw [r188 10, g10]),
    (by rw [r188 12, g12]),
    (by rw [r188 15, g15]),
    (by rw [r188 16, g16]),
    (by rw [r188 5, g5]),
    (by rw [r188 30, g30]),
    (by rw [r188 17, g17])⟩

end Lantern.Proofs.RISCV64.StoreCopy
