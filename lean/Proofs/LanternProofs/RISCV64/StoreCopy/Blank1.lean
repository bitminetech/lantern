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
def blank1Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 376 true (cell a idx+8) 8]


theorem runBlank1 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a.preset 376 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators - idx))
    (g17 : s.reg 17 = addr (cell a idx))
    (g14 : s.reg 14 = addr (2^64-1)) :
    ∃ v t, Ready e a.preset 380 v t ∧
      Segment e u s v t (blank1Log e a idx) ∧
      Wrote s.mem t.mem (cell a idx+8) 8 (2^64-1) ∧
      Held e t ∧
      t.reg 15 = addr (a.validators - idx) ∧
      t.reg 17 = addr (cell a idx) ∧
      t.reg 14 = addr (2^64-1) := by
  let s376 := s
  have h376 : Ready e a.preset 376 u s376 := h
  have k376 : Held e s376 := keep
  have b376 : s376.mem = s.mem := rfl
  obtain ⟨u380,s380,h380,p376,r376,wr376⟩ := storeOutput ha h376 (by decide) (by decide)
    14 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode376 a.preset _ h376.board)
    (cellSpan he en hi (off:=8) (by decide) (by decide)).fit ((cellSpan he en hi (off:=8) (by decide) (by decide)).aligned) (by rw [g17];apply plusAddr (y:=8);omega)
    (cellSpan he en hi (off:=8) (by decide) (by decide)).wr (x:=2^64-1) g14 (by decide)
  have k380 : Held e s380 := fun d hd ne => (r376 _).trans (k376 d hd ne)
  rw [b376] at wr376
  have b380 := wr376
  exact ⟨_,
    _,
    h380,
    p376,
    b380,
    k380,
    (by rw [r376 15, g15]),
    (by rw [r376 17, g17]),
    (by rw [r376 14, g14])⟩

end Lantern.Proofs.RISCV64.StoreCopy
