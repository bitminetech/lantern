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
def blank0Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 372 true (cell a idx) 8]


theorem runBlank0 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a.preset 372 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators - idx))
    (g17 : s.reg 17 = addr (cell a idx))
    (g14 : s.reg 14 = addr (2^64-1)) :
    ∃ v t, Ready e a.preset 376 v t ∧
      Segment e u s v t (blank0Log e a idx) ∧
      Wrote s.mem t.mem (cell a idx) 8 (0) ∧
      Held e t ∧
      t.reg 15 = addr (a.validators - idx) ∧
      t.reg 17 = addr (cell a idx) ∧
      t.reg 14 = addr (2^64-1) := by
  let s372 := s
  have h372 : Ready e a.preset 372 u s372 := h
  have k372 : Held e s372 := keep
  have b372 : s372.mem = s.mem := rfl
  obtain ⟨u376,s376,h376,p372,r372,wr372⟩ := storeOutput ha h372 (by decide) (by decide)
    0 17 0 (by generalize a.preset = pr; cases pr <;> decide) (decode372 a.preset _ h372.board)
    (cellSpan he en hi (off:=0) (by decide) (by decide)).fit ((cellSpan he en hi (off:=0) (by decide) (by decide)).aligned) (by rw [g17];exact BitVec.add_zero _)
    (cellSpan he en hi (off:=0) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k376 : Held e s376 := fun d hd ne => (r372 _).trans (k372 d hd ne)
  rw [b372] at wr372
  have b376 := wr372
  exact ⟨_,
    _,
    h376,
    p372,
    b376,
    k376,
    (by rw [r372 15, g15]),
    (by rw [r372 17, g17]),
    (by rw [r372 14, g14])⟩

end Lantern.Proofs.RISCV64.StoreCopy
