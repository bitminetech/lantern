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
def blank3Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 384 true (cell a idx+24) 8]


theorem runBlank3 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a.preset 384 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators - idx))
    (g17 : s.reg 17 = addr (cell a idx))
    (g14 : s.reg 14 = addr (2^64-1)) :
    ∃ v t, Ready e a.preset 388 v t ∧
      Segment e u s v t (blank3Log e a idx) ∧
      Wrote s.mem t.mem (cell a idx+24) 8 (0) ∧
      Held e t ∧
      t.reg 15 = addr (a.validators - idx) ∧
      t.reg 17 = addr (cell a idx) ∧
      t.reg 14 = addr (2^64-1) := by
  let s384 := s
  have h384 : Ready e a.preset 384 u s384 := h
  have k384 : Held e s384 := keep
  have b384 : s384.mem = s.mem := rfl
  obtain ⟨u388,s388,h388,p384,r384,wr384⟩ := storeOutput ha h384 (by decide) (by decide)
    0 17 24 (by generalize a.preset = pr; cases pr <;> decide) (decode384 a.preset _ h384.board)
    (cellSpan he en hi (off:=24) (by decide) (by decide)).fit ((cellSpan he en hi (off:=24) (by decide) (by decide)).aligned) (by rw [g17];apply plusAddr (y:=24);omega)
    (cellSpan he en hi (off:=24) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k388 : Held e s388 := fun d hd ne => (r384 _).trans (k384 d hd ne)
  rw [b384] at wr384
  have b388 := wr384
  exact ⟨_,
    _,
    h388,
    p384,
    b388,
    k388,
    (by rw [r384 15, g15]),
    (by rw [r384 17, g17]),
    (by rw [r384 14, g14])⟩

end Lantern.Proofs.RISCV64.StoreCopy
