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
def blank2Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 380 true (cell a idx+16) 8]


theorem runBlank2 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a.preset 380 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators - idx))
    (g17 : s.reg 17 = addr (cell a idx))
    (g14 : s.reg 14 = addr (2^64-1)) :
    ∃ v t, Ready e a.preset 384 v t ∧
      Segment e u s v t (blank2Log e a idx) ∧
      Wrote s.mem t.mem (cell a idx+16) 8 (0) ∧
      Held e t ∧
      t.reg 15 = addr (a.validators - idx) ∧
      t.reg 17 = addr (cell a idx) ∧
      t.reg 14 = addr (2^64-1) := by
  let s380 := s
  have h380 : Ready e a.preset 380 u s380 := h
  have k380 : Held e s380 := keep
  have b380 : s380.mem = s.mem := rfl
  obtain ⟨u384,s384,h384,p380,r380,wr380⟩ := storeOutput ha h380 (by decide) (by decide)
    0 17 16 (by generalize a.preset = pr; cases pr <;> decide) (decode380 a.preset _ h380.board)
    (cellSpan he en hi (off:=16) (by decide) (by decide)).fit ((cellSpan he en hi (off:=16) (by decide) (by decide)).aligned) (by rw [g17];apply plusAddr (y:=16);omega)
    (cellSpan he en hi (off:=16) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k384 : Held e s384 := fun d hd ne => (r380 _).trans (k380 d hd ne)
  rw [b380] at wr380
  have b384 := wr380
  exact ⟨_,
    _,
    h384,
    p380,
    b384,
    k384,
    (by rw [r380 15, g15]),
    (by rw [r380 17, g17]),
    (by rw [r380 14, g14])⟩

end Lantern.Proofs.RISCV64.StoreCopy
