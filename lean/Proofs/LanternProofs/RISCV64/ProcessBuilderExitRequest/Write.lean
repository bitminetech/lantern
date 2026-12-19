import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def writeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 296 true (record a idx+88) 8]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx))
    (_orig : s.mem = m)
    (h : Ready e a.preset 296 u s)
    (keep : Held e s)
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g5 : s.reg 5 = addr (deadline a)) :
    ∃ v t, Ready e a.preset 300 v t ∧
      Segment e u s v t (writeLog e a idx) ∧
      Wrote s.mem t.mem (record a idx+88) 8 (deadline a) ∧
      Held e t ∧
      t.reg 14 = addr (a.out) := by
  let s296 := s
  have h296 : Ready e a.preset 296 u s296 := h
  have k296 : Held e s296 := keep
  have b296 : s296.mem = s.mem := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  obtain ⟨u300,s300,h300,p296,r296,wr296⟩ := storeOutput ha h296 (by decide) (by decide)
    5 15 88 (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board)
    (exitSpan he hi).fit ((exitSpan he hi).aligned) (by rw [g15];exact plusAddr _ 88 _ rfl)
    (exitSpan he hi).wr (x:=deadline a) g5 small
  have k300 : Held e s300 := fun d hd ne => (r296 _).trans (k296 d hd ne)
  rw [b296] at wr296
  have b300 := wr296
  exact ⟨_,
    _,
    h300,
    p296,
    b300,
    k300,
    (by rw [r296 14, g14])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
