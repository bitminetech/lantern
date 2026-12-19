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

def hitLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    quiet e 68]


theorem runHit (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.hit idx))
    (_orig : s.mem = m)
    (h : Ready e a.preset 68 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (_g13 : s.reg 13 = addr (a.size - idx))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset 88 v t ∧
      Segment e u s v t (hitLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) := by
  let s68 := s
  have h68 : Ready e a.preset 68 u s68 := h
  have k68 : Held e s68 := keep
  have b68 : s68.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u72,s72,h72,p68,m68,r68⟩ := jump68 h68
  have k72 : Held e s72 := fun d hd ne => (r68 _).trans (k68 d hd ne)
  have b72 : s72.mem = s.mem := by rw [m68]
  exact ⟨_,
    _,
    h72,
    p68,
    b72,
    k72,
    (by rw [r68 10, g10]),
    (by rw [r68 11, g11]),
    (by rw [r68 12, g12]),
    (by rw [r68 14, g14]),
    (by rw [r68 15, g15]),
    (by rw [r68 16, g16])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
