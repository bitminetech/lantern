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

def balanceLog (e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : List Event := [
    quiet e 272]


theorem runBalance (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.balance idx acc))
    (_orig : s.mem = m)
    (h : Ready e a.preset 272 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if acc ≠ 0 then 300 else 276) v t ∧
      Segment e u s v t (balanceLog e a idx acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) := by
  let s272 := s
  have h272 : Ready e a.preset 272 u s272 := h
  have k272 : Held e s272 := keep
  have b272 : s272.mem = s.mem := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  obtain ⟨u276,s276,h276,p272,m272,r272⟩ := jump272 h272 (acc ≠ 0) (by rw [g17,show s272.reg 0 = 0 from rfl];exact not_congr (addrZero small))
  have k276 : Held e s276 := fun d hd ne => (r272 _).trans (k272 d hd ne)
  have b276 : s276.mem = s.mem := by rw [m272]
  exact ⟨_,
    _,
    h276,
    p272,
    b276,
    k276,
    (by rw [r272 10, g10]),
    (by rw [r272 12, g12]),
    (by rw [r272 14, g14]),
    (by rw [r272 15, g15])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
