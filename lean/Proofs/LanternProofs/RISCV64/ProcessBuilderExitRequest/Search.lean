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

def searchLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    quiet e 28]


theorem runSearch (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.search idx))
    (_orig : s.mem = m)
    (h : Ready e a.preset 28 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.size - idx))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset (if idx = a.size then 300 else 32) v t ∧
      Segment e u s v t (searchLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.size - idx) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) := by
  let s28 := s
  have h28 : Ready e a.preset 28 u s28 := h
  have k28 : Held e s28 := keep
  have b28 : s28.mem = s.mem := rfl
  have hi : idx ≤ a.size := hp
  obtain ⟨u32,s32,h32,p28,m28,r28⟩ := jump28 h28 (idx = a.size) (by rw [g13,show s28.reg 0 = 0 from rfl];exact (addrZero (d:=a.size - idx) (by have := bounds he;omega)).trans (by omega))
  have k32 : Held e s32 := fun d hd ne => (r28 _).trans (k28 d hd ne)
  have b32 : s32.mem = s.mem := by rw [m28]
  exact ⟨_,
    _,
    h32,
    p28,
    b32,
    k32,
    (by rw [r28 10, g10]),
    (by rw [r28 11, g11]),
    (by rw [r28 12, g12]),
    (by rw [r28 13, g13]),
    (by rw [r28 14, g14]),
    (by rw [r28 15, g15]),
    (by rw [r28 16, g16])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
