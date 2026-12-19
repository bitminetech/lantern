import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 104]


theorem runTest (_ha : admitted e m a)
    (hn : n < 2^64)
    (h : Ready e a.preset 104 u s) (orig : Bank m a (5 + idx*6) s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (a.first + idx))
    (g12 : s.reg 12 = addr (n))
    (g13 : s.reg 13 = addr (dest a idx))
    (g15 : s.reg 15 = addr (2^40)) :
    ∃ v t, Ready e a.preset (if n = 0 then 176 else 108) v t ∧
      Segment e u s v t (testLog e a) ∧
      Bank m a (5 + idx*6) t.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (a.first + idx) ∧
      t.reg 12 = addr (n) ∧
      t.reg 13 = addr (dest a idx) ∧
      t.reg 15 = addr (2^40) := by
  let s104 := s
  have h104 : Ready e a.preset 104 u s104 := h
  have k104 : Held e s104 := keep
  have b104 : Bank m a (5 + idx*6) s104.mem := orig
  obtain ⟨u108,s108,h108,p104,m104,r104⟩ := jump104 h104 (n = 0) (by rw [g12,show s104.reg 0 = 0 from rfl];exact AddBuilderToRegistry.addrZero hn)
  have k108 : Held e s108 := fun d hd ne => (r104 _).trans (k104 d hd ne)
  have b108 : Bank m a (5 + idx*6) s108.mem := by rw [m104];exact b104
  exact ⟨_,
    _,
    h108,
    p104,
    b108,
    k108,
    (by rw [r104 10, g10]),
    (by rw [r104 11, g11]),
    (by rw [r104 12, g12]),
    (by rw [r104 13, g13]),
    (by rw [r104 15, g15])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
