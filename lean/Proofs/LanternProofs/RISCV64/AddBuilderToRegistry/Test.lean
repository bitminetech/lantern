import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 32]


theorem runTest (_ha : admitted e m a)
    (hn : n < 2^64)
    (h : Ready e a.preset 32 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g17 : s.reg 17 = addr (field a))
    (g5 : s.reg 5 = addr (pos a idx))
    (g16 : s.reg 16 = addr (now m a))
    (g6 : s.reg 6 = addr (n)) :
    ∃ v t, Ready e a.preset (if n = 0 then 64 else 36) v t ∧
      Segment e u s v t (testLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 17 = addr (field a) ∧
      t.reg 5 = addr (pos a idx) ∧
      t.reg 16 = addr (now m a) ∧
      t.reg 6 = addr (n) := by
  let s32 := s
  have h32 : Ready e a.preset 32 u s32 := h
  have k32 : Held e s32 := keep
  have b32 : s32.mem = m := orig
  obtain ⟨u36,s36,h36,p32,m32,r32⟩ := jump32 h32 (n = 0) (by rw [g6,show s32.reg 0 = 0 from rfl];exact addrZero hn)
  have k36 : Held e s36 := fun d hd ne => (r32 _).trans (k32 d hd ne)
  have b36 : s36.mem = m := by rw [m32];exact b32
  exact ⟨_,
    _,
    h36,
    p32,
    b36,
    k36,
    (by rw [r32 10, g10]),
    (by rw [r32 11, g11]),
    (by rw [r32 12, g12]),
    (by rw [r32 13, g13]),
    (by rw [r32 14, g14]),
    (by rw [r32 15, g15]),
    (by rw [r32 17, g17]),
    (by rw [r32 5, g5]),
    (by rw [r32 16, g16]),
    (by rw [r32 6, g6])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
