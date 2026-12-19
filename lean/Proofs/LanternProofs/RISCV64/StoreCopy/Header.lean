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
def headerLog (e : Env) (a : Args) : List Event := [
    rwEvent e 52 false (a.out) 8,
    quiet e 56]


theorem runHeader (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (small : offsetOf a < 2^64)
    (h : Ready e a.preset 52 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset)) :
    ∃ v t, Ready e a.preset (if a.capacity < offsetOf a then 408 else 60) v t ∧
      Segment e u s v t (headerLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) ∧
      t.reg 13 = addr (a.capacity) := by
  let s52 := s
  have h52 : Ready e a.preset 52 u s52 := h
  have k52 : Held e s52 := keep
  have b52 : s52.mem = s.mem := rfl
  obtain ⟨u56,s56,h56,p52,z52⟩ := load8 h52 (by decide) (by decide)
    13 (by decide) 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (a.out) (headerSpan he).fit (headerSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((headerSpan he).rd q hq))
    (by rw [g12];exact BitVec.add_zero _)
  have x52 : s56.reg 13 = addr (a.capacity) :=
    z52.value.trans (congrArg addr (show readLE s52.mem (a.out) 8 = a.capacity from by rw [b52,orig];exact he.capacity))
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = s.mem := by rw [m52]
  obtain ⟨u60,s60,h60,p56,m56,r56⟩ := jump56 h56 (a.capacity < offsetOf a) (by rw [x52,z52.other 16 (by decide),g16,addrVal (by have := bounds he;omega : a.capacity < 2^64),addrVal small])
  have k60 : Held e s60 := fun d hd ne => (r56 _).trans (k56 d hd ne)
  have b60 : s60.mem = s.mem := by rw [m56];exact b56
  exact ⟨_,
    _,
    h60,
    (p52.join p56),
    b60,
    k60,
    (by rw [r56 10, z52.other 10 (by decide), g10]),
    (by rw [r56 12, z52.other 12 (by decide), g12]),
    (by rw [r56 15, z52.other 15 (by decide), g15]),
    (by rw [r56 16, z52.other 16 (by decide), g16]),
    (by rw [r56 5, z52.other 5 (by decide), g5]),
    (by rw [r56 13, x52])⟩

end Lantern.Proofs.RISCV64.StoreCopy
