import LanternProofs.RISCV64.StorePrune.MoveOps

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


structure Piece (e : Setup) (a : Args) (s t : Final) (xs : List Event) (n : Nat) : Prop where
  run : Segment e s.sail s.cpu t.sail t.cpu xs
  valid : Safe e a xs
  cost : xs.length ≤ n
  unchanged : ∀ q, ¬Writable a q → bytes t q = bytes s q

theorem Piece.join {u : Final} {xs ys : List Event}
    (x : Piece e a s t xs n) (y : Piece e a t u ys k) :
    Piece e a s u (xs++ys) (n+k) :=
  ⟨x.run.join y.run,x.valid.join y.valid,by rw [List.length_append];exact Nat.add_le_add x.cost y.cost,
   fun q nw => (y.unchanged q nw).trans (x.unchanged q nw)⟩

theorem Piece.relax {xs : List Event}
    (x : Piece e a s t xs n) (lt : n ≤ k) : Piece e a s t xs k :=
  {x with cost := Nat.le_trans x.cost lt}

def Linked (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : Final) :=
  At e 262 s ∧
  s.cpu.reg 9 = addr (a.store) ∧
  s.cpu.reg 19 = addr (a.blocks) ∧
  s.cpu.reg 18 = addr (table a) ∧
  s.cpu.reg 21 = addr (base a) ∧
  s.cpu.reg 31 = addr (stride a.preset) ∧
  s.cpu.reg 20 = addr (f) ∧
  s.cpu.reg 22 = addr (i) ∧
  s.cpu.reg 23 = addr (rank m a f a.blocks) ∧
  s.cpu.reg 7 = addr (row a j) ∧
  s.cpu.reg 28 = addr (parentIndex m a f i) ∧
  s.cpu.reg 6 = addr (row a i)

def Paired (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : Final) :=
  At e (if i = j then 308 else 282) s ∧
  s.cpu.reg 9 = addr (a.store) ∧
  s.cpu.reg 19 = addr (a.blocks) ∧
  s.cpu.reg 18 = addr (table a) ∧
  s.cpu.reg 21 = addr (base a) ∧
  s.cpu.reg 31 = addr (stride a.preset) ∧
  s.cpu.reg 20 = addr (f) ∧
  s.cpu.reg 22 = addr (i) ∧
  s.cpu.reg 23 = addr (rank m a f a.blocks) ∧
  s.cpu.reg 7 = addr (row a j) ∧
  s.cpu.reg 28 = addr (parentIndex m a f i) ∧
  s.cpu.reg 12 = addr (payloadIndex m a f i) ∧
  s.cpu.reg 6 = addr (row a i)

def Cursor (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j k n : Nat) (s : Final) :=
  At e 290 s ∧
  s.cpu.reg 9 = addr (a.store) ∧
  s.cpu.reg 19 = addr (a.blocks) ∧
  s.cpu.reg 18 = addr (table a) ∧
  s.cpu.reg 21 = addr (base a) ∧
  s.cpu.reg 31 = addr (stride a.preset) ∧
  s.cpu.reg 20 = addr (f) ∧
  s.cpu.reg 22 = addr (i) ∧
  s.cpu.reg 23 = addr (rank m a f a.blocks) ∧
  s.cpu.reg 7 = addr (row a j) ∧
  s.cpu.reg 28 = addr (parentIndex m a f i) ∧
  s.cpu.reg 12 = addr (payloadIndex m a f i) ∧
  s.cpu.reg 30 = addr (row a i+8*k) ∧
  s.cpu.reg 16 = addr (row a j+8*k) ∧
  s.cpu.reg 29 = addr (n)

def Fixed (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : Final) :=
  At e 308 s ∧
  s.cpu.reg 9 = addr (a.store) ∧
  s.cpu.reg 19 = addr (a.blocks) ∧
  s.cpu.reg 18 = addr (table a) ∧
  s.cpu.reg 21 = addr (base a) ∧
  s.cpu.reg 31 = addr (stride a.preset) ∧
  s.cpu.reg 20 = addr (f) ∧
  s.cpu.reg 22 = addr (i) ∧
  s.cpu.reg 23 = addr (rank m a f a.blocks) ∧
  s.cpu.reg 7 = addr (row a j) ∧
  s.cpu.reg 28 = addr (parentIndex m a f i) ∧
  s.cpu.reg 12 = addr (payloadIndex m a f i)

end Lantern.Proofs.RISCV64.StorePrune
