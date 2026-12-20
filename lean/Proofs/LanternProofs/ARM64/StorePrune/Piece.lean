import LanternProofs.ARM64.StorePrune.MoveOps

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


structure Piece (e : Setup) (a : Args) (s t : State) (xs : List Event) (n : Nat) : Prop where
  run : Segment e s t xs
  valid : Safe e a xs
  cost : xs.length ≤ n
  unchanged : ∀ q, ¬Writable a q → bytes t q = bytes s q

theorem Piece.join {u : State} {xs ys : List Event}
    (x : Piece e a s t xs n) (y : Piece e a t u ys k) :
    Piece e a s u (xs++ys) (n+k) :=
  ⟨x.run.join y.run,x.valid.join y.valid,by rw [List.length_append];exact Nat.add_le_add x.cost y.cost,
   fun q nw => (y.unchanged q nw).trans (x.unchanged q nw)⟩

theorem Piece.relax {xs : List Event}
    (x : Piece e a s t xs n) (lt : n ≤ k) : Piece e a s t xs k :=
  {x with cost := Nat.le_trans x.cost lt}

def Linked (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : State) :=
  At e 73 s ∧
  get s 19 = addr (a.store) ∧
  get s 21 = addr (a.blocks) ∧
  get s 20 = addr (table a) ∧
  get s 23 = addr (base a) ∧
  get s 26 = addr (stride a.preset) ∧
  get s 22 = addr (f) ∧
  get s 24 = addr (i) ∧
  get s 25 = addr (rank m a f a.blocks) ∧
  get s 11 = addr (row a j) ∧
  get s 13 = addr (parentIndex m a f i) ∧
  get s 10 = addr (row a i)

def Paired (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : State) :=
  At e (if i = j then 86 else 79) s ∧
  get s 19 = addr (a.store) ∧
  get s 21 = addr (a.blocks) ∧
  get s 20 = addr (table a) ∧
  get s 23 = addr (base a) ∧
  get s 26 = addr (stride a.preset) ∧
  get s 22 = addr (f) ∧
  get s 24 = addr (i) ∧
  get s 25 = addr (rank m a f a.blocks) ∧
  get s 11 = addr (row a j) ∧
  get s 13 = addr (parentIndex m a f i) ∧
  get s 12 = addr (payloadIndex m a f i) ∧
  get s 10 = addr (row a i)

def Cursor (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j k n : Nat) (s : State) :=
  At e 82 s ∧
  get s 19 = addr (a.store) ∧
  get s 21 = addr (a.blocks) ∧
  get s 20 = addr (table a) ∧
  get s 23 = addr (base a) ∧
  get s 26 = addr (stride a.preset) ∧
  get s 22 = addr (f) ∧
  get s 24 = addr (i) ∧
  get s 25 = addr (rank m a f a.blocks) ∧
  get s 11 = addr (row a j) ∧
  get s 13 = addr (parentIndex m a f i) ∧
  get s 12 = addr (payloadIndex m a f i) ∧
  get s 15 = addr (row a i+8*k) ∧
  get s 16 = addr (row a j+8*k) ∧
  get s 14 = addr (n)

def Fixed (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : State) :=
  At e 86 s ∧
  get s 19 = addr (a.store) ∧
  get s 21 = addr (a.blocks) ∧
  get s 20 = addr (table a) ∧
  get s 23 = addr (base a) ∧
  get s 26 = addr (stride a.preset) ∧
  get s 22 = addr (f) ∧
  get s 24 = addr (i) ∧
  get s 25 = addr (rank m a f a.blocks) ∧
  get s 11 = addr (row a j) ∧
  get s 13 = addr (parentIndex m a f i) ∧
  get s 12 = addr (payloadIndex m a f i)

end Lantern.Proofs.ARM64.StorePrune
