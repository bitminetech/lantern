import LanternProofs.X86_64.StorePrune.MoveOps

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


structure Piece (e : Setup) (a : Args) (s t : Cpu) (xs : Log) (ds : List DataAccess) (n : Nat) : Prop where
  run : Segment e s t xs ds
  valid : All e a ds
  cost : xs.length ≤ n
  unchanged : ∀ q, ¬Writable a q → bytes t q = bytes s q

theorem Piece.join {u : Cpu} {xs ys : Log} {ds us : List DataAccess}
    (x : Piece e a s t xs ds n) (y : Piece e a t u ys us k) :
    Piece e a s u (xs++ys) (ds++us) (n+k) :=
  ⟨x.run.join y.run,x.valid.app y.valid,by rw [List.length_append];exact Nat.add_le_add x.cost y.cost,
   fun q nw => (y.unchanged q nw).trans (x.unchanged q nw)⟩

theorem Piece.relax {xs : Log} {ds : List DataAccess}
    (x : Piece e a s t xs ds n) (lt : n ≤ k) : Piece e a s t xs ds k :=
  {x with cost := Nat.le_trans x.cost lt}

def Linked (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : Cpu) :=
  At e 276 s ∧
  s.regs.get .rbx = addr (a.store) ∧
  s.regs.get .r12 = addr (a.blocks) ∧
  s.regs.get .rbp = addr (table a) ∧
  s.regs.get .r14 = addr (base a) ∧
  s.regs.get .r13 = addr (f) ∧
  s.regs.get .r15 = addr (i) ∧
  s.regs.get .r8 = addr (rank m a f a.blocks) ∧
  s.regs.get .r9 = addr (row a j) ∧
  s.regs.get .rdx = addr (parentIndex m a f i) ∧
  s.regs.get .rsi = addr (row a i) ∧
  s.regs.get .rdi = addr (row a j)

def Paired (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : Cpu) :=
  At e (if i = j then 307 else 299) s ∧
  s.regs.get .rbx = addr (a.store) ∧
  s.regs.get .r12 = addr (a.blocks) ∧
  s.regs.get .rbp = addr (table a) ∧
  s.regs.get .r14 = addr (base a) ∧
  s.regs.get .r13 = addr (f) ∧
  s.regs.get .r15 = addr (i) ∧
  s.regs.get .r8 = addr (rank m a f a.blocks) ∧
  s.regs.get .r9 = addr (row a j) ∧
  s.regs.get .rdx = addr (parentIndex m a f i) ∧
  s.regs.get .r10 = addr (payloadIndex m a f i) ∧
  s.regs.get .rsi = addr (row a i) ∧
  s.regs.get .rdi = addr (row a j)

def Cursor (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j k n : Nat) (s : Cpu) :=
  At e 304 s ∧
  s.regs.get .rbx = addr (a.store) ∧
  s.regs.get .r12 = addr (a.blocks) ∧
  s.regs.get .rbp = addr (table a) ∧
  s.regs.get .r14 = addr (base a) ∧
  s.regs.get .r13 = addr (f) ∧
  s.regs.get .r15 = addr (i) ∧
  s.regs.get .r8 = addr (rank m a f a.blocks) ∧
  s.regs.get .r9 = addr (row a j) ∧
  s.regs.get .rdx = addr (parentIndex m a f i) ∧
  s.regs.get .r10 = addr (payloadIndex m a f i) ∧
  s.regs.get .rsi = addr (row a i+8*k) ∧
  s.regs.get .rdi = addr (row a j+8*k) ∧
  s.regs.get .rcx = addr (n)

def Fixed (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j : Nat) (s : Cpu) :=
  At e 307 s ∧
  s.regs.get .rbx = addr (a.store) ∧
  s.regs.get .r12 = addr (a.blocks) ∧
  s.regs.get .rbp = addr (table a) ∧
  s.regs.get .r14 = addr (base a) ∧
  s.regs.get .r13 = addr (f) ∧
  s.regs.get .r15 = addr (i) ∧
  s.regs.get .r8 = addr (rank m a f a.blocks) ∧
  s.regs.get .r9 = addr (row a j) ∧
  s.regs.get .rdx = addr (parentIndex m a f i) ∧
  s.regs.get .r10 = addr (payloadIndex m a f i)

end Lantern.Proofs.X86_64.StorePrune
