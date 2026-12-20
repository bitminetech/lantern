import LanternProofs.ARM64.StorePrune.Tape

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
abbrev bytes (s : State) := s.mem.read8

structure At (e : Setup) (pc : Nat) (s : State) : Prop where
  ready : Ready e pc s
  sp : s.sp = addr (frame e)
  saved : Secured e s
  k18 : get s 18 = get e.state 18

structure Block (e : Setup) (a : Args) (s t : State) (xs : List Chunk) (n : Nat) : Prop where
  run : Segment e s t (tapeLog e a xs)
  valid : Safe e a (tapeLog e a xs)
  cost : (tapeLog e a xs).length ≤ n
  unchanged : ∀ q, ¬Writable a q → bytes t q = bytes s q

variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State}
  {xs ys : List Chunk} {n k : Nat}

theorem Block.nil (e : Setup) (a : Args) (s : State) : Block e a s s [] 0 := by
  refine ⟨fun _ _ w => w,?_,Nat.le_refl _,fun _ _ => rfl⟩
  constructor <;> simp [tapeLog,dataBytes,calls]

theorem Block.join (x : Block e a s t xs n) (y : Block e a t u ys k) :
    Block e a s u (xs++ys) (n+k) := by
  refine ⟨?_,?_,?_,fun q nw => (y.unchanged q nw).trans (x.unchanged q nw)⟩
  · simp only [tapeLog,List.flatMap_append]
    exact x.run.join y.run
  · simp only [tapeLog,List.flatMap_append]
    exact x.valid.join y.valid
  · rw [tapeLog,List.flatMap_append,List.length_append]
    exact Nat.add_le_add x.cost y.cost

def restoreExit : Outcome → Exit
  | .success => .success
  | .unknown => .unknown
  | .short => .short

def backend (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Backend State where
  mem := bytes
  segment := Block e a
  empty := Block.nil e a
  join := Block.join
  relax x lim := { x with cost := Nat.le_trans x.cost lim }
  start s := At e 7 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.scratch) ∧ Unchanged m (bytes s) a
  prepare s := At e 17 s ∧
    get s 19 = addr (a.store) ∧
    get s 21 = addr (a.blocks) ∧
    get s 1 = addr (a.scratch) ∧
    get s 9 = addr (a.room) ∧
    get s 10 = addr (8*a.blocks)
  scan i s := At e 27 s ∧
    get s 19 = addr (a.store) ∧
    get s 21 = addr (a.blocks) ∧
    get s 20 = addr (table a) ∧
    get s 23 = addr (base a) ∧
    get s 26 = addr (stride a.preset) ∧
    get s 22 = addr (i) ∧
    get s 10 = addr (u64At m (a.store+72)) ∧
    get s 11 = addr (u64At m (a.store+80)) ∧
    get s 12 = addr (u64At m (a.store+88)) ∧
    get s 13 = addr (u64At m (a.store+96))
  hit f s := At e 38 s ∧
    get s 19 = addr (a.store) ∧
    get s 21 = addr (a.blocks) ∧
    get s 20 = addr (table a) ∧
    get s 23 = addr (base a) ∧
    get s 26 = addr (stride a.preset) ∧
    get s 22 = addr (f)
  marking f i s := At e 40 s ∧
    get s 19 = addr (a.store) ∧
    get s 21 = addr (a.blocks) ∧
    get s 20 = addr (table a) ∧
    get s 23 = addr (base a) ∧
    get s 26 = addr (stride a.preset) ∧
    get s 22 = addr (f) ∧
    get s 24 = addr (i) ∧
    get s 25 = addr (rank m a f i)
  copying f i s := At e 61 s ∧
    get s 19 = addr (a.store) ∧
    get s 21 = addr (a.blocks) ∧
    get s 20 = addr (table a) ∧
    get s 23 = addr (base a) ∧
    get s 26 = addr (stride a.preset) ∧
    get s 22 = addr (f) ∧
    get s 24 = addr (i) ∧
    get s 25 = addr (rank m a f a.blocks)
  voting f i s := At e 93 s ∧
    get s 19 = addr (a.store) ∧
    get s 21 = addr (a.blocks) ∧
    get s 20 = addr (table a) ∧
    get s 25 = addr (rank m a f a.blocks) ∧
    get s 9 = addr (voter a i) ∧
    get s 10 = addr (a.validators - i)
  done path s := At e (restorePC (restoreExit path) 0) s ∧ get s 0 = addr path.status

end Lantern.Proofs.ARM64.StorePrune
