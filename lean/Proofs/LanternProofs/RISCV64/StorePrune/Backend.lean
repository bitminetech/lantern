import LanternProofs.RISCV64.StorePrune.Tape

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
abbrev bytes (s : Final) := s.cpu.mem

structure At (e : Setup) (pc : Nat) (s : Final) : Prop where
  ready : Ready e pc s.sail s.cpu
  sp : s.cpu.reg 2 = addr (frame e)
  saved : Secured e s.cpu
  k3 : s.cpu.reg 3 = e.cpu.reg 3
  k4 : s.cpu.reg 4 = e.cpu.reg 4
  k8 : s.cpu.reg 8 = e.cpu.reg 8
  k27 : s.cpu.reg 27 = e.cpu.reg 27

structure Block (e : Setup) (a : Args) (s t : Final) (xs : List Chunk) (n : Nat) : Prop where
  run : Segment e s.sail s.cpu t.sail t.cpu (tapeLog e a xs)
  valid : Safe e a (tapeLog e a xs)
  cost : (tapeLog e a xs).length ≤ n
  unchanged : ∀ q, ¬Writable a q → bytes t q = bytes s q

variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : Final}
  {xs ys : List Chunk} {n k : Nat}

theorem Block.nil (e : Setup) (a : Args) (s : Final) : Block e a s s [] 0 := by
  refine ⟨⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,?_,Nat.le_refl _,fun _ _ => rfl⟩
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

def backend (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Backend Final where
  mem := bytes
  segment := Block e a
  empty := Block.nil e a
  join := Block.join
  relax x lim := { x with cost := Nat.le_trans x.cost lim }
  start s := At e 24 s ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.scratch) ∧ Unchanged m (bytes s) a
  prepare s := At e 50 s ∧
    s.cpu.reg 9 = addr (a.store) ∧
    s.cpu.reg 19 = addr (a.blocks) ∧
    s.cpu.reg 11 = addr (a.scratch) ∧
    s.cpu.reg 5 = addr (a.room) ∧
    s.cpu.reg 6 = addr (8*a.blocks)
  scan i s := At e 94 s ∧
    s.cpu.reg 9 = addr (a.store) ∧
    s.cpu.reg 19 = addr (a.blocks) ∧
    s.cpu.reg 18 = addr (table a) ∧
    s.cpu.reg 21 = addr (base a) ∧
    s.cpu.reg 31 = addr (stride a.preset) ∧
    s.cpu.reg 20 = addr (i) ∧
    s.cpu.reg 12 = addr (u64At m (a.store+72)) ∧
    s.cpu.reg 13 = addr (u64At m (a.store+80)) ∧
    s.cpu.reg 14 = addr (u64At m (a.store+88)) ∧
    s.cpu.reg 15 = addr (u64At m (a.store+96))
  hit f s := At e 138 s ∧
    s.cpu.reg 9 = addr (a.store) ∧
    s.cpu.reg 19 = addr (a.blocks) ∧
    s.cpu.reg 18 = addr (table a) ∧
    s.cpu.reg 21 = addr (base a) ∧
    s.cpu.reg 31 = addr (stride a.preset) ∧
    s.cpu.reg 20 = addr (f)
  marking f i s := At e 142 s ∧
    s.cpu.reg 9 = addr (a.store) ∧
    s.cpu.reg 19 = addr (a.blocks) ∧
    s.cpu.reg 18 = addr (table a) ∧
    s.cpu.reg 21 = addr (base a) ∧
    s.cpu.reg 31 = addr (stride a.preset) ∧
    s.cpu.reg 20 = addr (f) ∧
    s.cpu.reg 22 = addr (i) ∧
    s.cpu.reg 23 = addr (rank m a f i)
  copying f i s := At e 212 s ∧
    s.cpu.reg 9 = addr (a.store) ∧
    s.cpu.reg 19 = addr (a.blocks) ∧
    s.cpu.reg 18 = addr (table a) ∧
    s.cpu.reg 21 = addr (base a) ∧
    s.cpu.reg 31 = addr (stride a.preset) ∧
    s.cpu.reg 20 = addr (f) ∧
    s.cpu.reg 22 = addr (i) ∧
    s.cpu.reg 23 = addr (rank m a f a.blocks)
  voting f i s := At e 330 s ∧
    s.cpu.reg 9 = addr (a.store) ∧
    s.cpu.reg 19 = addr (a.blocks) ∧
    s.cpu.reg 18 = addr (table a) ∧
    s.cpu.reg 23 = addr (rank m a f a.blocks) ∧
    s.cpu.reg 5 = addr (voter a i) ∧
    s.cpu.reg 6 = addr (a.validators - i)
  done path s := At e (restorePC (restoreExit path) 0) s ∧ s.cpu.reg 10 = addr path.status

end Lantern.Proofs.RISCV64.StorePrune
