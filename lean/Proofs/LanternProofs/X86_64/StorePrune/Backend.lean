import LanternProofs.X86_64.StorePrune.Tape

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
abbrev bytes (s : Cpu) := s.mem.read

structure At (e : Setup) (pc : Nat) (s : Cpu) : Prop where
  ready : Ready e pc s
  sp : s.regs.get .rsp = addr (frame e)
  saved : Secured e s

structure Block (e : Setup) (a : Args) (s t : Cpu) (xs : List Chunk) (n : Nat) : Prop where
  run : Segment e s t (tapeLog e a xs) (tapeData a xs)
  valid : All e a (tapeData a xs)
  cost : (tapeLog e a xs).length ≤ n
  unchanged : ∀ q, ¬Writable a q → bytes t q = bytes s q

variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : Cpu}
  {xs ys : List Chunk} {n k : Nat}

theorem Block.nil (e : Setup) (a : Args) (s : Cpu) : Block e a s s [] 0 := by
  refine ⟨⟨.nil _,by simp [tapeLog],rfl,by simp [obs,tapeLog,observe]⟩,?_,Nat.le_refl _,fun _ _ => rfl⟩
  simp [All,tapeData]

theorem Block.join (x : Block e a s t xs n) (y : Block e a t u ys k) :
    Block e a s u (xs++ys) (n+k) := by
  refine ⟨?_,?_,?_,fun q nw => (y.unchanged q nw).trans (x.unchanged q nw)⟩
  · simp only [tapeLog,tapeData,List.flatMap_append]
    exact x.run.join y.run
  · simp only [tapeData,List.flatMap_append]
    exact x.valid.app y.valid
  · rw [tapeLog,List.flatMap_append,List.length_append]
    exact Nat.add_le_add x.cost y.cost

def restoreExit : Outcome → Exit
  | .success => .success
  | .unknown => .unknown
  | .short => .short

def backend (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Backend Cpu where
  mem := bytes
  segment := Block e a
  empty := Block.nil e a
  join := Block.join
  relax x lim := { x with cost := Nat.le_trans x.cost lim }
  start s := At e 14 s ∧
    s.regs.get .rdi = addr (a.store) ∧
    s.regs.get .rsi = addr (a.scratch) ∧ Unchanged m (bytes s) a
  prepare s := At e 44 s ∧
    s.regs.get .rbx = addr (a.store) ∧
    s.regs.get .r12 = addr (a.blocks) ∧
    s.regs.get .rsi = addr (a.scratch) ∧
    s.regs.get .rax = addr (a.room)
  scan i s := At e 79 s ∧
    s.regs.get .rbx = addr (a.store) ∧
    s.regs.get .r12 = addr (a.blocks) ∧
    s.regs.get .rbp = addr (table a) ∧
    s.regs.get .r14 = addr (base a) ∧
    s.regs.get .r13 = addr (i) ∧
    s.regs.get .rsi = addr (a.store+72)
  hit f s := At e 139 s ∧
    s.regs.get .rbx = addr (a.store) ∧
    s.regs.get .r12 = addr (a.blocks) ∧
    s.regs.get .rbp = addr (table a) ∧
    s.regs.get .r14 = addr (base a) ∧
    s.regs.get .r13 = addr (f)
  marking f i s := At e 145 s ∧
    s.regs.get .rbx = addr (a.store) ∧
    s.regs.get .r12 = addr (a.blocks) ∧
    s.regs.get .rbp = addr (table a) ∧
    s.regs.get .r14 = addr (base a) ∧
    s.regs.get .r13 = addr (f) ∧
    s.regs.get .r15 = addr (i) ∧
    s.regs.get .r8 = addr (rank m a f i)
  copying f i s := At e 216 s ∧
    s.regs.get .rbx = addr (a.store) ∧
    s.regs.get .r12 = addr (a.blocks) ∧
    s.regs.get .rbp = addr (table a) ∧
    s.regs.get .r14 = addr (base a) ∧
    s.regs.get .r13 = addr (f) ∧
    s.regs.get .r15 = addr (i) ∧
    s.regs.get .r8 = addr (rank m a f a.blocks)
  voting f i s := At e 340 s ∧
    s.regs.get .rbx = addr (a.store) ∧
    s.regs.get .r12 = addr (a.blocks) ∧
    s.regs.get .rbp = addr (table a) ∧
    s.regs.get .r8 = addr (rank m a f a.blocks) ∧
    s.regs.get .rsi = addr (voter a i) ∧
    s.regs.get .rcx = addr (a.validators - i)
  done path s := At e (restorePC (restoreExit path) 0) s ∧ s.regs.get .rax = addr path.status

end Lantern.Proofs.X86_64.StorePrune
