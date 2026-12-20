import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.ScanSafe


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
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
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem itemDepth (child : Env) (xs : List (Event)) (x : Event) (hx : x ∈ xs) :
    (child.cpu.reg 2 - x.sp).toNat ≤ stackUse child xs := by

  let cost (y : Event) := (child.cpu.reg 2 - y.sp).toNat
  have mem := List.mem_map_of_mem (f := cost) hx
  change cost x ≤ (xs.map cost).foldl max 0
  generalize xs.map cost = ns at mem ⊢
  suffices ∀ acc : Nat, cost x ≤ acc ∨ cost x ∈ ns → cost x ≤ ns.foldl max acc from this 0 (.inr mem)
  clear mem
  induction ns with
  | nil => simp
  | cons y ys ih =>
    intro acc h
    apply ih
    rcases h with le | mem
    · exact .inl (Nat.le_trans le (le_max_left _ _))
    rcases List.mem_cons.mp mem with eq | mem
    · exact .inl (eq.symm ▸ le_max_right _ _)
    exact .inr mem

theorem frameGap (ha : Admitted e m a) (child : Env) (sp : child.cpu.reg 2 = addr (frame e)) :
    e.cpu.reg 2 = 336#64 + (child.cpu.reg 2) := by
  rw [sp,returnTop ha]
  rw [addr,BitVec.ofNat_add,BitVec.add_comm]

theorem liftSafety (ha : Admitted e m a) (child : Env) (xs : List (Event))
    (sp : child.cpu.reg 2 = addr (frame e))
    (bd : child.bound ≤ 736)
    (included : ∀ p, image child p → image e.env p)
    {read write : Lantern.Reference.Address → Prop}
    (access : Access a (area e) read write)
    (reads : ∀ p ∈ dataBytes child false xs, read p ∨ write p ∨ False)
    (writes : ∀ p ∈ dataBytes child true xs, write p ∨ False)
    (low : stackUse child xs ≤ 736)
    (names : ∀ c ∈ calls e.env xs, c ∈ spec.callees) : Safe e a xs := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filter⟩ := List.mem_filter.mp hq
    have ns : ¬stack e.env q := by intro sk;simp [sk] at filter
    have nc : ¬image e.env q := by intro im;simp [im] at filter
    have nsc : ¬stack child q := fun sc => ns ((childStack ha child sp bd).inside _ sc)
    have ncc : ¬image child q := fun im => nc (included _ im)
    have atChild : q ∈ dataBytes child w xs := List.mem_filter.mpr ⟨raw,by simp [nsc,ncc]⟩
    have notTemp : ¬Within (area e) 240 q := fun h => ns ((space ha).temp _ h)
    have notWrite : ¬write q := fun h => notTemp (access.write _ h)
    cases w
    · rcases reads q atChild with rd|wr|no
      · exact Or.inl ((access.read _ rd).resolve_right notTemp)
      · exact (notWrite wr).elim
      · exact no.elim
    · exact ((writes q atChild).resolve_left notWrite).elim
  · intro x hx
    have le := Nat.le_trans (itemDepth child xs x hx) low
    unfold depth
    rw [frameGap ha child sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left le 336)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
