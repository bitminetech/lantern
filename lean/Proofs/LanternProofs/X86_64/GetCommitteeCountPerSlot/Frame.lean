import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Stack

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}

abbrev Log := List (Val × Instr)
abbrev origin (e : Setup) := e.layout.entry
abbrev obs (s : Cpu) (l : Log) := observe s (l.map Prod.snd)
abbrev entry (e : Setup) (i : Nat) (op : Instr) := (origin e + addr i,op)
abbrev rd (p n : Nat) : DataAccess := ⟨false,addr p,n⟩
abbrev wr (p n : Nat) : DataAccess := ⟨true,addr p,n⟩

def shallow (e : Setup) (s : Cpu) :=
  (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 1072

structure Ready (e : Setup) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = origin e + addr i
  live : s.ms = none
  df : s.flags.df = false
  depth : shallow e s
  stable : ∀ p, code e.env p → s.mem.read p = e.cpu.mem.read p

theorem Ready.initial (h : Admitted e m a) : Ready e 0 e.cpu := by
  refine ⟨?_,h.entry.live,h.entry.direction,?_,fun _ _ => rfl⟩
  · rw [show addr 0 = 0#64 from rfl,BitVec.add_zero]
    exact h.entry.pc
  · unfold shallow;bv_omega

theorem Ready.loaded (ha : Admitted e m a) (h : Ready e i s) :
    bytesLoaded (linkedBytes e.pr (deltas e.layout e.pr)) e.layout.entry s.mem := by
  have ld : Loaded e e.cpu.mem := ha.entry.loaded
  apply BalanceChurn.bytesLoaded_of_agree ld.count
  intro k
  apply h.stable
  apply bodyInside ha
  have hk : k.val < length e.pr := Nat.lt_of_lt_of_eq k.isLt (bodySize _ _)
  have hf := bodyFit ha
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k.val < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem getOp (ha : Admitted e m a) (h : Ready e i s)
    {op : Instr} (hi : instrAt e.pr (deltas e.layout e.pr) i = some op)
    (bd : i < length e.pr ∧ i + op.len ≤ length e.pr) : fetch e s = some op := by
  have small : i < 2^64 := by have := bd.1;cases hp : e.pr <;> rw [hp] at this <;> simp [length] at this <;> omega
  rw [fetchCount ha (by rw [h.pc,origin,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact bd.1)]
  exact fetchAt_of_loaded _ _ _ _ i op (h.loaded ha) h.pc hi (by rw [bodySize];exact bd.2) small

structure Segment (e : Setup) (s t : Cpu) (l : Log) (xs : List DataAccess) : Prop where
  run : Run (fetch e) s l t
  flat : ∀ x ∈ l, isCall x.2 = false ∧ isReturn x.2 = false
  accesses : fnAccessList (obs s l) = xs
  sp : ∀ x ∈ obs s l, shallow e x.1

variable {l l' : Log} {xs ys : List DataAccess}
theorem Segment.observed (h : Segment e s t l xs) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h.run]

theorem Segment.join (x : Segment e s t l xs) (y : Segment e t b l' ys) :
    Segment e s b (l++l') (xs++ys) := by
  refine ⟨x.run.append y.run,fun _ mem => (List.mem_append.mp mem).elim (x.flat _) (y.flat _),?_,?_⟩
  · rw [x.observed,fnAccessList,List.flatMap_append,← x.accesses,← y.accesses]
    rfl
  · rw [x.observed]
    exact fun _ mem => (List.mem_append.mp mem).elim (x.sp _) (y.sp _)

theorem single (ha : Admitted e m a) (h : Ready e i s) (op : Instr)
    (hi : instrAt e.pr (deltas e.layout e.pr) i = some op) (bd : i < length e.pr ∧ i+op.len ≤ length e.pr)
    (flat : isCall op = false ∧ isReturn op = false) (st : t = step op s)
    (data : fnAccessOf op s = xs) : Segment e s t [entry e i op] xs := by
  refine ⟨?_,fun x hx => List.mem_singleton.mp hx ▸ flat,?_,?_⟩
  · unfold entry
    rw [← h.pc,st]
    exact .step h.live (getOp ha h hi bd) (.nil _)
  · exact (List.append_nil _).trans data
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.depth



end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
