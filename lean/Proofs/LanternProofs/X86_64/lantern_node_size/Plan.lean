import LanternProofs.X86_64.lantern_node_size.Fixed
import LanternProofs.X86_64.lantern_node_size.Products

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

abbrev Trace := List (Val × Instr)

structure Slice where
  trace : Trace
  reads : List DataAccess

def Slice.append (p q : Slice) : Slice :=
  ⟨p.trace ++ q.trace, p.reads ++ q.reads⟩

structure RunPlan where
  slice : Slice
  value : Option Nat

def nextPlan (condition : Prop) [Decidable condition] (part : Slice) (next : RunPlan) : RunPlan :=
  if condition then ⟨part.append next.slice, next.value⟩ else ⟨part, none⟩

def bodyMemory (e : Env) (a : Args) : Option Nat → Mem
  | none => e.cpu.mem
  | some n => e.cpu.mem.writeSize .q (addr a.size) (addr n)

def bodyStatus : Option Nat → Val
  | none => 4
  | some _ => 0

def exitTrace (e : Env) : Option Nat → Trace
  | none => rejected e
  | some _ => accepted e

def exitAccess (e : Env) (a : Args) : Option Nat → List DataAccess
  | none => [returnRead e]
  | some _ => [⟨true, addr a.size, 8⟩, returnRead e]

def Conforms (e : Env) (a : Args) (tr : Trace) (acs : List DataAccess) (plan : RunPlan) : Prop :=
  Nonempty (Completed e ((tr ++ plan.slice.trace) ++ exitTrace e plan.value)
    ((acs ++ plan.slice.reads) ++ exitAccess e a plan.value)
    (bodyStatus plan.value) (bodyMemory e a plan.value))

theorem rejectAt {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} (p : Point e failureOffset tr acs) :
    Nonempty (Completed e (tr ++ rejected e) (acs ++ [returnRead e]) 4 e.cpu.mem) :=
  failAt e m a ha p.walked p.pc p.frame.memory p.frame.stack p.frame.integer p.frame.floating
    p.frame.direction p.frame.live

theorem conformsIf {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs : _} {part : Slice} {k : RunPlan} (condition : Prop) [Decidable condition]
    (pass : condition → Conforms e a (tr ++ part.trace) (acs ++ part.reads) k)
    (fail : ¬ condition → Nonempty (Point e failureOffset (tr ++ part.trace) (acs ++ part.reads))) :
    Conforms e a tr acs (nextPlan condition part k) := by
  unfold nextPlan
  split
  · rename_i hc
    simpa only [Conforms, Slice.append, List.append_assoc] using (pass hc)
  · rename_i hc
    obtain ⟨p⟩ := fail hc
    exact rejectAt ha p

theorem conformsProduct {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) {f : Field} {stride start readLen mj sj : Nat}
    (chunk : ProductPhase f stride start readLen mj sj) {tr acs}
    (p : Point e start tr acs) (total : Nat) (ht : total < 2^64)
    (hreg : p.state.regs.get .r8 = addr total)
    (tail : RunPlan)
    (next : ∀ (q : Point e (start + readLen + 5 + 3 + mj + 3 + sj)
      ((tr ++ productTrace e f stride start readLen mj) ++ accumulationTrace e (start + readLen + 5 + 3 + mj) sj)
      (acs ++ [readField a f])),
      total + n (decodeRoom m a.room) f * stride < 2^64 →
      q.state.regs.get .r8 = addr (total + n (decodeRoom m a.room) f * stride) →
      Conforms e a
        ((tr ++ productTrace e f stride start readLen mj) ++ accumulationTrace e (start + readLen + 5 + 3 + mj) sj)
        (acs ++ [readField a f]) tail) :
    Conforms e a tr acs
      (nextPlan (n (decodeRoom m a.room) f * stride < 2^64)
        ⟨productTrace e f stride start readLen mj, [readField a f]⟩
        (nextPlan (total + n (decodeRoom m a.room) f * stride < 2^64)
          ⟨accumulationTrace e (start + readLen + 5 + 3 + mj) sj, []⟩ tail)) := by
  have replay := checkedProduct ha he chunk p total ht hreg
  apply conformsIf ha
  · intro fits
    rw [ite_eq_left fits] at replay
    apply conformsIf ha
    · intro sum
      rw [ite_eq_left sum] at replay
      obtain ⟨q, eq⟩ := replay
      simpa only [List.append_nil] using next q sum eq
    · intro wide
      rw [ite_eq_right wide] at replay
      simpa only [List.append_nil] using replay
  · intro wide
    rwa [ite_eq_right wide] at replay

end Lantern.Proofs.X86_64.lantern_node_size
