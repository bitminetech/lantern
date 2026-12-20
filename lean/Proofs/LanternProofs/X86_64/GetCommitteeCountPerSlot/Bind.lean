import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Reload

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


set_option maxHeartbeats 6000000
attribute [local irreducible] count seed answer total stride
private theorem notFetched {f : Cpu → Option Instr} {b : Val} {n : Nat}
    (extent : ∀ {i : Instr}, f s = some i → (s.rip-b).toNat < n)
    (off : b.toNat+n ≤ s.rip.toNat) : f s = none := by
  cases hf : f s with
  | none => rfl
  | some j =>
    have := (span_iff (by have := s.rip.isLt;omega : b.toNat+n ≤ 2^64)).1 (extent hf)
    omega


theorem backMiss (ha : Admitted e m a) (s : Cpu) (hi : i < length e.pr)
    (back : s.rip = origin e + addr i) :
    (seedEnv e.layout e.pr e.cpu e.authority).fetch s = none ∧
    keyFetch e.layout e.pr s = none ∧ findFetch e.layout s = none := by
  obtain ⟨k,f,b,c,ft⟩ := intervals ha.layout
  have pc : s.rip.toNat = e.layout.entry.toNat + i := by
    rw [back,origin,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨seedMiss ha.linked (by omega) (by omega),notFetched keySpan (by omega),
    notFetched findSpan (by omega)⟩

theorem afterDepth (ha : Admitted e m a) (sp : s.regs.get .rsp = addr (frame e)) : shallow e s := by
  obtain ⟨lo,hi,_⟩ := limits ha
  have eq : e.cpu.regs.get .rsp+8 = addr (top e) := by
    unfold top addr
    rw [BitVec.ofNat_add]
    simp
  unfold shallow
  have topEq : top e = frame e + 336 := by unfold frame;omega
  rw [sp,eq,topEq,addr,addr,BitVec.ofNat_add,BitVec.add_comm,BitVec.add_sub_cancel]
  decide

theorem closesAppend {d : Nat} {xs ys : Log} (hx : closes d xs = true)
    (hy : closes 0 ys = true) : closes (d+1) (xs++ys) = true := by
  induction xs generalizing d with
  | nil => simp [closes] at hx
  | cons h xs ih =>
    rcases h with ⟨pc,i⟩
    by_cases r : isReturn i = true
    · cases d with
      | zero =>
        simp [closes,r] at hx
        subst xs
        simpa [closes,r] using hy
      | succ d =>
        simp only [closes,r,↓reduceIte] at hx
        simpa only [List.cons_append,closes,r,↓reduceIte] using ih hx
    · by_cases c : isCall i = true
      · simp only [closes,r,c,Bool.false_eq_true,↓reduceIte] at hx
        simpa only [List.cons_append,closes,r,c,Bool.false_eq_true,↓reduceIte] using ih hx
      · simp only [closes,r,c,Bool.false_eq_true,↓reduceIte] at hx
        simpa only [List.cons_append,closes,r,c,Bool.false_eq_true,↓reduceIte] using ih hx

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
