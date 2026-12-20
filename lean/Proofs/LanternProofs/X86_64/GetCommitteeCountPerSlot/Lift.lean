import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.ScanSafe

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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

open lantern_get_seed (fnDataBytes)

theorem itemDepth (child : Env) (xs : List (Cpu × Instr)) (x : Cpu × Instr) (hx : x ∈ xs) :
    (child.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ stackUse child xs := by

  let cost (y : Cpu × Instr) := (child.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat
  suffices ∀ acc : Nat, cost x ≤ acc ∨ x ∈ xs →
      cost x ≤ xs.foldl (fun n y => max n (cost y)) acc from this 0 (.inr hx)
  clear hx
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro acc h
    apply ih
    rcases h with le | mem
    · exact .inl (Nat.le_trans le (le_max_left _ _))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (le_max_right _ _)
    exact .inr mem

theorem frameGap (ha : Admitted e m a) (child : Env) (sp : child.cpu.regs.get .rsp = addr (frame e-8)) :
    e.cpu.regs.get .rsp + 8 = 336#64 + (child.cpu.regs.get .rsp + 8) := by
  rw [sp,returnTop ha]

  have eq : addr (frame e-8) + 8 = addr (frame e) := by
    have lim := limits ha
    change addr (frame e-8)+addr 8 = _
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by unfold frame;omega)]
  rw [eq,addr,BitVec.ofNat_add];bv_omega

theorem liftSafety (ha : Admitted e m a) (child : Env) (xs : List (Cpu × Instr))
    (sp : child.cpu.regs.get .rsp = addr (frame e-8))
    (bd : child.bound ≤ 736)
    (included : ∀ p, code child p → code e.env p)
    {read write : Lantern.Reference.Address → Prop}
    (access : Access a (area e) read write)
    (reads : ∀ p ∈ fnDataBytes child false xs, read p ∨ write p ∨ False)
    (writes : ∀ p ∈ fnDataBytes child true xs, write p ∨ False)
    (low : stackUse child xs ≤ 736)
    (names : ∀ c ∈ calls e.env xs, c ∈ spec.callees) : Safe e a xs := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filter⟩ := List.mem_filter.mp hq
    have ns : ¬stack e.env q := by intro sk;simp [sk] at filter
    have nc : ¬code e.env q := by intro im;simp [im] at filter
    have nsc : ¬stack child q := fun sc => ns ((childStack ha child sp bd).inside _ sc)
    have ncc : ¬code child q := fun im => nc (included _ im)
    have atChild : q ∈ fnDataBytes child w xs := List.mem_filter.mpr ⟨raw,by simp [nsc,ncc]⟩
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
    unfold shallow
    rw [frameGap ha child sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left le 336)

private theorem getFetched {bs : ByteArray} {atI : Nat → Option Instr} {b : Val} {s : Cpu} {i : Instr}
    (h : fetchAt bs atI b s = some i) : atI (s.rip-b).toNat = some i := by
  unfold fetchAt at h
  dsimp only at h
  cases hi : atI (s.rip-b).toNat with
  | none => rw [hi] at h; contradiction
  | some j =>
    rw [hi] at h
    simp only at h
    split at h
    · exact h
    · contradiction


private def scalar (i : Instr) : Bool :=
  match i.op with
  | .vload .. | .vstore .. => false
  | _ => true

private theorem scalarTable {xs : List (Nat × Instr × List UInt8)} {off : Nat} {i : Instr}
    (h : ((xs.find? (·.1 == off)).map (·.2.1)) = some i)
    (ok : xs.all (fun t => scalar t.2.1) = true) : scalar i = true := by
  cases hf : xs.find? (·.1 == off) with
  | none => simp [hf] at h
  | some t =>
    rw [hf,Option.map_some,Option.some.injEq] at h
    rw [← h]
    exact List.all_eq_true.mp ok t (List.mem_of_find?_eq_some hf)

private theorem scalarRun {f : Cpu → Option Instr} {l : Log}
    (sc : ∀ s i, f s = some i → scalar i = true) (run : Run f s l t) :
    fnAccessList (obs s l) = accessList (obs s l) := by
  induction run with
  | nil => rfl
  | @step s i l t live fetched rest ih =>
    have same : fnAccessOf i s = accessOf i s := by
      have hi := sc s i fetched
      cases i with
      | mk op n => cases op <;> first | rfl | contradiction
    change fnAccessOf i s ++ fnAccessList (obs (step i s) l) =
      accessOf i s ++ accessList (obs (step i s) l)
    rw [same,ih]

theorem keyData {l : Log} (run : Run (keyFetch e.layout e.pr) s l t)
    (child : Env) (w : Bool) : fnDataBytes child w (obs s l) = dataBytes child w (obs s l) := by
  have sc : ∀ s i, keyFetch e.layout e.pr s = some i → scalar i = true := by
    intro s i h
    have f := getFetched h
    unfold lantern_committee_key.instrAt at f
    exact scalarTable f (by cases e.pr <;> decide)
  rw [fnDataBytes,scalarRun sc run];rfl

theorem findData {l : Log} (run : Run (findFetch e.layout) s l t)
    (child : Env) (w : Bool) : fnDataBytes child w (obs s l) = dataBytes child w (obs s l) := by
  have sc : ∀ s i, findFetch e.layout s = some i → scalar i = true := by
    intro s i h
    have f := getFetched h
    unfold Lantern.X86_64.CommitteeFind.instrAt at f
    exact scalarTable f (by decide)
  rw [fnDataBytes,scalarRun sc run];rfl

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
