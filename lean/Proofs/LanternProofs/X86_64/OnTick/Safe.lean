import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Route

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
abbrev allowed (a : Args) (w : Bool) (q : Val) :=
  if w then writable a q else readable a q ∨ writable a q
def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q


abbrev Events := List (Cpu × Instr)
structure SafeLog (e : Env) (a : Args) (xs : Events) : Prop where
  access : ∀ w q, q ∈ dataBytes e w xs → allowed a w q
  low : ∀ x ∈ xs, shallow e x.1
  names : ∀ c ∈ calls e xs, c ∈ spec.callees

variable {xs ys : Events} {l : Log}

theorem SafeLog.join (h : SafeLog e a xs) (k : SafeLog e a ys) : SafeLog e a (xs++ys) := by
  constructor
  · intro w q hq
    rw [dataBytes_append,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [calls_append,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

theorem localSafeLog {ds : List DataAccess} (low : ∀ x ∈ xs, shallow e x.1)
    (acc : accessList xs = ds) (ok : ∀ x ∈ ds, Safe e a x) (names : ∀ c ∈ calls e xs, c ∈ spec.callees) :
    SafeLog e a xs := by
  refine ⟨?_,low,names⟩
  intro w q hq
  obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact ok x (acc ▸ hx) q inside ns

theorem Segment.good {ds : List DataAccess} (h : Segment e s t l ds) (ok : ∀ x ∈ ds, Safe e a x) :
    SafeLog e a (obs s l) := by
  apply localSafeLog h.sp h.accesses ok
  rw [h.silent];simp

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → readable a q) :
    Safe e a (rd p 8) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))


theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → writable a q) :
    Safe e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))


def All (e : Env) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Safe e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)


theorem safeStart (_ha : admitted e m a) (he : Entry m a) : All e a (startData e a) := by
  intro d hd
  simp only [startData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact readPerm (fit he (i:=53) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact readPerm (fit he (i:=2) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact readPerm (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact readPerm (fit he (i:=52) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))

theorem safeBefore (_ha : admitted e m a) (_he : Entry m a) : All e a (beforeData e a) := by
  intro d hd
  simp only [beforeData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDivide (_ha : admitted e m a) (he : Entry m a) : All e a (divideData e a) := by
  intro d hd
  simp only [divideData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact writePerm (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact writePerm (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))

theorem safeClear (_ha : admitted e m a) (he : Entry m a) : All e a (clearData e a) := by
  intro d hd
  simp only [clearData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact writePerm (fit he (i:=23) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact writePerm (fit he (i:=24) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact writePerm (fit he (i:=25) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact writePerm (fit he (i:=26) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))

theorem safeJust (_ha : admitted e m a) (he : Entry m a) : All e a (justData e a) := by
  intro d hd
  simp only [justData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact readPerm (fit he (i:=13) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))

theorem safeJustCopy (_ha : admitted e m a) (he : Entry m a) : All e a (justcopyData e a) := by
  intro d hd
  simp only [justcopyData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact writePerm (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=14) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=4) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=15) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=5) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=16) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=6) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=17) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=7) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))

theorem safeFinal (_ha : admitted e m a) (he : Entry m a) : All e a (finalData e a) := by
  intro d hd
  simp only [finalData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact readPerm (fit he (i:=18) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))

theorem safeFinalCopy (_ha : admitted e m a) (he : Entry m a) : All e a (finalcopyData e a) := by
  intro d hd
  simp only [finalcopyData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact writePerm (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=19) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=9) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=20) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=10) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=21) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=11) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · exact readPerm (fit he (i:=22) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · exact writePerm (fit he (i:=12) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))

theorem safeGood (_ha : admitted e m a) (_he : Entry m a) : All e a (goodData e a) := by
  intro d hd
  simp only [goodData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBad (_ha : admitted e m a) (he : Entry m a) : All e a (badData e a) := by
  intro d hd
  simp only [badData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))

theorem safeNil (e : Env) (a : Args) : All e a [] := by
  simp [All]

theorem safePullJ (ha : admitted e m a) (he : Entry m a) (w : Words) :
    All e a (pullJData e a w) := by
  apply All.app (safeJust ha he)
  split
  · exact safeNil e a
  · exact safeJustCopy ha he

theorem safePullF (ha : admitted e m a) (he : Entry m a) (w : Words) :
    All e a (pullFData e a w) := by
  apply All.app (safeFinal ha he)
  split
  · exact safeNil e a
  · exact safeFinalCopy ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (w : Words) :
    All e a (routeData e a w) := by
  unfold routeData
  apply All.app (safeStart ha he)
  split
  · exact safeBad ha he
  apply All.app (safeBefore ha he)
  split
  · exact safeBad ha he
  apply All.app _ (safeGood ha he)
  apply All.app (safeDivide ha he)
  split
  · exact safeNil e a
  apply All.app (safeClear ha he)
  split
  · exact All.app (safePullJ ha he _) (safePullF ha he _)
  · exact safeNil e a

theorem routeBound (e : Env) (a : Args) (w : Words) : (routeLog e a w).length < 64 := by
  have cj : ∀ x, (pullJLog e a x).length ≤ 13 := by
    intro x; unfold pullJLog; split <;> simp [justLog,justcopyLog]
  have cf : ∀ x, (pullFLog e a x).length ≤ 13 := by
    intro x; unfold pullFLog; split <;> simp [finalLog,finalcopyLog]
  have := cj (reset (timed w))
  have boundF := cf (raised (reset (timed w)) 3)
  unfold routeLog
  (repeat' split) <;>
    simp only [List.length_append,startLog,beforeLog,divideLog,clearLog,justLog,justcopyLog,finalLog,finalcopyLog,goodLog,badLog,List.length_cons,List.length_nil] <;> omega

end Lantern.Proofs.X86_64.OnTick
