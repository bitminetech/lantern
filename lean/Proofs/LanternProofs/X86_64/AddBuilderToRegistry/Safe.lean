import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Logs

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

abbrev allowed (a : Args) (w : Bool) (q : Val) :=
  if w then Writable a q else Readable a q ∨ Writable a q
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

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Safe e a (rd p n) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))


theorem writePerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Safe e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))


def All (e : Env) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Safe e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)


theorem safeInit (_ha : admitted e m a) (he : Entry m a) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · exact readPerm (fieldSpan he).fit (fieldSpan he).rd
  · exact readPerm (countSpan he).fit (countSpan he).rd
theorem safeTest (_ha : admitted e m a) (_he : Entry m a) : All e a (testData e a) := by
  intro d hd
  simp only [testData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDue (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (dueData e a idx) := by
  intro d hd
  simp only [dueData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=88) (.inr rfl)).fit (itemSpan he hi (off:=88) (.inr rfl)).rd
theorem safeBalance (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (balanceData e a idx) := by
  intro d hd
  simp only [balanceData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=72) (.inl rfl)).fit (itemSpan he hi (off:=72) (.inl rfl)).rd
theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRoom (_ha : admitted e m a) (he : Entry m a) : All e a (roomData e a) := by
  intro d hd
  simp only [roomData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (endSpan he).fit (endSpan he).rd
theorem safeExtend (_ha : admitted e m a) (he : Entry m a) : All e a (extendData e a) := by
  intro d hd
  simp only [extendData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (countSpan he).fit (countSpan he).rd
  · exact writePerm (countSpan he).fit (countSpan he).wr
theorem safeFail (_ha : admitted e m a) (_he : Entry m a) : All e a (failData e a) := by
  intro d hd
  simp only [failData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safe0 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data0 e m a) := by
  intro d hd
  simp only [data0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.key+0) 8 := by have := he.keyFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=0) (n:=8) (by decide)) (output he ok (by decide))
  · have f : Fits (a.key+8) 8 := by have := he.keyFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=8) (n:=8) (by decide)) (output he ok (by decide))
  · have f : Fits (a.key+16) 8 := by have := he.keyFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=16) (n:=8) (by decide)) (output he ok (by decide))
theorem safe1 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data1 e m a) := by
  intro d hd
  simp only [data1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.key+24) 8 := by have := he.keyFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=24) (n:=8) (by decide)) (output he ok (by decide))
  · have f : Fits (a.key+32) 8 := by have := he.keyFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=32) (n:=8) (by decide)) (output he ok (by decide))
  · have f : Fits (a.key+40) 8 := by have := he.keyFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=40) (n:=8) (by decide)) (output he ok (by decide))
theorem safe2 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data2 e m a) := by
  intro d hd
  simp only [data2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · have f : Fits (a.version+0) 1 := by have := he.versionFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=48) (n:=8) (by decide)) (output he ok (by decide))
  · exact writePerm (fit he ok (off:=64) (n:=8) (by decide)) (output he ok (by decide))
theorem safe3 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data3 e m a) := by
  intro d hd
  simp only [data3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.recipient+0) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=49) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+1) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=50) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+2) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=51) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+3) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=52) (n:=1) (by decide)) (output he ok (by decide))
theorem safe4 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data4 e m a) := by
  intro d hd
  simp only [data4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.recipient+4) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=53) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+5) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=54) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+6) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=55) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+7) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=56) (n:=1) (by decide)) (output he ok (by decide))
theorem safe5 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data5 e m a) := by
  intro d hd
  simp only [data5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.recipient+8) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=57) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+9) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=58) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+10) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=59) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+11) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=60) (n:=1) (by decide)) (output he ok (by decide))
theorem safe6 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data6 e m a) := by
  intro d hd
  simp only [data6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.recipient+12) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=61) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+13) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=62) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+14) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=63) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+15) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=64) (n:=1) (by decide)) (output he ok (by decide))
theorem safe7 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data7 e m a) := by
  intro d hd
  simp only [data7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have f : Fits (a.recipient+16) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=65) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+17) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=66) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+18) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=67) (n:=1) (by decide)) (output he ok (by decide))
  · have f : Fits (a.recipient+19) 1 := by have := he.recipientFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=68) (n:=1) (by decide)) (output he ok (by decide))
theorem safe8 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data8 e m a) := by
  intro d hd
  simp only [data8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · have f : Fits (a.amount+0) 8 := by have := he.amountFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; right; left; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=72) (n:=8) (by decide)) (output he ok (by decide))
theorem safe9 (_ha : admitted e m a) (he : Entry m a) (ok : enough m a) : All e a (data9 e m a) := by
  intro d hd
  simp only [data9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · have f : Fits (a.slot+0) 8 := by have := he.slotFit;unfold Fits at *;omega
    apply readPerm f
    intro q hq
    right; right; right; right; right; unfold Within at *;omega
  · exact writePerm (fit he ok (off:=80) (n:=8) (by decide)) (output he ok (by decide))
  · exact writePerm (fit he ok (off:=88) (n:=8) (by decide)) (output he ok (by decide))

theorem safeWrite (ha : admitted e m a) (he : Entry m a) (ok : enough m a) :
    All e a (writeData e m a) := ((((((((((safe0 ha he ok).app (safe1 ha he ok)).app (safe2 ha he ok)).app (safe3 ha he ok)).app (safe4 ha he ok)).app (safe5 ha he ok)).app (safe6 ha he ok)).app (safe7 ha he ok)).app (safe8 ha he ok)).app (safe9 ha he ok))

theorem safeScan (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bd : idx+n = a.count) (found : index m a = GetIndexForNewBuilder.findRem m a.scan idx n) :
    All e a (scanData e m a idx n) := by
  induction n generalizing idx with
  | zero =>
    rw [scanData]
    apply (safeTest ha he).app
    apply (safeRoom ha he).app
    split
    · exact (safeExtend ha he).app (safeWrite ha he ‹_›)
    · exact safeFail ha he
  | succ n ih =>
    have hi : idx < a.count := by omega
    rw [scanStep he] at found
    rw [scanData]
    apply (safeTest ha he).app
    apply (safeDue ha he hi).app
    split
    · rw [ite_eq_right (by omega)] at found
      exact (safeNext ha he).app (ih (idx+1) (by omega) found)
    apply (safeBalance ha he hi).app
    split
    · rw [ite_eq_left (by omega)] at found
      exact safeWrite ha he (reuse he (by omega)).ready
    · rw [ite_eq_right (by omega)] at found
      exact (safeNext ha he).app (ih (idx+1) (by omega) found)

theorem safeRoute (ha : admitted e m a) (he : Entry m a) :
    All e a (routeData e m a) :=
  (safeInit ha he).app (safeScan ha he 0 a.count (Nat.zero_add _) he.indexEq)

end Lantern.Proofs.X86_64.AddBuilderToRegistry
