import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Path

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

variable {isa : Isa}

theorem safeOpening (he : Entry m a) : Safe a (opening a isa) ∧ (opening a isa).length ≤ 8 := by
  cases isa <;> simp [opening,Safe,he.countWord,he.fixedWord]

theorem safePrepare (cur : Cursor m a h pos (r::rs)) (he : Entry m a) :
    Safe a (prepare a h r isa) ∧ (prepare a h r isa).length ≤ 24 := by
  have read0 := cur.tableWord (i := 0) he (by decide) (by decide)
  have read8 := cur.tableWord (i := 8) he (by decide) (by decide)
  have read16 := cur.tableWord (i := 16) he (by decide) (by decide)
  have read24 := cur.tableWord (i := 24) he (by decide) (by decide)
  have read32 := cur.tableWord (i := 32) he (by decide) (by decide)
  have read40 := cur.tableWord (i := 40) he (by decide) (by decide)
  rw [Nat.add_zero] at read0
  unfold prepare
  cases isa <;> simp only [clipping] <;> (repeat' split) <;>
    simp [fetch,rounding,Safe,read0,read8,read16,read24,read32,read40]

theorem safeReduction (a : Args) (isa : Isa) (n : Nat) :
    Safe a (reduction isa n) ∧ (reduction isa n).length ≤ 12+16*(levels n).1 := by
  have hs : Safe a (levelSum isa) ∧ (levelSum isa).length ≤ 7 ∧
      Safe a (halve isa) ∧ (halve isa).length ≤ 3 := by cases isa <;> simp [levelSum,halve,Safe]
  rw [reduction,levels]
  split
  · rw [List.append_nil]
    exact ⟨hs.1,by have := hs.2.1;simp only;omega⟩
  · obtain ⟨safe,len⟩ := safeReduction a isa ((n+1)/2)
    refine ⟨safeAppend hs.1 (safeAppend hs.2.2.1 safe),?_⟩
    have := hs.2.1
    have := hs.2.2.2
    simp only [List.length_append];omega
termination_by n
decreasing_by omega

theorem safeClearing (a : Args) (isa : Isa) (p n : Nat)
    (perm : ∀ i < n, Grant a true (p+8*i)) :
    Safe a (clearing isa p n) ∧ (clearing isa p n).length ≤ 2+8*n := by
  have test : Safe a (clearTest isa) ∧ (clearTest isa).length ≤ 2 := by
    cases isa <;> simp [clearTest,Safe]
  induction n generalizing p with
  | zero => exact test
  | succ n ih =>
    have hd : Grant a true p := perm 0 (by omega)
    have store : Safe a (clearWord p isa) ∧ (clearWord p isa).length ≤ 4 := by
      cases isa <;> simp [clearWord,Safe,hd]
    have tail (j : Nat) (hj : j < n) : Grant a true (p+8+8*j) := by
      rw [show p+8+8*j=p+8*(j+1) by omega];exact perm _ (by omega)
    obtain ⟨safe,len⟩ := ih (p+8) tail
    rw [clearing]
    refine ⟨safeAppend (safeAppend test.1 store.1) safe,?_⟩
    have := test.2
    have := store.2
    simp only [List.length_append];omega

theorem safeEmit (cur : Cursor m a h pos (r::rs)) (he : Entry m a) :
    Safe a (emit a h pos r isa) ∧ (emit a h pos r isa).length ≤
      12+8*(levels (r.cap a.count)).2 := by
  have sel : Safe a (selectOut isa) ∧ (selectOut isa).length ≤ 2 := by
    cases isa <;> simp [selectOut,Safe]
  unfold emit
  split
  · rw [List.append_nil];exact ⟨sel.1,by have := sel.2;omega⟩
  rename_i out
  have write0 := cur.headerWord (i := 0) he out (by decide) (by decide)
  have write8 := cur.headerWord (i := 8) he out (by decide) (by decide)
  have write16 := cur.headerWord (i := 16) he out (by decide) (by decide)
  have write24 := cur.headerWord (i := 24) he out (by decide) (by decide)
  have write32 := cur.headerWord (i := 32) he out (by decide) (by decide)
  have write40 := cur.headerWord (i := 40) he out (by decide) (by decide)
  rw [Nat.add_zero] at write0
  have head : Safe a (writeRow a h isa) ∧ (writeRow a h isa).length ≤ 8 := by
    cases isa <;> simp [writeRow,Safe,write0,write8,write16,write24,write32,write40]
  obtain ⟨safe,len⟩ := safeClearing a isa _ _ (fun _ hi => cur.dirtyWord he out hi)
  refine ⟨safeAppend sel.1 (safeAppend head.1 safe),?_⟩
  have := sel.2
  have := head.2
  simp only [List.length_append];omega

theorem safeRoute (isa : Isa) (he : Entry m a) (cur : Cursor m a h pos rs) :
    Safe a (route a isa h pos rs) ∧ (route a isa h pos rs).length ≤ 1+cost a.count rs := by
  induction rs generalizing h pos with
  | nil => cases isa <;> simp [route,report,Safe,he.sizeWord,cost]
  | cons r rs ih =>
    have mark : Safe a (turn isa) ∧ (turn isa).length ≤ 3 := by cases isa <;> simp [Safe,turn]
    have calcPos : Safe a (position r isa) ∧ (position r isa).length ≤ 12 := by
      unfold position
      cases isa <;> split <;> simp [offsets,multiply,Safe]
    obtain ⟨next,l1⟩ := ih cur.next
    obtain ⟨start,l2⟩ := safePrepare (isa := isa) cur he
    obtain ⟨sum,l3⟩ := safeReduction a isa (r.cap a.count)
    obtain ⟨output,l4⟩ := safeEmit (isa := isa) cur he
    rw [route,cost]
    refine ⟨safeAppend start (safeAppend sum (safeAppend calcPos.1
      (safeAppend output (safeAppend mark.1 next)))),?_⟩
    have := mark.2
    have := calcPos.2
    simp only [List.length_append];omega

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path a isa) ∧ (path a isa).length + 32 ≤ budget a := by
  obtain ⟨hi,li⟩ := safeOpening (isa := isa) he
  obtain ⟨hr,lr⟩ := safeRoute isa he (Cursor.start he)
  refine ⟨safeAppend hi hr,?_⟩
  rw [path,List.length_append,budget];omega

end Lantern.Reference.SrLayout
