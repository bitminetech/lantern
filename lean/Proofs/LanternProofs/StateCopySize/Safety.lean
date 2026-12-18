import LanternReference.SaturatingSub
import LanternProofs.StateCopySize.Path

namespace Lantern.Reference.StateCopySize
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {isa : Isa}

def Bounded (a : Args) (xs : List Tick) (n : Nat) := Safe a xs ∧ xs.length ≤ n

theorem Bounded.join {xs ys : List Tick} (x : Bounded a xs i) (y : Bounded a ys j)
    (h : i+j ≤ n) : Bounded a (xs++ys) n :=
  ⟨safeAppend x.1 y.1, by rw [List.length_append];have := x.2;have := y.2;omega⟩

theorem visitSafe (he : Entry m a) (v : z.Valid m a) (s : Scan m a z i ns) :
    Bounded a (visit isa a z i ns) (2+10*ns.length) := by
  have test : Bounded a (scanTest isa) 2 := by cases isa <;> simp [Bounded,Safe,scanTest]
  induction ns generalizing i with
  | nil => exact test
  | cons n ns ih =>
    have g := s.word he v
    have step : Bounded a (scanStep a z i isa) 5 := by
      cases isa <;> simp [Bounded,Safe,scanStep,g]
    rw [visit,List.length_cons]
    exact (test.join step (Nat.le_refl _)).join (ih s.next) (by omega)

theorem prepareSafe (he : Entry m a) (cur : Cursor m a h (z::rs)) :
    Bounded a (prepare isa a h z) (16 + 10*z.sizes.length) := by
  have f := cur.firstWord he
  have c := cur.countWord he
  have r := cur.tableWord (i:=8) he (by decide) (by decide)
  have g := cur.offsetWord he
  have head : Bounded a (fetch a h isa ++ fields a h z isa) 8 := by
    cases isa <;> simp [Bounded,Safe,fetch,fields,f,c,r]
  unfold prepare
  split
  · rename_i hz
    have n : Bounded a (nested a z isa) 3 := by cases isa <;> simp [Bounded,Safe,nested,g]
    exact head.join (n.join (visitSafe he cur.valid (Scan.start cur.valid hz)) (Nat.le_refl _)) (by omega)
  · have b : Bounded a (flat isa) 3 := by cases isa <;> simp [Bounded,Safe,flat]
    exact head.join b (by omega)

theorem finishSafe (he : Entry m a) (cur : Cursor m a h (z::rs))
    {next : List Tick} (nextSafe : Bounded a next n) :
    Bounded a (finish isa a h pos z next) (48+n) := by
  have w := cur.roomWord he
  have d := cur.tableWord (i:=16) he (by decide) (by decide)
  have x := cur.tableWord (i:=24) he (by decide) (by decide)
  have y := cur.tableWord (i:=32) he (by decide) (by decide)
  have u := cur.tableWord (i:=40) he (by decide) (by decide)
  have hq : Bounded a (query a h z isa) 6 := by cases isa <;> simp [Bounded,Safe,query,w,d,u]
  have hp : Bounded a (product a h isa) 4 := by cases isa <;> simp [Bounded,Safe,product,x]
  have hr : Bounded a (reserve a h z isa) 5 := by
    cases isa <;> simp only [reserve] <;> (repeat' split) <;> simp [Bounded,Safe,y]
  have ha : Bounded a (advance isa) 4 := by cases isa <;> simp [Bounded,Safe,advance]
  have ht : Bounded a (turn isa) 2 := by cases isa <;> simp [Bounded,Safe,turn]
  have ho : Bounded a (overflow isa) 2 := by cases isa <;> simp [Bounded,Safe,overflow]
  unfold finish
  split
  · apply hq.join (j:=40+n) _ (by omega)
    split
    · apply hp.join (j:=32+n) _ (by omega)
      split
      · apply hr.join (j:=24+n) _ (by omega)
        split
        · exact ha.join (ht.join nextSafe (Nat.le_refl _)) (by omega)
        · exact ha.join ho (by omega)
      · exact hr.join ho (by omega)
    · exact hp.join ho (by omega)
  · exact hq.join ho (by omega)

theorem routeSafe (he : Entry m a) (cur : Cursor m a h rs) :
    Bounded a (route isa a h pos rs) (cost rs) := by
  induction rs generalizing h pos with
  | nil =>
    have g := cur.firstWord he
    have w := he.sizeWord
    cases isa <;> simp [Bounded,Safe,route,fetch,publish,ok,cost,g,w]
  | cons z rs ih =>
    rw [route,cost]
    exact (prepareSafe he cur).join (finishSafe he cur (ih cur.next)) (by omega)

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path a isa) ∧ (path a isa).length + 1 ≤ budget a := by
  have op : Bounded a (opening a isa) 8 := by
    cases isa <;> simp [Bounded,Safe,opening,he.fixedWord]
  have hh := op.join (routeSafe (pos:=a.fixed) (isa:=isa) he he.start) (Nat.le_refl _)
  exact ⟨hh.1,by have := hh.2;unfold budget path;omega⟩

end Lantern.Reference.StateCopySize
