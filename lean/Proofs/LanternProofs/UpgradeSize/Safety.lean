import LanternReference.SaturatingSub
import LanternProofs.UpgradeSize.Path

namespace Lantern.Reference.UpgradeSize
open Lantern.Models Lantern.Contract
open StateCopySize (Row)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {isa : Isa}

def Bounded (a : Args) (xs : List Tick) (n : Nat) := Safe a xs ∧ xs.length ≤ n

theorem Bounded.join {xs ys : List Tick} (x : Bounded a xs i) (y : Bounded a ys j)
    (h : i+j ≤ n) : Bounded a (xs++ys) n :=
  ⟨safeAppend x.1 y.1, by rw [List.length_append];have := x.2;have := y.2;omega⟩

theorem prepareSafe (he : Entry m a) (cur : Cursor m a h (z::rs)) :
    Bounded a (prepare isa a h z) 8 := by
  have f := cur.firstWord he
  have c := cur.countWord he
  have r := cur.tableWord (i:=8) he (by decide) (by decide)
  cases isa <;> simp [Bounded,Safe,prepare,fetch,fields,f,c,r]

theorem finishSafe (he : Entry m a) (cur : Cursor m a h (z::rs))
    {next : List Tick} (nextSafe : Bounded a next n) :
    Bounded a (finish isa a h pos z next) (40+n) := by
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
  · apply hq.join (j:=34+n) _ (by omega)
    split
    · apply hp.join (j:=30+n) _ (by omega)
      split
      · apply hr.join (j:=24+n) _ (by omega)
        split
        · exact ha.join (ht.join nextSafe (Nat.le_refl _)) (by omega)
        · exact ha.join ho (by omega)
      · exact hr.join ho (by omega)
    · exact hp.join ho (by omega)
  · exact hq.join ho (by omega)

theorem successSafe (he : Entry m a) : Bounded a (success isa a) 2 := by
  cases isa <;> simp [Bounded,Safe,success,publish,ok,he.sizeWord]

theorem loopSafe (he : Entry m a) (lt : i+n = a.count) :
    Bounded a (loop isa a pos i n) (4+24*n) := by
  induction n generalizing i pos with
  | zero =>
    rw [loop]
    have guard : Bounded a (if a.other = 0 then testB isa else testD isa) 2 := by
      cases isa <;> split <;> simp [Bounded,Safe,testB,testD]
    exact guard.join (successSafe he) (by omega)
  | succ n ih =>
    have hi : i < a.count := by omega
    have g := he.source.credWord he hi
    have check : Bounded a (checks isa a i) 12 := by
      unfold checks
      split
      · cases isa <;> simp [Bounded,Safe,testB,credB,g]
      next ne =>
        have act := he.source.actWord he hi ne
        have bal := he.source.payWord he hi ne
        cases isa <;> (repeat' split) <;> simp [Bounded,Safe,testD,activeD,credD,payD,g,act,bal]
    have add : Bounded a (bump isa a i) 3 := by
      unfold bump
      cases isa <;> (repeat' split) <;> simp [Bounded,Safe,addB,addD]
    have next : Bounded a (scanNext isa a) 4 := by
      unfold scanNext
      cases isa <;> split <;> simp [Bounded,Safe,nextB,nextD]
    rw [loop]
    apply (check.join add (Nat.le_refl _)).join (j:=8+24*n) _ (by omega)
    split
    · exact next.join (ih (by omega)) (by omega)
    · cases isa <;> simp [Bounded,Safe,overflow] <;> omega

theorem finalSafe (he : Entry m a) (cur : Cursor m a h []) :
    Bounded a (finalSteps isa a h pos) (48+24*a.count) := by
  have f := cur.firstWord he
  have u := cur.endWord (i:=8) he (by decide) (by decide)
  have v := cur.endWord (i:=16) he (by decide) (by decide)
  have w := cur.endWord (i:=24) he (by decide) (by decide)
  have := he.stateAligned
  have := he.source.fit
  have := he.source.aligned
  have := he.source.otherFit
  have := he.source.otherAligned
  have x := he.stateWord (p:=a.state+a.field) (by omega) (by omega) (by omega)
  have y := he.stateWord (p:=a.state+a.field+8) (by omega) (by omega) (by omega)
  have z := he.stateWord (p:=a.state+a.other) (by omega) (by omega) (by omega)
  have head : Bounded a (fetch a h isa ++ selectList a h isa) 6 := by
    cases isa <;> simp [Bounded,Safe,fetch,selectList,f,u]
  have extra : Bounded a (source a h isa ++ if a.other = 0 then [] else balances a h isa) 12 := by
    cases isa <;> split <;> simp [Bounded,Safe,source,balances,v,w,x,y,z]
  unfold finalSteps
  split
  · exact head.join (successSafe he) (by omega)
  · exact head.join (extra.join (loopSafe he (by omega)) (Nat.le_refl _)) (by omega)

theorem routeSafe (he : Entry m a) (cur : Cursor m a h rs) :
    Bounded a (route isa a h pos rs) (48+24*a.count+48*rs.length) := by
  induction rs generalizing h pos with
  | nil => exact finalSafe he cur
  | cons z rs ih =>
    rw [route,List.length_cons]
    exact (prepareSafe he cur).join (finishSafe he cur (ih cur.next)) (by omega)

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path a isa) ∧ (path a isa).length + 1 ≤ budget a := by
  have op : Bounded a (opening a isa) 8 := by
    cases isa <;> simp [Bounded,Safe,opening,he.fixedWord]
  have hh := op.join (routeSafe (pos:=a.fixed) (isa:=isa) he he.start) (Nat.le_refl _)
  exact ⟨hh.1,by have := hh.2;unfold budget path;omega⟩

end Lantern.Reference.UpgradeSize
