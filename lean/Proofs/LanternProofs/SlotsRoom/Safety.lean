import LanternProofs.SlotsRoom.Path

namespace Lantern.Reference.SlotsRoom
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

variable {left steps : Nat}

theorem scanSafe (he : Entry m a) (w : Walk m a p ns) :
    Bounded a (scan a isa p left ns) (4+12*ns.length) := by
  induction ns generalizing p left with
  | nil => cases isa <;> simp [scan,Bounded,Safe,scanTest,report,he.outWord]
  | cons n ns ih =>
    have pre : Bounded a (scanTest isa) 2 := by
      cases isa <;> simp [Bounded,Safe,scanTest]
    have curr : Bounded a (item p isa) 3 := by
      cases isa <;> simp [Bounded,Safe,item,w.word he]
    have tail : Bounded a (next isa) 4 := by
      cases isa <;> simp [Bounded,Safe,next]
    have reject : Bounded a (fail isa) 1 := by
      cases isa <;> simp [Bounded,Safe,fail]
    rw [scan,List.length_cons]
    split
    · exact pre.join (curr.join (tail.join (ih (left:=left-n) w.next) (Nat.le_refl _))
        (Nat.le_refl _)) (by omega)
    · exact pre.join (curr.join reject (Nat.le_refl _)) (by omega)

theorem moveSafe (he : Entry m a) (cur : Cursor m a h []) :
    Bounded a (move a isa h) (20+12*a.sizes.length) := by
  have tr := cur.endWord (i:=40) he (by decide) (by decide)
  have t : Bounded a (epochTest isa) 2 := by
    cases isa <;> simp [Bounded,Safe,epochTest]
  have stop : Bounded a (report a isa) 2 := by
    cases isa <;> simp [Bounded,Safe,report,he.outWord]
  have test : Bounded a (pendingTest a h isa) 3 := by
    cases isa <;> simp [Bounded,Safe,pendingTest,tr]
  unfold move
  split
  · exact t.join stop (by omega)
  split
  · exact t.join (test.join stop (Nat.le_refl _)) (by omega)
  next ne =>
    have v := he.pending ne
    have x : Grant a false (a.state+a.prev) := v.refWord (i:=0) he (by decide) (by decide)
    have y := v.refWord (i:=16) he (by decide) (by decide)
    have z := v.refWord (i:=24) he (by decide) (by decide)
    have b : Bounded a (beginScan a isa) 7 := by
      cases isa <;> simp [Bounded,Safe,beginScan,x,y,z]
    exact t.join (test.join (b.join (scanSafe (left:=a.current-a.prior) he (v.start he))
      (Nat.le_refl _)) (Nat.le_refl _)) (by omega)

theorem checkSafe (he : Entry m a) (cur : Cursor m a h rs) :
    Bounded a (check a isa h steps rs) (40+32*rs.length+12*a.sizes.length) := by
  have reject : Bounded a (fail isa) 1 := by
    cases isa <;> simp [Bounded,Safe,fail]
  induction rs generalizing h steps with
  | nil =>
    have v := cur.firstWord he
    have x := cur.endWord (i:=8) he (by decide) (by decide)
    have y := cur.endWord (i:=16) he (by decide) (by decide)
    have z := cur.endWord (i:=24) he (by decide) (by decide)
    have w := cur.endWord (i:=32) he (by decide) (by decide)
    have f : Bounded a (fetch a h isa) 3 := by
      cases isa <;> simp [Bounded,Safe,fetch,v]
    have g : Bounded a (registryLoad a h isa) 6 := by
      cases isa <;> simp [Bounded,Safe,registryLoad,x,y,he.regWord]
    have r : Bounded a (scratchCheck a h isa) 6 := by
      cases isa <;> simp [Bounded,Safe,scratchCheck,z,w]
    rw [check]
    split
    · exact f.join (g.join (r.join (moveSafe he cur) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
    · exact f.join (g.join (r.join reject (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
  | cons z rs ih =>
    have u := cur.firstWord he
    have v := cur.tableWord (i:=8) he (by decide) (by decide)
    have w := cur.tableWord (i:=16) he (by decide) (by decide)
    have x := cur.tableWord (i:=24) he (by decide) (by decide)
    have y := cur.tableWord (i:=32) he (by decide) (by decide)
    have f : Bounded a (fetch a h isa) 3 := by
      cases isa <;> simp [Bounded,Safe,fetch,u]
    have l : Bounded a (limit a h isa) 3 := by
      cases isa <;> simp [Bounded,Safe,limit,y]
    have g : Bounded a (checkEnd a h z isa) 3 := by
      cases isa <;> simp [Bounded,Safe,checkEnd,v,cur.followingWord he]
    have r : Bounded a (checkUsed a h z isa) 7 := by
      cases isa <;> simp [Bounded,Safe,checkUsed,w,cur.offsetWord he,cur.countWord he]
    have c : Bounded a (checkNeed a h isa) 4 := by
      cases isa <;> simp [Bounded,Safe,checkNeed,x]
    have b : Bounded a (turn isa) 3 := by
      cases isa <;> simp [Bounded,Safe,turn]
    rw [check,List.length_cons]
    split
    · split
      · exact f.join (l.join (g.join (r.join (c.join
          (b.join (ih (steps:=a.epochs) cur.next) (Nat.le_refl _)) (Nat.le_refl _))
          (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
      · exact f.join (l.join (g.join (r.join (c.join reject (Nat.le_refl _))
          (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
    · exact f.join (l.join reject (Nat.le_refl _)) (by omega)

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path a isa) ∧ (path a isa).length + 1 ≤ budget a := by
  have f : Bounded a (first a isa) 6 := by
    cases isa <;> simp [Bounded,Safe,first,he.scratchWord,he.extraWord]
  have x : Grant a false a.table := he.shiftWord 0 (by decide)
  have y := he.shiftWord 8 (by decide)
  have e : Bounded a (epochs a isa) 10 := by
    cases isa <;> simp only [epochs,correction] <;> first | split | skip
    all_goals simp [Bounded,Safe,epochHead,epochZero,he.nowWord,he.slotWord,x]
  have b : Bounded a (batches a isa) 9 := by
    cases isa <;> simp only [batches,correction] <;> first | split | skip
    all_goals simp [Bounded,Safe,batchHead,batchZero,offset,y]
  have reject : Bounded a (fail isa) 1 := by
    cases isa <;> simp [Bounded,Safe,fail]
  have result : Bounded a (path a isa) (budget a - 1) := by
    unfold path budget
    split
    · exact f.join (e.join (b.join (checkSafe (steps:=a.batches) he he.start)
        (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
    · exact f.join reject (by omega)
  exact ⟨result.1,by have := result.2;unfold budget at *;omega⟩

end Lantern.Reference.SlotsRoom
