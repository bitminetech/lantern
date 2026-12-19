import LanternProofs.StateRelocationSafety

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

variable {isa : Isa} {ns : List Nat}
open StateCopySize (Scan)

theorem repTraceSafe {src dst len off : Nat} (he : Entry m a) (v : Transfer a src dst len) :
    Safe a (repTrace off src dst len) := by
  refine Safe.join (seriesSafe (len:=len) ?_ (by omega)) (by simp [Safe,Permit])
  intro j hj
  simp [Safe,Permit]
  exact ⟨source v he (by omega) (by omega),dest v he (by omega) (by omega)⟩

theorem visitSafe (he : Entry m a) (v : z.Valid m a.plan) (s : Scan m a.plan z i ns) :
    Safe a (visit isa a z i ns) := by
  have test : Safe a (scanTest isa) := by cases isa <;> simp [Safe,Permit,scanTest]
  induction ns generalizing i with
  | nil => exact test
  | cons n ns ih =>
    have g := promote (a:=a) (s.word he.layout v)
    have step : Safe a (scanStep a z i isa) := by
      cases isa <;> simp [Safe,Permit,scanStep,g]
    exact (test.join step).join (ih s.next)

theorem prepareSafe (he : Entry m a) (cur : Cursor m a.plan h (z::rs)) :
    Safe a (prepare isa a h z) := by
  have f := promote (a:=a) (cur.firstWord he.layout)
  have c := promote (a:=a) (cur.countWord he.layout)
  have r := promote (a:=a) (cur.tableWord (i:=8) he.layout (by decide) (by decide))
  have g := promote (a:=a) (cur.offsetWord he.layout)
  have head : Safe a (fetch a h isa ++ fields a h z isa) := by
    cases isa <;> simp [Safe,Permit,fetch,fields,f,c,r]
  unfold prepare
  split
  · rename_i hz
    have n : Safe a (nested a z isa) := by cases isa <;> simp [Safe,Permit,nested,g]
    exact head.join (n.join (visitSafe he cur.valid (Scan.start cur.valid hz)))
  · exact head.join (by cases isa <;> simp [Safe,Permit,flat])

theorem finishSafe (he : Entry m a) (cur : Cursor m a.plan h (z::rs))
    {next : List Tick} (nextSafe : Safe a next) :
    Safe a (finish isa a h pos z next) := by
  have w := promote (a:=a) (cur.roomWord he.layout)
  have d := promote (a:=a) (cur.tableWord (i:=16) he.layout (by decide) (by decide))
  have x := promote (a:=a) (cur.tableWord (i:=24) he.layout (by decide) (by decide))
  have y := promote (a:=a) (cur.tableWord (i:=32) he.layout (by decide) (by decide))
  have u := promote (a:=a) (cur.tableWord (i:=40) he.layout (by decide) (by decide))
  have hq : Safe a (query a h z isa) := by cases isa <;> simp [Safe,Permit,query,w,d,u]
  have hp : Safe a (product a h isa) := by cases isa <;> simp [Safe,Permit,product,x]
  have hr : Safe a (reserve a h z isa) := by
    cases isa <;> simp only [reserve] <;> (repeat' split) <;> simp [Safe,Permit,y]
  have ha : Safe a (advance isa) := by cases isa <;> simp [Safe,Permit,advance]
  have ht : Safe a (turn isa) := by cases isa <;> simp [Safe,Permit,turn]
  have ho : Safe a (overflow isa) := by cases isa <;> simp [Safe,Permit,overflow]
  unfold finish
  repeat' first | apply Safe.join | assumption | split

theorem patchGrant (he : Entry m a) (pl : Place m a h pos (z::rs))
    (ok : pos+z.used ≤ a.capacity) : Grant a true (a.out+z.row.field) 8 := by
  have := pl.field
  have := pl.lo
  have := he.outFit
  unfold Fits at this
  refine ⟨by unfold Fits; omega,fun q h => ?_⟩
  change Writable a q
  unfold Writable Within at *
  omega

theorem moveSafe (he : Entry m a) (pl : Place m a h pos (z::rs)) :
    Safe a (relocate isa a h pos z) := by
  have hdr := header he
  unfold relocate
  apply Safe.join (by cases isa <;> simp [Safe,Permit,checkPos,hdr])
  split
  · apply Safe.join (by cases isa <;> simp [Safe,Permit,checkRoom])
    split
    · rename_i ok
      have tbl := promote (a:=a) (pl.cur.firstWord he.layout)
      have offset := promote (a:=a) (pl.cur.offsetWord he.layout)
      have dst := patchGrant he pl ok
      have tr := pl.transfer he ok
      apply Safe.join (by cases isa <;> simp [Safe,Permit,patch,tbl,dst])
      split
      · simp [Safe]
      cases isa
      · exact Safe.join (Safe.join (by simp [Safe,Permit,offset]) (repTraceSafe he tr)) (by simp [Safe,Permit])
      · exact Safe.join (by simp [Safe,Permit,offset]) (loopSafe tr he)
      · exact Safe.join (by simp [Safe,Permit,offset]) (loopSafe tr he)
    · simp [Safe]
  · simp [Safe]

theorem routeSafe (he : Entry m a) (pl : Place m a h pos rs) :
    Safe a (route isa a h pos rs) := by
  induction rs generalizing h pos with
  | nil =>
    have g := promote (a:=a) (pl.cur.firstWord he.layout)
    have w := header he
    cases isa <;> simp [Safe,Permit,route,fetch,report,g,w]
  | cons z rs ih =>
    exact ((prepareSafe he pl.cur).join (moveSafe he pl)).join (finishSafe he pl.cur (ih pl.next))

theorem pathSafe (isa : Isa) (he : Entry m a) : Safe a (path a isa) := by
  have g := promote (a:=a) he.layout.fixedWord
  have w := header he
  unfold path opening
  refine Safe.join (Safe.join ?_ ?_) (routeSafe he (initial he))
  · cases isa <;> simp [Safe,Permit,beginAt,prefixCheck,g,w]
  split
  · rename_i ok
    have tr := moveFixed he ok
    cases isa
    · exact Safe.join (Safe.join (by simp [Safe,Permit]) (repTraceSafe he tr)) (by simp [Safe,Permit])
    · exact Safe.join (by simp [Safe,Permit]) (loopSafe tr he)
    · exact Safe.join (by simp [Safe,Permit]) (loopSafe tr he)
  · simp [Safe]

end Lantern.Proofs.BeaconStateCopy
