import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Progress

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

inductive Touch where
  | none
  | read (p : Nat)
  | write (p : Nat)

abbrev Tick := Nat × Touch

def Safe (a : Args) (l : List Tick) :=
  ∀ x ∈ l, match x.2 with
    | .none => True
    | .read p => Grant a false p
    | .write p => Grant a true p

theorem safeAppend {xs ys : List Tick} (x : Safe a xs) (y : Safe a ys) : Safe a (xs++ys) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (x z) (y z)

theorem safeNil : Safe a [] := by simp [Safe]

def opening (a : Args) : Isa → List Tick
  | .arm64 => [(0,.read a.validators),(4,.read a.table),(8,.none),(12,.none),(16,.none)]
  | .x86_64 => [(14,.read a.validators),(17,.none),(20,.none),(23,.read a.table),(26,.none),(30,.none),(34,.none)]
  | .riscv64 => [(0,.read a.validators),(4,.read a.table),(8,.none),(12,.none),(16,.none)]

def fetch (a : Args) (h : Nat) : Isa → List Tick
  | .arm64 => [(20,.read (a.table+h+16)),(24,.none)]
  | .x86_64 => [(38,.read (a.table+h+16)),(43,.none),(46,.none)]
  | .riscv64 => [(20,.read (a.table+h+16)),(24,.none)]

def rounding (a : Args) (h : Nat) : Isa → List Tick
  | .arm64 => [(28,.read (a.table+h+0)),(32,.none),(36,.read (a.table+h+8)),(40,.none)]
  | .x86_64 => [(48,.read (a.table+h+0)),(52,.none),(55,.read (a.table+h+8)),(60,.none)]
  | .riscv64 => [(28,.read (a.table+h+0)),(32,.none),(36,.read (a.table+h+8)),(40,.none)]

def clipping (a : Args) (h : Nat) (r : Row) : Isa → List Tick
  | .arm64 => [(44,.read (a.table+h+32)),(48,.none),(52,.none),(56,.read (a.table+h+40)),(60,.none),(64,.none),(68,.read (a.table+h+24)),(72,.none),(76,.none),(80,.none)]
  | .x86_64 => [(63,.read (a.table+h+32)),(68,.none),(70,.none),(73,.none),(77,.read (a.table+h+40)),(82,.none),(85,.none),(89,.read (a.table+h+24)),(94,.none),(97,.none),(99,.none)]
  | .riscv64 => [(44,.read (a.table+h+32)),(48,.none)] ++
      (if r.leaves a.count < r.prior then [(52,.none),(56,.none)] else [(60,.none)]) ++
      [(64,.read (a.table+h+40)),(68,.none)] ++ (if r.leaves a.count-r.prior < r.limit then [] else [(72,.none)]) ++
      [(76,.read (a.table+h+24)),(80,.none),(84,.none),(88,.none)]

def levelSum : Isa → List Tick
  | .arm64 => [(84,.none),(88,.none),(92,.none),(96,.none),(100,.none),(104,.none)]
  | .x86_64 => [(102,.none),(105,.none),(109,.none),(113,.none),(116,.none),(120,.none)]
  | .riscv64 => [(92,.none),(96,.none),(100,.none),(104,.none),(108,.none),(112,.none)]

def halve : Isa → List Tick
  | .arm64 => [(108,.none),(112,.none),(116,.none)]
  | .x86_64 => [(122,.none),(126,.none),(129,.none)]
  | .riscv64 => [(116,.none),(120,.none),(124,.none)]

def offsets : Isa → List Tick
  | .arm64 => [(120,.none),(124,.none),(128,.none),(132,.none),(136,.none),(140,.none),(144,.none)]
  | .x86_64 => [(131,.none),(134,.none),(138,.none),(141,.none),(145,.none),(147,.none),(150,.none)]
  | .riscv64 => [(128,.none),(132,.none),(136,.none),(140,.none),(144,.none),(148,.none),(152,.none)]

def multiply : Isa → List Tick
  | .arm64 => [(148,.none),(152,.none),(156,.none)]
  | .x86_64 => [(152,.none),(155,.none),(158,.none),(162,.none)]
  | .riscv64 => [(156,.none),(160,.none),(164,.none)]

def selectOut : Isa → List Tick
  | .arm64 => [(160,.none)]
  | .x86_64 => [(165,.none),(168,.none)]
  | .riscv64 => [(168,.none)]

def writeRow (a : Args) (h : Nat) : Isa → List Tick
  | .arm64 => [(164,.write (a.base+h+0)),(168,.write (a.base+h+8)),(172,.write (a.base+h+16)),(176,.write (a.base+h+24)),(180,.write (a.base+h+32)),(184,.write (a.base+h+40)),(188,.none),(192,.none)]
  | .x86_64 => [(170,.write (a.base+h+0)),(174,.write (a.base+h+8)),(182,.write (a.base+h+16)),(186,.write (a.base+h+24)),(190,.write (a.base+h+32)),(194,.write (a.base+h+40)),(198,.none),(202,.none)]
  | .riscv64 => [(172,.write (a.base+h+0)),(176,.write (a.base+h+8)),(180,.write (a.base+h+16)),(184,.write (a.base+h+24)),(188,.write (a.base+h+32)),(192,.write (a.base+h+40)),(196,.none),(200,.none)]

def clearTest : Isa → List Tick
  | .arm64 => [(196,.none)]
  | .x86_64 => [(206,.none),(209,.none)]
  | .riscv64 => [(204,.none)]

def clearWord (p : Nat) : Isa → List Tick
  | .arm64 => [(200,.write p),(204,.none),(208,.none),(212,.none)]
  | .x86_64 => [(211,.write p),(218,.none),(222,.none),(226,.none)]
  | .riscv64 => [(208,.write p),(212,.none),(216,.none),(220,.none)]

def turn : Isa → List Tick
  | .arm64 => [(216,.none),(220,.none),(224,.none)]
  | .x86_64 => [(228,.none),(232,.none),(235,.none)]
  | .riscv64 => [(224,.none),(228,.none)]

def report (a : Args) : Isa → List Tick
  | .arm64 => [(228,.write a.size)]
  | .x86_64 => [(241,.write a.size)]
  | .riscv64 => [(232,.write a.size)]

def prepare (a : Args) (h : Nat) (r : Row) (isa : Isa) :=
  fetch a h isa ++ (if r.fixed = 0 then rounding a h isa else []) ++ clipping a h r isa

def reduction (isa : Isa) (n : Nat) : List Tick :=
  levelSum isa ++ if n ≤ 1 then [] else halve isa ++ reduction isa ((n+1)/2)
termination_by n
decreasing_by omega

def position (r : Row) (isa : Isa) :=
  offsets isa ++ if r.width = 0 then [] else multiply isa

def clearing (isa : Isa) (p : Nat) : Nat → List Tick
  | 0 => clearTest isa
  | n+1 => clearTest isa ++ clearWord p isa ++ clearing isa (p+8) n

def emit (a : Args) (h pos : Nat) (r : Row) (isa : Isa) :=
  selectOut isa ++ if a.trees = 0 then [] else
    writeRow a h isa ++ clearing isa (a.base+r.dirty a.count pos) (levels (r.cap a.count)).2

def route (a : Args) (isa : Isa) (h pos : Nat) : List Row → List Tick
  | [] => report a isa
  | r::rs => prepare a h r isa ++ (reduction isa (r.cap a.count) ++ (position r isa ++
      (emit a h pos r isa ++ (turn isa ++ route a isa (h+48) (r.next a.count pos) rs))))

def path (a : Args) (isa : Isa) := opening a isa ++ route a isa 24 (header a.rows) a.rows

end Lantern.Reference.SrLayout
