import LanternReference.SaturatingSub
import LanternProofs.UpgradeSize.Math

namespace Lantern.Reference.UpgradeSize
open Lantern.Models Lantern.Contract
open StateCopySize (Row)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

inductive Touch where
  | none
  | read (p : Nat)
  | byte (p : Nat)
  | write (p : Nat)

abbrev Tick := Nat × Touch

def Safe (a : Args) (l : List Tick) :=
  ∀ x ∈ l, match x.2 with
    | .none => True
    | .read p => Grant a false p
    | .byte p => Grant a false p
    | .write p => Grant a true p

theorem safeAppend {xs ys : List Tick} (x : Safe a xs) (y : Safe a ys) : Safe a (xs++ys) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (x z) (y z)

theorem safeNil : Safe a [] := by simp [Safe]

def opening (a : Args) : Isa → List Tick
  | .x86_64 => [(0,.none),(7,.read a.table),(10,.none)]
  | .arm64 => [(0,.none),(4,.none),(8,.read a.table),(12,.none)]
  | .riscv64 => [(0,.none),(4,.none),(8,.read a.table),(12,.none)]

def fetch (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(14,.read (a.table+h)),(17,.none),(20,.none)]
  | .arm64 => [(16,.read (a.table+h)),(20,.none)]
  | .riscv64 => [(16,.read (a.table+h)),(20,.none)]

def fields (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(22,.none),(25,.read (a.state+z.row.field+8)),(29,.read (a.table+h+8)),(33,.none),(36,.none)]
  | .arm64 => [(24,.none),(28,.read (a.state+z.row.field+8)),(32,.read (a.table+h+8)),(36,.none)]
  | .riscv64 => [(24,.none),(28,.read (a.state+z.row.field+8)),(32,.read (a.table+h+8)),(36,.none),(40,.none)]

def query (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(40,.read (a.table+h+16)),(44,.none),(47,.read (a.room+z.row.room)),(50,.read (a.table+h+40)),(54,.none),(57,.none)]
  | .arm64 => [(40,.read (a.table+h+16)),(44,.none),(48,.read (a.room+z.row.room)),(52,.read (a.table+h+40)),(56,.none),(60,.none)]
  | .riscv64 => [(44,.read (a.table+h+16)),(48,.none),(52,.read (a.room+z.row.room)),(56,.read (a.table+h+40)),(60,.none)]

def product (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(63,.read (a.table+h+24)),(67,.none),(71,.none),(74,.none)]
  | .arm64 => [(64,.read (a.table+h+24)),(68,.none),(72,.none),(76,.none)]
  | .riscv64 => [(64,.read (a.table+h+24)),(68,.none),(72,.none),(76,.none)]

def reserve (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(80,.read (a.table+h+32)),(84,.none),(87,.none),(91,.none),(95,.none)]
  | .arm64 => [(80,.read (a.table+h+32)),(84,.none),(88,.none),(92,.none),(96,.none)]
  | .riscv64 => [(80,.read (a.table+h+32)),(84,.none)] ++ (if z.used+z.request < z.row.minimum then [(88,.none)] else []) ++ [(92,.none),(96,.none)]

def advance : Isa → List Tick
  | .x86_64 => [(101,.none),(105,.none),(109,.none),(112,.none)]
  | .arm64 => [(100,.none),(104,.none),(108,.none),(112,.none)]
  | .riscv64 => [(100,.none),(104,.none),(108,.none),(112,.none)]

def turn : Isa → List Tick
  | .x86_64 => [(118,.none),(122,.none)]
  | .arm64 => [(116,.none),(120,.none)]
  | .riscv64 => [(116,.none),(120,.none)]

def publish (a : Args) : Isa → List Tick
  | .x86_64 => [(247,.write a.size)]
  | .arm64 => [(272,.write a.size)]
  | .riscv64 => [(276,.write a.size)]

def ok  : Isa → List Tick
  | .x86_64 => [(250,.none)]
  | .arm64 => [(276,.none)]
  | .riscv64 => [(280,.none)]

def overflow  : Isa → List Tick
  | .x86_64 => [(253,.none)]
  | .arm64 => [(284,.none)]
  | .riscv64 => [(288,.none)]

def selectList (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(124,.read (a.table+h+8)),(128,.none),(131,.none)]
  | .arm64 => [(124,.read (a.table+h+8)),(128,.none)]
  | .riscv64 => [(124,.read (a.table+h+8)),(128,.none)]

def source (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(133,.none),(136,.read (a.state+a.field+8)),(140,.read (a.state+a.field)),(143,.none),(146,.read (a.table+h+16)),(150,.none),(153,.none)]
  | .arm64 => [(132,.none),(136,.read (a.state+a.field+8)),(140,.read (a.state+a.field)),(144,.none),(148,.read (a.table+h+16)),(152,.none)]
  | .riscv64 => [(132,.none),(136,.read (a.state+a.field+8)),(140,.read (a.state+a.field)),(144,.none),(148,.read (a.table+h+16)),(152,.none)]

def balances (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(155,.none),(158,.read (a.state+a.other)),(161,.none),(164,.read (a.table+h+24))]
  | .arm64 => [(156,.none),(160,.read (a.state+a.other)),(164,.none),(168,.read (a.table+h+24))]
  | .riscv64 => [(156,.none),(160,.read (a.state+a.other)),(164,.none),(168,.read (a.table+h+24))]

def testD  : Isa → List Tick
  | .x86_64 => [(168,.none),(171,.none)]
  | .arm64 => [(172,.none)]
  | .riscv64 => [(172,.none)]

def activeD (a : Args) (i : Nat) : Isa → List Tick
  | .x86_64 => [(173,.read (a.item i+104)),(178,.none)]
  | .arm64 => [(176,.read (a.item i+104)),(180,.none),(184,.none)]
  | .riscv64 => [(176,.read (a.item i+104)),(180,.none),(184,.none)]

def credD (a : Args) (i : Nat) : Isa → List Tick
  | .x86_64 => [(180,.byte (a.item i+48)),(184,.none)]
  | .arm64 => [(188,.byte (a.item i+48)),(192,.none),(196,.none)]
  | .riscv64 => [(188,.byte (a.item i+48)),(192,.none),(196,.none)]

def payD (a : Args) (i : Nat) : Isa → List Tick
  | .x86_64 => [(186,.read (a.pay i)),(189,.none)]
  | .arm64 => [(200,.read (a.pay i)),(204,.none),(208,.none)]
  | .riscv64 => [(200,.read (a.pay i)),(204,.none)]

def addD  : Isa → List Tick
  | .x86_64 => [(191,.none),(198,.none)]
  | .arm64 => [(212,.none),(216,.none)]
  | .riscv64 => [(208,.none),(212,.none),(216,.none)]

def nextD  : Isa → List Tick
  | .x86_64 => [(200,.none),(207,.none),(211,.none),(215,.none)]
  | .arm64 => [(220,.none),(224,.none),(228,.none),(232,.none)]
  | .riscv64 => [(220,.none),(224,.none),(228,.none),(232,.none)]

def testB  : Isa → List Tick
  | .x86_64 => [(217,.none),(220,.none)]
  | .arm64 => [(236,.none)]
  | .riscv64 => [(236,.none)]

def credB (a : Args) (i : Nat) : Isa → List Tick
  | .x86_64 => [(222,.byte (a.item i+48)),(226,.none)]
  | .arm64 => [(240,.byte (a.item i+48)),(244,.none),(248,.none)]
  | .riscv64 => [(240,.byte (a.item i+48)),(244,.none),(248,.none)]

def addB  : Isa → List Tick
  | .x86_64 => [(228,.none),(232,.none)]
  | .arm64 => [(252,.none),(256,.none)]
  | .riscv64 => [(252,.none),(256,.none),(260,.none)]

def nextB  : Isa → List Tick
  | .x86_64 => [(234,.none),(241,.none),(245,.none)]
  | .arm64 => [(260,.none),(264,.none),(268,.none)]
  | .riscv64 => [(264,.none),(268,.none),(272,.none)]

def checks (isa : Isa) (a : Args) (i : Nat) :=
  if a.other = 0 then testB isa ++ credB a i isa else
    testD isa ++ activeD a i isa ++
      (if (a.record i).activation = 18446744073709551615 then []
       else credD a i isa ++ (if (a.record i).credential = 2#8 then payD a i isa else []))

def bump (isa : Isa) (a : Args) (i : Nat) :=
  if a.queued i then (if a.other = 0 then addB isa else addD isa) else []

def scanNext (isa : Isa) (a : Args) := if a.other = 0 then nextB isa else nextD isa

def plus (a : Args) (i pos : Nat) := if a.queued i then pos+a.width else pos

def success (isa : Isa) (a : Args) := publish a isa ++ ok isa

def loop (isa : Isa) (a : Args) (pos i : Nat) : Nat → List Tick
  | 0 => (if a.other = 0 then testB isa else testD isa) ++ success isa a
  | n+1 => (checks isa a i ++ bump isa a i) ++
      if plus a i pos < cap then scanNext isa a ++ loop isa a (plus a i pos) (i+1) n
      else overflow isa

def finalSteps (isa : Isa) (a : Args) (h pos : Nat) :=
  (fetch a h isa ++ selectList a h isa) ++
    if a.field = 0 then success isa a else
      (source a h isa ++ if a.other = 0 then [] else balances a h isa) ++ loop isa a pos 0 a.count

def prepare (isa : Isa) (a : Args) (h : Nat) (z : Part) :=
  fetch a h isa ++ fields a h z isa

def finish (isa : Isa) (a : Args) (h pos : Nat) (z : Part) (next : List Tick) :=
  query a h z isa ++
    if z.extra ≤ z.row.limit then product a h isa ++
      (if z.used + z.request < cap then reserve a h z isa ++
        (if z.allotted + 7 < cap then advance isa ++
          (if pos + z.space < cap then turn isa ++ next else overflow isa)
        else overflow isa)
      else overflow isa)
    else overflow isa

def route (isa : Isa) (a : Args) (h pos : Nat) : List Part → List Tick
  | [] => finalSteps isa a h pos
  | z::rs => prepare isa a h z ++ finish isa a h pos z (route isa a (h+48) (pos+z.space) rs)

def path (a : Args) (isa : Isa) := opening a isa ++ route isa a 8 a.fixed a.parts

end Lantern.Reference.UpgradeSize
