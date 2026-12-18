import LanternReference.SaturatingSub
import LanternProofs.StateCopySize.Math

namespace Lantern.Reference.StateCopySize
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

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
  | .riscv64 => [(24,.none),(28,.read (a.state+z.row.field+8)),(32,.read (a.table+h+8)),(36,.none)]

def flat : Isa → List Tick
  | .x86_64 => [(38,.none),(41,.none),(45,.none)]
  | .arm64 => [(40,.none),(44,.none)]
  | .riscv64 => [(40,.none),(44,.none),(48,.none)]

def nested (a : Args) (z : Part) : Isa → List Tick
  | .x86_64 => [(47,.read (a.state+z.row.field)),(50,.none),(53,.none)]
  | .arm64 => [(48,.read (a.state+z.row.field)),(52,.none),(56,.none)]
  | .riscv64 => [(52,.read (a.state+z.row.field)),(56,.none),(60,.none)]

def scanTest : Isa → List Tick
  | .x86_64 => [(56,.none),(59,.none)]
  | .arm64 => [(60,.none)]
  | .riscv64 => [(64,.none)]

def scanStep (a : Args) (z : Part) (i : Nat) : Isa → List Tick
  | .x86_64 => [(61,.read (a.state+z.offset+i)),(64,.none),(67,.none),(70,.none),(74,.none)]
  | .arm64 => [(64,.read (a.state+z.offset+i)),(68,.none),(72,.none),(76,.none),(80,.none)]
  | .riscv64 => [(68,.read (a.state+z.offset+i)),(72,.none),(76,.none),(80,.none),(84,.none)]

def query (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(76,.read (a.table+h+16)),(80,.none),(83,.read (a.room+z.row.room)),(86,.read (a.table+h+40)),(90,.none),(93,.none)]
  | .arm64 => [(84,.read (a.table+h+16)),(88,.none),(92,.read (a.room+z.row.room)),(96,.read (a.table+h+40)),(100,.none),(104,.none)]
  | .riscv64 => [(88,.read (a.table+h+16)),(92,.none),(96,.read (a.room+z.row.room)),(100,.read (a.table+h+40)),(104,.none)]

def product (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(95,.read (a.table+h+24)),(99,.none),(103,.none),(106,.none)]
  | .arm64 => [(108,.read (a.table+h+24)),(112,.none),(116,.none),(120,.none)]
  | .riscv64 => [(108,.read (a.table+h+24)),(112,.none),(116,.none),(120,.none)]

def reserve (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(108,.read (a.table+h+32)),(112,.none),(115,.none),(119,.none),(123,.none)]
  | .arm64 => [(124,.read (a.table+h+32)),(128,.none),(132,.none),(136,.none),(140,.none)]
  | .riscv64 => [(124,.read (a.table+h+32)),(128,.none)] ++ (if z.used+z.request < z.row.minimum then [(132,.none)] else []) ++ [(136,.none),(140,.none)]

def advance : Isa → List Tick
  | .x86_64 => [(125,.none),(129,.none),(133,.none),(136,.none)]
  | .arm64 => [(144,.none),(148,.none),(152,.none),(156,.none)]
  | .riscv64 => [(144,.none),(148,.none),(152,.none),(156,.none)]

def turn : Isa → List Tick
  | .x86_64 => [(138,.none),(142,.none)]
  | .arm64 => [(160,.none),(164,.none)]
  | .riscv64 => [(160,.none),(164,.none)]

def publish (a : Args) : Isa → List Tick
  | .x86_64 => [(147,.write a.size)]
  | .arm64 => [(168,.write a.size)]
  | .riscv64 => [(168,.write a.size)]

def ok : Isa → List Tick
  | .x86_64 => [(150,.none)]
  | .arm64 => [(172,.none)]
  | .riscv64 => [(172,.none)]

def overflow : Isa → List Tick
  | .x86_64 => [(153,.none)]
  | .arm64 => [(180,.none)]
  | .riscv64 => [(180,.none)]


def visit (isa : Isa) (a : Args) (z : Part) (i : Nat) : List Nat → List Tick
  | [] => scanTest isa
  | n::ns => scanTest isa ++ scanStep a z i isa ++ visit isa a z (i+n) ns

def prepare (isa : Isa) (a : Args) (h : Nat) (z : Part) :=
  fetch a h isa ++ fields a h z isa ++
    (if z.row.stride = 0 then nested a z isa ++ visit isa a z 0 z.sizes else flat isa)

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
  | [] => fetch a h isa ++ publish a isa ++ ok isa
  | z::rs => prepare isa a h z ++ finish isa a h pos z (route isa a (h+48) (pos+z.space) rs)

def path (a : Args) (isa : Isa) := opening a isa ++ route isa a 8 a.fixed a.parts

end Lantern.Reference.StateCopySize
