import LanternProofs.StateRelocationMemory

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

inductive Touch where
  | none
  | read (p : Nat)
  | write (p : Nat)
  | byte (store : Bool) (p : Nat)
  | pair (store : Bool) (p : Nat)
  | repeatMove (src dst len : Nat)

abbrev Tick := Nat × Touch


open StateCopySize (Scan)
variable {isa : Isa} {ns : List Nat}

def beginAt (a : Args) : Isa → List Tick
  | .x86_64 => [(0,.none),(7,.read a.table),(10,.none)]
  | .arm64 => [(0,.none),(4,.none),(8,.read a.table),(12,.none)]
  | .riscv64 => [(0,.none),(4,.none),(8,.read a.table),(12,.none)]

def fetch (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(60,.read (a.table+h)),(63,.none),(66,.none)]
  | .arm64 => [(48,.read (a.table+h)),(52,.none)]
  | .riscv64 => [(44,.read (a.table+h)),(48,.none)]

def fields (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(72,.none),(75,.read (a.state+z.row.field+8)),(79,.read (a.table+h+8)),(83,.none),(86,.none)]
  | .arm64 => [(56,.none),(60,.read (a.state+z.row.field+8)),(64,.read (a.table+h+8)),(68,.none)]
  | .riscv64 => [(52,.none),(56,.read (a.state+z.row.field+8)),(60,.read (a.table+h+8)),(64,.none)]

def flat : Isa → List Tick
  | .x86_64 => [(88,.none),(91,.none),(95,.none)]
  | .arm64 => [(72,.none),(76,.none)]
  | .riscv64 => [(68,.none),(72,.none),(76,.none)]

def nested (a : Args) (z : Part) : Isa → List Tick
  | .x86_64 => [(97,.read (a.state+z.row.field)),(100,.none),(103,.none)]
  | .arm64 => [(80,.read (a.state+z.row.field)),(84,.none),(88,.none)]
  | .riscv64 => [(80,.read (a.state+z.row.field)),(84,.none),(88,.none)]

def scanTest : Isa → List Tick
  | .x86_64 => [(106,.none),(109,.none)]
  | .arm64 => [(92,.none)]
  | .riscv64 => [(92,.none)]

def scanStep (a : Args) (z : Part) (i : Nat) : Isa → List Tick
  | .x86_64 => [(111,.read (a.state+z.offset+i)),(114,.none),(117,.none),(120,.none),(124,.none)]
  | .arm64 => [(96,.read (a.state+z.offset+i)),(100,.none),(104,.none),(108,.none),(112,.none)]
  | .riscv64 => [(96,.read (a.state+z.offset+i)),(100,.none),(104,.none),(108,.none),(112,.none)]

def query (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(187,.read (a.table+h+16)),(191,.none),(194,.read (a.room+z.row.room)),(197,.read (a.table+h+40)),(201,.none),(204,.none)]
  | .arm64 => [(284,.read (a.table+h+16)),(288,.none),(292,.read (a.room+z.row.room)),(296,.read (a.table+h+40)),(300,.none),(304,.none)]
  | .riscv64 => [(288,.read (a.table+h+16)),(292,.none),(296,.read (a.room+z.row.room)),(300,.read (a.table+h+40)),(304,.none)]

def product (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(206,.read (a.table+h+24)),(210,.none),(214,.none),(217,.none)]
  | .arm64 => [(308,.read (a.table+h+24)),(312,.none),(316,.none),(320,.none)]
  | .riscv64 => [(308,.read (a.table+h+24)),(312,.none),(316,.none),(320,.none)]

def reserve (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(219,.read (a.table+h+32)),(223,.none),(226,.none),(230,.none),(234,.none)]
  | .arm64 => [(324,.read (a.table+h+32)),(328,.none),(332,.none),(336,.none),(340,.none)]
  | .riscv64 => [(324,.read (a.table+h+32)),(328,.none)] ++ (if z.used+z.request < z.row.minimum then [(332,.none)] else []) ++ [(336,.none),(340,.none)]

def advance : Isa → List Tick
  | .x86_64 => [(236,.none),(240,.none),(244,.none),(247,.none)]
  | .arm64 => [(344,.none),(348,.none),(352,.none),(356,.none)]
  | .riscv64 => [(344,.none),(348,.none),(352,.none),(356,.none)]

def turn : Isa → List Tick
  | .x86_64 => [(249,.none),(253,.none)]
  | .arm64 => [(360,.none),(364,.none)]
  | .riscv64 => [(360,.none),(364,.none)]


def bulk (src dst i : Nat) : Isa → List Tick
  | .arm64 => [(180,.pair false (src+i)),(184,.pair false (src+(i+32))),(188,.none),
    (192,.pair true (dst+i)),(196,.pair true (dst+(i+32))),(200,.none),
    (204,.none),(208,.none),(212,.none)]
  | .riscv64 => [(172,.none),(176,.read (src+i)),(180,.read (src+(i+8))),
    (184,.read (src+(i+16))),(188,.read (src+(i+24))),
    (192,.write (dst+i)),(196,.write (dst+(i+8))),(200,.write (dst+(i+16))),
    (204,.write (dst+(i+24))),(208,.none),(212,.none),(216,.none),(220,.none)]
  | .x86_64 => []

def word (src dst i : Nat) : Isa → List Tick
  | .arm64 => [(224,.read (src+i)),(228,.write (dst+i)),(232,.none),(236,.none),
    (240,.none),(244,.none),(248,.none)]
  | .riscv64 => [(228,.none),(232,.read (src+i)),(236,.write (dst+i)),(240,.none),
    (244,.none),(248,.none),(252,.none)]
  | .x86_64 => []

def byteStep (src dst i : Nat) : Isa → List Tick
  | .arm64 => [(256,.byte false (src+i)),(260,.byte true (dst+i)),(264,.none),
    (268,.none),(272,.none),(276,.none)]
  | .riscv64 => [(260,.byte false (src+i)),(264,.byte true (dst+i)),(268,.none),
    (272,.none),(276,.none),(280,.none)]
  | .x86_64 => []

def series (f : Nat → List Tick) (w i : Nat) : Nat → List Tick
  | 0 => []
  | n+1 => f i ++ series f w (i+w) n

def repTrace (off src dst len : Nat) :=
  series (fun j => [(off,Touch.repeatMove (src+j) (dst+j) 1)]) 1 0 len ++ [(off,.none)]

def chunk : Isa → Nat
  | .arm64 => 64
  | _ => 32

def copyLoop (isa : Isa) (src dst n : Nat) :=
  let w := chunk isa
  let x := n / w * w
  let y := x + n % w / 8 * 8
  (if isa = .arm64 then [(172,Touch.none),(176,.none)] else [(168,.none)]) ++
  series (fun i => bulk src dst i isa) w 0 (n/w) ++
  (if isa = .arm64 then [(216,.none),(220,.none)] else [(172,.none),(224,.none)]) ++
  series (fun i => word src dst i isa) 8 x (n%w/8) ++
  (if isa = .arm64 then [(252,.none)] else [(228,.none),(256,.none)]) ++
  series (fun i => byteStep src dst i isa) 1 y (n%8) ++
  (if isa = .arm64 then [(280,.none)] else [(284,.none)])

def prefixCheck (a : Args) : Isa → List Tick
  | .arm64 => [(16,.read a.out),(20,.none),(24,.none)]
  | .riscv64 => [(16,.read a.out),(20,.none)]
  | .x86_64 => [(14,.read a.out),(17,.none)]

def prefixCopy (a : Args) : Isa → List Tick
  | .arm64 => [(28,.none),(32,.none),(36,.none),(40,.none),(44,.none)] ++
      copyLoop .arm64 (a.state+8) (a.out+8) (a.fixed-8)
  | .riscv64 => [(24,.none),(28,.none),(32,.none),(36,.none),(40,.none)] ++
      copyLoop .riscv64 (a.state+8) (a.out+8) (a.fixed-8)
  | .x86_64 => [(19,.none),(22,.none),(25,.none),(28,.none),(31,.none),(35,.none),
    (38,.none),(42,.none),(45,.none)] ++
    repTrace 49 (a.state+8) (a.out+8) (a.fixed-8) ++ [
    (51,.none),(54,.none),(57,.none)]

def opening (a : Args) (isa : Isa) :=
  beginAt a isa ++ prefixCheck a isa ++ (if a.fixed ≤ a.capacity then prefixCopy a isa else [])

def checkPos (a : Args) : Isa → List Tick
  | .x86_64 => [(126,.read a.out),(129,.none),(132,.none)]
  | .arm64 => [(116,.read a.out),(120,.none),(124,.none)]
  | .riscv64 => [(116,.read a.out),(120,.none)]

def checkRoom : Isa → List Tick
  | .x86_64 => [(134,.none),(137,.none)]
  | .arm64 => [(128,.none),(132,.none)]
  | .riscv64 => [(124,.none),(128,.none)]

def patch (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(139,.read (a.table+h)),(142,.write (a.out+z.row.field)),(146,.none),(149,.none)]
  | .arm64 => [(136,.read (a.table+h)),(140,.none),(144,.write (a.out+z.row.field)),(148,.none)]
  | .riscv64 => [(132,.read (a.table+h)),(136,.none),(140,.write (a.out+z.row.field)),(144,.none)]

def transfer (a : Args) (pos : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(151,.none),(154,.none),(157,.read (a.state+z.row.field)),(161,.none),
    (164,.none),(167,.none),(170,.none),(173,.none)] ++
    repTrace 176 (a.state+z.offset) (a.out+pos) z.used ++ [(178,.none),(181,.none),(184,.none)]
  | .arm64 => [(152,.none),(156,.read (a.state+z.row.field)),(160,.none),(164,.none),(168,.none)] ++
    copyLoop .arm64 (a.state+z.offset) (a.out+pos) z.used
  | .riscv64 => [(148,.none),(152,.read (a.state+z.row.field)),(156,.none),(160,.none),(164,.none)] ++
    copyLoop .riscv64 (a.state+z.offset) (a.out+pos) z.used

def relocate (isa : Isa) (a : Args) (h pos : Nat) (z : Part) :=
  checkPos a isa ++ if pos ≤ a.capacity then checkRoom isa ++
    (if pos+z.used ≤ a.capacity then patch a h z isa ++
      (if z.used = 0 then [] else transfer a pos z isa) else []) else []

def report (a : Args) (pos : Nat) : Isa → List Tick
  | .x86_64 => [(258,.read a.out),(261,.none),(if pos ≤ a.capacity then 263 else 266,.none)]
  | .arm64 => [(368,.read a.out),(372,.none),(376,.none),(if pos ≤ a.capacity then 380 else 388,.none)]
  | .riscv64 => [(368,.read a.out),(372,.none),(if pos ≤ a.capacity then 376 else 384,.none)]

def overflow : Isa → List Tick
  | .x86_64 => [(272,.none)]
  | .arm64 => [(396,.none)]
  | .riscv64 => [(392,.none)]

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
  | [] => fetch a h isa ++ report a pos isa
  | z::rs => prepare isa a h z ++ relocate isa a h pos z ++ finish isa a h pos z (route isa a (h+48) (pos+z.space) rs)

def path (a : Args) (isa : Isa) := opening a isa ++ route isa a 8 a.fixed a.parts


def budget (a : Args) (isa : Isa) := (path a isa).length + 1

end Lantern.Proofs.BeaconStateCopy
