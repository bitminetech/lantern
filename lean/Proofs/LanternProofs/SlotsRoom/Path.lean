import LanternReference.SaturatingSub
import LanternProofs.SlotsRoom.Math

namespace Lantern.Reference.SlotsRoom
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

def first (a : Args) : Isa → List Tick
  | .x86_64 => [(0,.none),(7,.read (a.scratch)),(10,.read (a.extra)),(13,.none),(16,.none)]
  | .arm64 => [(0,.none),(4,.none),(8,.read (a.scratch)),(12,.read (a.extra)),(16,.none),(20,.none)]
  | .riscv64 => [(0,.none),(4,.none),(8,.read (a.scratch)),(12,.read (a.extra)),(16,.none)]

def epochHead (a : Args) : Isa → List Tick
  | .x86_64 => [(22,.read (a.slot)),(25,.read (a.state+48)),(29,.read (a.table)),(32,.none),(35,.none),(38,.none),(41,.none),(44,.none),(47,.none)]
  | .arm64 => [(24,.read (a.slot)),(28,.read (a.state+48)),(32,.read (a.table)),(36,.none),(40,.none),(44,.none),(48,.none)]
  | .riscv64 => [(20,.read (a.slot)),(24,.read (a.state+48)),(28,.read (a.table)),(32,.none),(36,.none),(40,.none),(44,.none)]

def epochZero  : Isa → List Tick
  | .x86_64 => [(49,.none)]
  | .arm64 => []
  | .riscv64 => [(48,.none)]

def batchHead (a : Args) : Isa → List Tick
  | .x86_64 => [(52,.read (a.table+8)),(56,.none),(59,.none),(62,.none),(65,.none)]
  | .arm64 => [(52,.read (a.table+8)),(56,.none),(60,.none),(64,.none),(68,.none)]
  | .riscv64 => [(52,.read (a.table+8)),(56,.none),(60,.none),(64,.none),(68,.none)]

def batchZero  : Isa → List Tick
  | .x86_64 => [(67,.none)]
  | .arm64 => []
  | .riscv64 => [(72,.none)]

def offset  : Isa → List Tick
  | .x86_64 => [(69,.none)]
  | .arm64 => [(72,.none)]
  | .riscv64 => [(76,.none)]

def fetch (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(73,.read (a.table+h)),(76,.none),(79,.none)]
  | .arm64 => [(76,.read (a.table+h)),(80,.none)]
  | .riscv64 => [(80,.read (a.table+h)),(84,.none)]

def limit (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(81,.read (a.table+h+32)),(85,.none),(88,.none)]
  | .arm64 => [(84,.read (a.table+h+32)),(88,.none),(92,.none)]
  | .riscv64 => [(88,.read (a.table+h+32)),(92,.none)]

def checkEnd (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(94,.read (a.table+h+8)),(98,.none),(101,.read (a.state+z.row.following))]
  | .arm64 => [(96,.read (a.table+h+8)),(100,.none),(104,.read (a.state+z.row.following))]
  | .riscv64 => [(96,.read (a.table+h+8)),(100,.none),(104,.read (a.state+z.row.following))]

def checkUsed (a : Args) (h : Nat) (z : Part) : Isa → List Tick
  | .x86_64 => [(104,.none),(107,.read (a.state+z.row.field)),(110,.none),(113,.read (a.state+z.row.field+8)),(117,.read (a.table+h+16)),(121,.none),(125,.none)]
  | .arm64 => [(108,.none),(112,.read (a.state+z.row.field)),(116,.none),(120,.read (a.state+z.row.field+8)),(124,.read (a.table+h+16)),(128,.none),(132,.none)]
  | .riscv64 => [(108,.none),(112,.read (a.state+z.row.field)),(116,.none),(120,.read (a.state+z.row.field+8)),(124,.read (a.table+h+16)),(128,.none),(132,.none)]

def checkNeed (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(128,.read (a.table+h+24)),(132,.none),(136,.none),(139,.none)]
  | .arm64 => [(136,.read (a.table+h+24)),(140,.none),(144,.none),(148,.none)]
  | .riscv64 => [(136,.read (a.table+h+24)),(140,.none),(144,.none)]

def turn  : Isa → List Tick
  | .x86_64 => [(141,.none),(144,.none),(148,.none)]
  | .arm64 => [(152,.none),(156,.none),(160,.none)]
  | .riscv64 => [(148,.none),(152,.none),(156,.none)]

def registryLoad (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(150,.read (a.table+h+8)),(154,.none),(157,.read (a.state+a.reg)),(160,.read (a.table+h+16)),(164,.none),(168,.none)]
  | .arm64 => [(164,.read (a.table+h+8)),(168,.none),(172,.read (a.state+a.reg)),(176,.read (a.table+h+16)),(180,.none),(184,.none)]
  | .riscv64 => [(160,.read (a.table+h+8)),(164,.none),(168,.read (a.state+a.reg)),(172,.read (a.table+h+16)),(176,.none),(180,.none)]

def scratchCheck (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(171,.read (a.table+h+24)),(175,.none),(179,.read (a.table+h+32)),(183,.none),(186,.none),(189,.none)]
  | .arm64 => [(188,.read (a.table+h+24)),(192,.none),(196,.read (a.table+h+32)),(200,.none),(204,.none),(208,.none)]
  | .riscv64 => [(184,.read (a.table+h+24)),(188,.none),(192,.read (a.table+h+32)),(196,.none),(200,.none)]

def epochTest  : Isa → List Tick
  | .x86_64 => [(191,.none),(194,.none)]
  | .arm64 => [(212,.none)]
  | .riscv64 => [(204,.none)]

def pendingTest (a : Args) (h : Nat) : Isa → List Tick
  | .x86_64 => [(196,.read (a.table+h+40)),(200,.none),(203,.none)]
  | .arm64 => [(216,.read (a.table+h+40)),(220,.none)]
  | .riscv64 => [(208,.read (a.table+h+40)),(212,.none)]

def beginScan (a : Args) : Isa → List Tick
  | .x86_64 => [(205,.none),(208,.read (a.state+a.prev)),(211,.read (a.state+a.prev+16)),(215,.read (a.state+a.prev+24)),(219,.none),(222,.none),(225,.none)]
  | .arm64 => [(224,.none),(228,.read (a.state+a.prev)),(232,.read (a.state+a.prev+16)),(236,.read (a.state+a.prev+24)),(240,.none),(244,.none)]
  | .riscv64 => [(216,.none),(220,.read (a.state+a.prev)),(224,.read (a.state+a.prev+16)),(228,.read (a.state+a.prev+24)),(232,.none),(236,.none)]

def scanTest  : Isa → List Tick
  | .x86_64 => [(228,.none),(231,.none)]
  | .arm64 => [(248,.none)]
  | .riscv64 => [(240,.none)]

def item (p : Nat) : Isa → List Tick
  | .x86_64 => [(233,.read (p)),(236,.none),(239,.none)]
  | .arm64 => [(252,.read (p)),(256,.none),(260,.none)]
  | .riscv64 => [(244,.read (p)),(248,.none)]

def next  : Isa → List Tick
  | .x86_64 => [(241,.none),(244,.none),(247,.none),(251,.none)]
  | .arm64 => [(264,.none),(268,.none),(272,.none),(276,.none)]
  | .riscv64 => [(252,.none),(256,.none),(260,.none),(264,.none)]

def report (a : Args) : Isa → List Tick
  | .x86_64 => [(253,.write a.out),(256,.none)]
  | .arm64 => [(280,.write a.out),(284,.none)]
  | .riscv64 => [(268,.write a.out),(272,.none)]

def fail  : Isa → List Tick
  | .x86_64 => [(259,.none)]
  | .arm64 => [(292,.none)]
  | .riscv64 => [(280,.none)]


def past (a : Args) (k : Nat) := a.target/2^k < a.now/2^k

instance (a : Args) (k : Nat) : Decidable (past a k) := by unfold past;infer_instance

def correction (l : List Tick) (isa : Isa) (a : Args) (k : Nat) :=
  match isa with
  | .x86_64 => if past a k then l else []
  | .arm64 => []
  | .riscv64 => if past a k then [] else l

def epochs (a : Args) (isa : Isa) :=
  epochHead a isa ++ correction (epochZero isa) isa a (epochShift a.preset)

def batches (a : Args) (isa : Isa) :=
  batchHead a isa ++ correction (batchZero isa) isa a (batchShift a.preset) ++ offset isa

def scan (a : Args) (isa : Isa) (p left : Nat) : List Nat → List Tick
  | [] => scanTest isa ++ report a isa
  | n::ns => scanTest isa ++ (item p isa ++
      if n ≤ left then next isa ++ scan a isa (p+n) (left-n) ns else fail isa)

def move (a : Args) (isa : Isa) (h : Nat) :=
  epochTest isa ++ if a.epochs = 0 then report a isa else
    pendingTest a h isa ++ if a.prev = 0 then report a isa else
      beginScan a isa ++ scan a isa (a.state+a.current) (a.current-a.prior) a.sizes

def check (a : Args) (isa : Isa) (h steps : Nat) : List Part → List Tick
  | [] => fetch a h isa ++ (registryLoad a h isa ++ (scratchCheck a h isa ++
      if a.need ≤ a.available then move a isa h else fail isa))
  | z::zs => fetch a h isa ++ (limit a h isa ++
      if steps ≤ z.row.limit then
        checkEnd a h z isa ++ (checkUsed a h z isa ++ (checkNeed a h isa ++
          if steps*z.row.growth ≤ z.free then turn isa ++ check a isa (h+40) a.epochs zs
          else fail isa))
      else fail isa)

def path (a : Args) (isa : Isa) :=
  first a isa ++ if a.floor ≤ a.available then
    epochs a isa ++ (batches a isa ++ check a isa 16 a.batches a.parts)
    else fail isa

end Lantern.Reference.SlotsRoom
