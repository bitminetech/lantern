import LanternProofs.ARM64.lantern_node_size.Fixed
import LanternProofs.ARM64.lantern_node_size.Finish

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

attribute [local irreducible] NodeSize.decodeRoom

structure RunPlan where
  path : List Nat
  value : Option Nat

def choose (p : Prop) [Decidable p] (pass fail : List Nat) (next : RunPlan) : RunPlan :=
  if p then ⟨pass ++ next.path, next.value⟩ else ⟨fail, none⟩

def guard (p : Prop) [Decidable p] (offsets : List Nat) (next : RunPlan) : RunPlan :=
  choose p offsets offsets next

def runMemory (e : Env) (a : Args) : Option Nat → Arm64.Memory
  | none => e.state.mem
  | some n => e.state.mem.write64 (addr a.size) (addr n)

def runStatus : Option Nat → BitVec 64
  | none => 4
  | some _ => 0

def exitPath : Option Nat → List Nat
  | none => [536, 540]
  | some _ => [524, 528, 532]

def Conforms (e : Env) (a : Args) (path : List Nat) (p : RunPlan) : Prop :=
  Nonempty (Completed e a ((path ++ p.path) ++ exitPath p.value) (runStatus p.value) (runMemory e a p.value))

theorem conformsChoose {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path pass fail : List Nat} {next : RunPlan} (p : Prop) [Decidable p]
    (doPass : p → Conforms e a (path ++ pass) next)
    (doFail : ¬p → Nonempty (Point e a failureOffset (path ++ fail))) :
    Conforms e a path (choose p pass fail next) := by
  unfold choose
  split
  · rename_i h
    simpa only [Conforms, List.append_assoc] using doPass h
  · rename_i h
    obtain ⟨f⟩ := doFail h
    exact failAt e m a ha f

def termSize (r : Room) (raw count : Field) (extra : Nat) : Nat :=
  n r count * roundUp8 (n r raw + (extra - 7))

def widthPlan (r : Room) (raw : Field) (start : Nat) (next : RunPlan) : RunPlan :=
  guard (n r raw < rawBytesLimit) (widthPath start) next

def variablePlan (r : Room) (raw count : Field) (start extra : Nat) (next : RunPlan) : RunPlan :=
  choose (termSize r raw count extra < 2^64) (variablePrefix start ++ [4 * (start + 5)])
    (variablePrefix start) next

def sumPlan (total amount start : Nat) (tail : RunPlan) : RunPlan :=
  guard (total + amount < 2^64) (sumPrefix start) tail

def productPlan (r : Room) (f : Field) (start stride total : Nat) (tail : RunPlan) : RunPlan :=
  guard (n r f * stride < 2^64) (countPath start ++ mulPath start)
    (guard (total + n r f * stride < 2^64) (endPath start) tail)

def bytesPlan (r : Room) (field : Field) (start total : Nat) (tail : RunPlan) : RunPlan :=
  guard (n r field + listFixed + 7 < 2^64) (bytesPrefix start)
    (guard (total + listBytes (n r field) < 2^64) (bytesSuffix start) tail)

def rootsPlan (root total : Nat) (tail : RunPlan) : RunPlan :=
  guard (root ≠ 0) [436, 440]
    (guard root.isPowerOfTwo [444, 448, 452]
      (choose (root * 8 < 2^64) [456, 460, 464] [456, 460]
        (sumPlan total (root * 8) 117 tail)))

def tailPlan (total : Nat) : RunPlan :=
  guard (total + 64 < 2^64) [504, 508]
    (guard (total + 64 + 6272 < 2^64) [512, 516, 520] ⟨[], some (total + 64 + 6272)⟩)

theorem conformsWidth {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start : Nat} {raw : Field} {path : List Nat} (p : Point e a (4 * start) path)
    (site : WidthSite raw start) (tail : RunPlan)
    (next : ∀ (q : Point e a (4 * (start + 2) + 4) (path ++ widthPath start)),
      n (decodeRoom m a.room) raw < rawBytesLimit →
      value q.state 9 = addr (n (decodeRoom m a.room) raw) →
      value q.state 12 = value p.state 12 → Conforms e a (path ++ widthPath start) tail) :
    Conforms e a path (widthPlan (decodeRoom m a.room) raw start tail) := by
  have check : if n (decodeRoom m a.room) raw < rawBytesLimit then
      ∃ q : Point e a (4 * (start + 2) + 4) (path ++ widthPath start),
        value q.state 9 = addr (n (decodeRoom m a.room) raw) ∧ value q.state 12 = value p.state 12
      else Nonempty (Point e a failureOffset (path ++ widthPath start)) := checkedWidth ha he site p
  apply conformsChoose ha
  · intro yes
    rw [ite_eq_left yes] at check
    obtain ⟨q, loaded, saved⟩ := check
    exact next q yes loaded saved
  · intro no
    rwa [ite_eq_right no] at check

theorem conformsVariable {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start extra dest : Nat} {raw count : Field} {path : List Nat} (p : Point e a (4 * start) path)
    (site : VariableSite count start extra dest)
    (fits : n (decodeRoom m a.room) raw < rawBytesLimit)
    (read : value p.state 9 = addr (n (decodeRoom m a.room) raw))
    (tail : RunPlan)
    (next : ∀ (q : Point e a (4 * (start + 5) + 4) (path ++ (variablePrefix start ++ [4 * (start + 5)]))),
      termSize (decodeRoom m a.room) raw count extra < 2^64 →
      value q.state dest = addr (termSize (decodeRoom m a.room) raw count extra) →
      (dest ≠ 12 → value q.state 12 = value p.state 12) →
      Conforms e a (path ++ (variablePrefix start ++ [4 * (start + 5)])) tail) :
    Conforms e a path (variablePlan (decodeRoom m a.room) raw count start extra tail) := by
  have check := checkedVariable ha he site p _ fits read
  dsimp only at check
  apply conformsChoose ha
  · intro yes
    unfold termSize at yes
    rw [ite_eq_left yes] at check
    have eq : (path ++ variablePrefix start) ++ [4 * (start + 5)] =
        path ++ (variablePrefix start ++ [4 * (start + 5)]) := List.append_assoc _ _ _
    rw [eq] at check
    obtain ⟨q, product, running⟩ := check
    exact next q yes product running
  · intro no
    unfold termSize at no
    rwa [ite_eq_right no] at check

theorem conformsSum {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {start : Nat} {path : List Nat} (p : Point e a (4 * start) path) (total amount : Nat)
    (ht : total < 2^64) (hw : amount < 2^64)
    (hr : value p.state 12 = addr total) (h10 : value p.state 10 = addr amount)
    (hbound : start + 1 < 134) (hbranch : 4 * (start + 1) ≤ failureOffset)
    (hadd : instrs[start]! = adds 12 12 10 0)
    (hc : instrs[start + 1]! = .bCond .CS (addr (failureOffset - 4 * (start + 1))))
    (tail : RunPlan)
    (next : ∀ (q : Point e a (4 * (start + 1) + 4) (path ++ sumPrefix start)),
      total + amount < 2^64 → value q.state 12 = addr (total + amount) →
      Conforms e a (path ++ sumPrefix start) tail) :
    Conforms e a path (sumPlan total amount start tail) := by
  have check := checkedAdd ha (i := start) p 10 total amount (by omega) hbranch ht hw hr h10 hadd hc
  apply conformsChoose ha
  · intro yes
    rw [ite_eq_left yes] at check
    obtain ⟨q, eq⟩ := check
    exact next q yes eq
  · intro no
    rwa [ite_eq_right no] at check

theorem conformsProduct {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start stride : Nat} {field : Field} {path : List Nat}
    (p : Point e a (4 * start) path) (site : CountedSite field start stride)
    (total : Nat) (ht : total < 2^64) (hr : value p.state 12 = addr total) (tail : RunPlan)
    (next : ∀ (q : Point e a (4 * (start + 6) + 4) ((path ++ (countPath start ++ mulPath start)) ++ endPath start)),
      total + n (decodeRoom m a.room) field * stride < 2^64 →
      value q.state 12 = addr (total + n (decodeRoom m a.room) field * stride) →
      Conforms e a ((path ++ (countPath start ++ mulPath start)) ++ endPath start) tail) :
    Conforms e a path (productPlan (decodeRoom m a.room) field start stride total tail) := by
  have check := counted ha he site p total ht hr
  dsimp only at check
  rw [List.append_assoc path (countPath start) (mulPath start)] at check
  apply conformsChoose ha
  · intro yes
    rw [ite_eq_left yes] at check
    apply conformsChoose ha
    · intro fits
      rw [ite_eq_left fits] at check
      obtain ⟨q, eq⟩ := check
      exact next q fits eq
    · intro overflow
      rwa [ite_eq_right overflow] at check
  · intro no
    rwa [ite_eq_right no] at check

theorem conformsBytes {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start : Nat} {field : Field} {path : List Nat}
    (p : Point e a (4 * start) path) (site : BytesSite field start)
    (total : Nat) (ht : total < 2^64) (hr : value p.state 12 = addr total) (tail : RunPlan)
    (next : ∀ (q : Point e a (4 * (start + 5) + 4) ((path ++ bytesPrefix start) ++ bytesSuffix start)),
      total + listBytes (n (decodeRoom m a.room) field) < 2^64 →
      value q.state 12 = addr (total + listBytes (n (decodeRoom m a.room) field)) →
      Conforms e a ((path ++ bytesPrefix start) ++ bytesSuffix start) tail) :
    Conforms e a path (bytesPlan (decodeRoom m a.room) field start total tail) := by
  let raw := n (decodeRoom m a.room) field
  have check : if raw + listFixed + 7 < 2^64 then
      if total + listBytes raw < 2^64 then
        ∃ q : Point e a (4 * (start + 5) + 4) ((path ++ bytesPrefix start) ++ bytesSuffix start),
          value q.state 12 = addr (total + listBytes raw)
      else Nonempty (Point e a failureOffset ((path ++ bytesPrefix start) ++ bytesSuffix start))
    else Nonempty (Point e a failureOffset (path ++ bytesPrefix start)) :=
    checkedBytes ha he site p total ht hr
  apply conformsChoose ha
  · intro yes
    rw [ite_eq_left yes] at check
    apply conformsChoose ha
    · intro fits
      rw [ite_eq_left fits] at check
      obtain ⟨q, eq⟩ := check
      exact next q fits eq
    · intro overflow
      rwa [ite_eq_right overflow] at check
  · intro no
    rwa [ite_eq_right no] at check

theorem conformsRoots {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Nat} (p : Point e a 436 path) (total : Nat) (ht : total < 2^64)
    (hr : value p.state 12 = addr total) (tail : RunPlan)
    (next : ∀ (q : Point e a 476 ((((path ++ [436, 440]) ++ [444, 448, 452]) ++ [456, 460, 464]) ++ sumPrefix 117)),
      total + n (decodeRoom m a.room) .dbRoots * 8 < 2^64 →
      value q.state 12 = addr (total + n (decodeRoom m a.room) .dbRoots * 8) →
      Conforms e a ((((path ++ [436, 440]) ++ [444, 448, 452]) ++ [456, 460, 464]) ++ sumPrefix 117) tail) :
    Conforms e a path (rootsPlan (n (decodeRoom m a.room) .dbRoots) total tail) := by
  let root := n (decodeRoom m a.room) .dbRoots
  have rootFits : root < 2^64 := (decodeRoom m a.room .dbRoots).toNat_lt
  have read : if root ≠ 0 then
      ∃ q : Point e a 444 (path ++ [436, 440]), value q.state 10 = addr root ∧
        value q.state 12 = value p.state 12
      else Nonempty (Point e a failureOffset (path ++ [436, 440])) := checkedRootZero ha he p
  apply conformsChoose ha
  · intro nonzero
    rw [ite_eq_left nonzero] at read
    obtain ⟨q, qroot, qtotal⟩ := read
    have power := checkedRootPower ha q root rootFits nonzero qroot
    apply conformsChoose ha
    · intro isPower
      rw [ite_eq_left isPower] at power
      obtain ⟨s, sroot, stotal⟩ := power
      have width := checkedRootWidth ha s root rootFits sroot
      apply conformsChoose ha
      · intro fits
        rw [ite_eq_left fits] at width
        obtain ⟨u, uroot, utotal⟩ := width
        exact conformsSum ha u total (root * 8) ht fits (utotal.trans (stotal.trans (qtotal.trans hr)))
          uroot (by decide) (by decide) rfl rfl tail next
      · intro overflow
        rwa [ite_eq_right overflow] at width
    · intro bad
      rwa [ite_eq_right bad] at power
  · intro zero
    rwa [ite_eq_right zero] at read

theorem conformsTail {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Nat} (p : Point e a 504 path) (total : Nat) (ht : total < 2^64)
    (hr : value p.state 12 = addr total) : Conforms e a path (tailPlan total) := by
  have db := fixedDb ha p total ht hr
  apply conformsChoose ha
  · intro fits
    rw [ite_eq_left fits] at db
    obtain ⟨q, eq⟩ := db
    have node := fixedNode ha q (total + 64) fits eq
    apply conformsChoose ha
    · intro yes
      rw [ite_eq_left yes] at node
      obtain ⟨u, val⟩ := node
      simpa only [Conforms, List.append_nil, exitPath, runStatus, runMemory] using
        successAt e m a ha he u _ val
    · intro no
      rwa [ite_eq_right no] at node
  · intro no
    rwa [ite_eq_right no] at db

end Lantern.Proofs.ARM64.lantern_node_size
