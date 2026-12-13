import LanternProofs.RISCV64.lantern_node_size.Fixed

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

attribute [local irreducible] NodeSize.decodeRoom

structure RunPlan where
  path : List Event
  value : Option Nat

def choose (p : Prop) [Decidable p] (yes no : List Event) (next : RunPlan) : RunPlan :=
  if p then ⟨yes ++ next.path, next.value⟩ else ⟨no, none⟩

def guard (p : Prop) [Decidable p] (path : List Event) (next : RunPlan) : RunPlan :=
  choose p path path next

def runMemory (e : Env) (a : Args) : Option Nat → Memory
  | none => e.cpu.mem
  | some n => store64Mem e.cpu.mem (addr a.size) (addr n)

def runStatus : Option Nat → Addr
  | none => 4
  | some _ => 0

def exitPath (e : Env) (a : Args) : Option Nat → List Event
  | none => events e a [538, 540]
  | some _ => events e a [530, 534, 536]

def Conforms (e : Env) (a : Args) (path : List Event) (p : RunPlan) : Prop :=
  Nonempty (Completed e ((path ++ p.path) ++ exitPath e a p.value) (runStatus p.value) (runMemory e a p.value))

theorem conformsChoose {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {path yes no : List Event} {next : RunPlan} (p : Prop) [Decidable p]
    (doPass : p → Conforms e a (path ++ yes) next)
    (doFail : ¬p → Nonempty (Point e 538 (path ++ no))) :
    Conforms e a path (choose p yes no next) := by
  unfold choose
  split
  · rename_i h
    simpa only [Conforms, List.append_assoc] using doPass h
  · rename_i h
    obtain ⟨q⟩ := doFail h
    exact failAt e m a ha q

def termSize (r : Room) (raw count : Field) (extra : Nat) : Nat :=
  n r count * roundUp8 (n r raw + (extra - 7))

def widthPlan (e : Env) (a : Args) (r : Room) (raw : Field) (start : Nat) (next : RunPlan) : RunPlan :=
  guard (n r raw < rawBytesLimit) (widthPath e a start) next

def variablePlan (e : Env) (a : Args) (r : Room) (raw count : Field) (start extra : Nat) (next : RunPlan) : RunPlan :=
  choose (termSize r raw count extra < 2^64) (variablePath e a start ++ [atOffset e a (start + 20)])
    (variablePath e a start) next

def addPlan (e : Env) (a : Args) (total amount start : Nat) (next : RunPlan) : RunPlan :=
  choose (total + amount < 2^64)
    ([atOffset e a start] ++ sumPath e a (start + 2)) [atOffset e a start, atOffset e a (start + 2)] next

def productPlan (e : Env) (a : Args) (r : Room) (f : Field) (start stride total : Nat) (next : RunPlan) : RunPlan :=
  guard (n r f * stride < 2^64) (productPath e a start)
    (choose (total + n r f * stride < 2^64)
      (productSum e a start ++ [atOffset e a (start + 26)]) (productSum e a start) next)

def bytesPlan (e : Env) (a : Args) (r : Room) (f : Field) (start total : Nat) (next : RunPlan) : RunPlan :=
  guard (n r f + listFixed + 7 < 2^64) (bytesPrefix e a start)
    (choose (total + listBytes (n r f) < 2^64) (bytesMiddle e a start ++ sumPath e a (start + 20))
      (bytesMiddle e a start ++ [atOffset e a (start + 20)]) next)

def rootsPlan (e : Env) (a : Args) (root total : Nat) (next : RunPlan) : RunPlan :=
  guard (root ≠ 0) (events e a [440, 444])
    (guard root.isPowerOfTwo (events e a [448, 452, 456])
      (choose (root * 8 < 2^64) (events e a [460, 464, 468]) (events e a [460, 464])
        (addPlan e a total (root * 8) 470 next)))

def fixedPlan (e : Env) (a : Args) (total : Nat) : RunPlan :=
  choose (total + 64 < 2^64) ([atOffset e a 506] ++ sumPath e a 510) (events e a [506, 510])
    (guard (total + 64 + 6272 < 2^64) (events e a [516, 518, 522, 526])
      ⟨[], some (total + 64 + 6272)⟩)

theorem conformsWidth {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start delta : Nat} {raw : Field} {path : List Event} (p : Point e start path)
    (site : WidthSite (e := e) a raw start delta) (hin : p.cursor.s.reg 10 = addr a.room) (tail : RunPlan)
    (next : ∀ (q : Point e (start + 12) (path ++ widthPath e a start)),
      n (decodeRoom m a.room) raw < rawBytesLimit →
      q.cursor.s.reg 5 = addr (n (decodeRoom m a.room) raw) →
      q.cursor.s.reg 28 = p.cursor.s.reg 28 → q.cursor.s.reg 10 = addr a.room →
      Conforms e a (path ++ widthPath e a start) tail) :
    Conforms e a path (widthPlan e a (decodeRoom m a.room) raw start tail) := by
  have check := checkedWidth ha he p site hin
  dsimp only at check
  apply conformsChoose ha
  · intro pass
    rw [ite_eq_left pass] at check
    obtain ⟨q, loaded, previous, arg⟩ := check
    exact next q pass loaded previous arg
  · intro fail
    rwa [ite_eq_right fail] at check

theorem conformsVariable {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start extra : Nat} {dest : Reg} {raw count : Field} {path : List Event} (p : Point e start path)
    (site : VariableSite (e := e) a count start extra dest) (hin : p.cursor.s.reg 10 = addr a.room)
    (fits : n (decodeRoom m a.room) raw < rawBytesLimit)
    (sizeReg : p.cursor.s.reg 5 = addr (n (decodeRoom m a.room) raw)) (tail : RunPlan)
    (next : ∀ (q : Point e (start + 24) (path ++ (variablePath e a start ++ [atOffset e a (start + 20)]))),
      termSize (decodeRoom m a.room) raw count extra < 2^64 →
      q.cursor.s.reg dest = addr (termSize (decodeRoom m a.room) raw count extra) →
      (dest ≠ 28 → q.cursor.s.reg 28 = p.cursor.s.reg 28) → q.cursor.s.reg 10 = addr a.room →
      Conforms e a (path ++ (variablePath e a start ++ [atOffset e a (start + 20)])) tail) :
    Conforms e a path (variablePlan e a (decodeRoom m a.room) raw count start extra tail) := by
  have check := checkedVariable ha he p site _ fits sizeReg hin
  dsimp only at check
  apply conformsChoose ha
  · intro pass
    unfold termSize at pass
    rw [ite_eq_left pass, List.append_assoc] at check
    obtain ⟨q, product, previous, arg⟩ := check
    exact next q pass product previous arg
  · intro fail
    unfold termSize at fail
    rwa [ite_eq_right fail] at check

theorem conformsAdd {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {start delta : Nat} {path : List Event} (p : Point e start path)
    (add : HalfSite start (cAdd 5 28)) (site : SumSite (start + 2) delta)
    (total amount : Nat) (ht : total < 2^64) (hw : amount < 2^64)
    (hp : p.cursor.s.reg 5 = addr amount) (hprevious : p.cursor.s.reg 28 = addr total)
    (pureAdd : (atOffset e a start).accesses = []) (pureCheck : (atOffset e a (start + 2)).accesses = [])
    (pureCommit : (atOffset e a (start + 2 + 4)).accesses = []) (tail : RunPlan)
    (next : ∀ (q : Point e (start + 8) (path ++ ([atOffset e a start] ++ sumPath e a (start + 2)))),
      total + amount < 2^64 → q.cursor.s.reg 28 = addr (total + amount) →
      q.cursor.s.reg 10 = p.cursor.s.reg 10 →
      Conforms e a (path ++ ([atOffset e a start] ++ sumPath e a (start + 2))) tail) :
    Conforms e a path (addPlan e a total amount start tail) := by
  have check := checkedAccumulate (a := a) p add site total amount ht hw hp hprevious pureAdd pureCheck pureCommit
  apply conformsChoose ha
  · intro pass
    rw [ite_eq_left pass, List.append_assoc] at check
    obtain ⟨q, sum, arg⟩ := check
    exact next q pass sum arg
  · intro fail
    rw [ite_eq_right fail, List.append_assoc, List.singleton_append] at check
    exact check

theorem conformsProduct {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start stride : Nat} {field : Field} {path : List Event} (p : Point e start path)
    (site : CountedSite (e := e) a field start stride)
    (total : Nat) (ht : total < 2^64) (hr : p.cursor.s.reg 28 = addr total)
    (hin : p.cursor.s.reg 10 = addr a.room) (tail : RunPlan)
    (next : ∀ (q : Point e (start + 28)
      ((path ++ productPath e a start) ++ (productSum e a start ++ [atOffset e a (start + 26)]))),
      total + n (decodeRoom m a.room) field * stride < 2^64 →
      q.cursor.s.reg 28 = addr (total + n (decodeRoom m a.room) field * stride) →
      q.cursor.s.reg 10 = addr a.room →
      Conforms e a ((path ++ productPath e a start) ++ (productSum e a start ++ [atOffset e a (start + 26)])) tail) :
    Conforms e a path (productPlan e a (decodeRoom m a.room) field start stride total tail) := by
  have check := checkedCount ha he p site total ht hr hin
  dsimp only at check
  apply conformsChoose ha
  · intro mult
    rw [ite_eq_left mult] at check
    apply conformsChoose ha
    · intro fits
      rw [ite_eq_left fits, List.append_assoc (path ++ productPath e a start)] at check
      obtain ⟨q, sum, arg⟩ := check
      exact next q fits sum arg
    · intro bad
      rwa [ite_eq_right bad] at check
  · intro bad
    rwa [ite_eq_right bad] at check

theorem conformsBytes {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start delta : Nat} {field : Field} {path : List Event} (p : Point e start path)
    (site : BytesSite (e := e) a field start delta)
    (total : Nat) (ht : total < 2^64) (hr : p.cursor.s.reg 28 = addr total)
    (hin : p.cursor.s.reg 10 = addr a.room) (tail : RunPlan)
    (next : ∀ (q : Point e (start + 26)
      ((path ++ bytesPrefix e a start) ++ (bytesMiddle e a start ++ sumPath e a (start + 20)))),
      total + listBytes (n (decodeRoom m a.room) field) < 2^64 →
      q.cursor.s.reg 28 = addr (total + listBytes (n (decodeRoom m a.room) field)) →
      q.cursor.s.reg 10 = addr a.room →
      Conforms e a ((path ++ bytesPrefix e a start) ++ (bytesMiddle e a start ++ sumPath e a (start + 20))) tail) :
    Conforms e a path (bytesPlan e a (decodeRoom m a.room) field start total tail) := by
  have check := checkedBytes ha he p site total ht hr hin
  dsimp only at check
  apply conformsChoose ha
  · intro pad
    rw [ite_eq_left pad] at check
    apply conformsChoose ha
    · intro fits
      rw [ite_eq_left fits, List.append_assoc (path ++ bytesPrefix e a start)] at check
      obtain ⟨q, sum, arg⟩ := check
      exact next q fits sum arg
    · intro bad
      rw [ite_eq_right bad, List.append_assoc (path ++ bytesPrefix e a start)] at check
      exact check
  · intro bad
    rwa [ite_eq_right bad] at check

theorem conformsRoots {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Event} (p : Point e 440 path) (total : Nat) (ht : total < 2^64)
    (hr : p.cursor.s.reg 28 = addr total) (hin : p.cursor.s.reg 10 = addr a.room) (tail : RunPlan)
    (next : ∀ (q : Point e 478 ((((path ++ events e a [440, 444]) ++ events e a [448, 452, 456]) ++
      events e a [460, 464, 468]) ++ ([atOffset e a 470] ++ sumPath e a 472))),
      total + n (decodeRoom m a.room) .dbRoots * 8 < 2^64 →
      q.cursor.s.reg 28 = addr (total + n (decodeRoom m a.room) .dbRoots * 8) →
      q.cursor.s.reg 10 = addr a.room →
      Conforms e a ((((path ++ events e a [440, 444]) ++ events e a [448, 452, 456]) ++
        events e a [460, 464, 468]) ++ ([atOffset e a 470] ++ sumPath e a 472)) tail) :
    Conforms e a path (rootsPlan e a (n (decodeRoom m a.room) .dbRoots) total tail) := by
  let root := n (decodeRoom m a.room) .dbRoots
  have hword : root < 2^64 := (decodeRoom m a.room .dbRoots).toNat_lt
  have read := rootsNonzero ha he p hin
  dsimp only at read
  apply conformsChoose ha
  · intro nonzero
    rw [ite_eq_left nonzero] at read
    obtain ⟨q, qword, qsum, qarg⟩ := read
    have power := rootsPower (a := a) q root hword nonzero qword
    apply conformsChoose ha
    · intro isPower
      rw [ite_eq_left isPower] at power
      obtain ⟨r, rword, rsum, rarg⟩ := power
      have width := rootsWidth (a := a) r root hword rword
      apply conformsChoose ha
      · intro fits
        rw [ite_eq_left fits] at width
        obtain ⟨u, uword, usum, uarg⟩ := width
        have add : HalfSite 470 (cAdd 5 28) := ⟨by decide, by decide, by decide, by decide, decode470⟩
        apply conformsAdd ha u add rootSumSite total (root * 8) ht fits uword
          (usum.trans (rsum.trans (qsum.trans hr))) rfl rfl rfl tail
        intro v fit reg arg
        exact next v fit reg (arg.trans (uarg.trans (rarg.trans qarg)))
      · intro wide
        rwa [ite_eq_right wide] at width
    · intro bad
      rwa [ite_eq_right bad] at power
  · intro zero
    rwa [ite_eq_right zero] at read

theorem conformsFixed {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Event} (p : Point e 506 path) (total : Nat) (ht : total < 2^64)
    (hr : p.cursor.s.reg 28 = addr total) : Conforms e a path (fixedPlan e a total) := by
  have db := fixedDb (a := a) p total ht hr
  apply conformsChoose ha
  · intro good
    rw [ite_eq_left good, List.append_assoc] at db
    obtain ⟨q, eq⟩ := db
    have node := fixedNode (a := a) q (total + 64) good eq
    apply conformsChoose ha
    · intro yes
      rw [ite_eq_left yes] at node
      obtain ⟨u, final⟩ := node
      simpa only [Conforms, List.append_nil, runStatus, runMemory, exitPath, events, List.map_cons, List.map_nil] using
        succeedAt e m a ha he u _ final
    · intro bad
      rwa [ite_eq_right bad] at node
  · intro bad
    rw [ite_eq_right bad, List.append_assoc, List.singleton_append] at db
    exact db

end Lantern.Proofs.RISCV64.lantern_node_size
