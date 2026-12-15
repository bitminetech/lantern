import LanternProofs.RISCV64.ActivationChurn.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk cpuStep mkEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn


structure Site where
  target : Addr
  hi : BitVec 20
  lo : BitVec 12
  chain : Lantern.Proofs.RISCV64.BalanceChurn.Site

abbrev Valid (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 224 (readable k m a) (Within a.out 8) e m

def Loaded (k : Kind) (e : Env) (l : Site) (s : CPU) :=
  ∀ i < (length k), s.mem (e.base + BitVec.ofNat 64 i) = linkedByte k l.hi l.lo i


def child (k : Kind) (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Env :=
  { e with
    sail := u
    cpu := s
    base := l.target
    textBytes := 74
    entryOffset := 0
    bound := 176
    board := ScalarBoard u
    view := StateAgrees e.canRead u s
    placed := RAMWindow l.target 76 ∧ l.target.toNat % 4 = 0 ∧
      ∀ i < 74, s.mem (l.target + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.BalanceChurn.linkedByte k l.chain.hi l.chain.lo i
    imageRead := ∀ q, Within l.target.toNat 76 q → e.canRead q 1 = true
    execRun := SailDWalk e.canRead 0 }

structure Layout (k : Kind) (e : Env) (a : Args) (l : Site) : Prop where
  text : e.textBytes = (length k)
  entry : e.entryOffset = 0
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  placed : e.placed = (RAMWindow e.base (extent k) ∧ e.base.toNat % 4 = 0 ∧ Loaded k e l e.cpu)
  read : e.imageRead = (∀ q, Within e.base.toNat (extent k) q → e.canRead q 1 = true)
  ram : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  run : e.execRun = SailDWalk e.canRead 0
  reachable : (e.base + BitVec.ofNat 64 (body k) + (l.hi.signExtend 64 <<< 12)) + l.lo.signExtend 64 = l.target
  name : e.calleeName l.target = (Lantern.Reference.BalanceChurn.spec k).name
  win : RAMWindow l.target 76
  aligned : l.target.toNat % 4 = 0
  target : ∀ i < 74, e.cpu.mem (l.target + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.BalanceChurn.linkedByte k l.chain.hi l.chain.lo i
  perm : ∀ p, Within l.target.toNat 76 p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true
  inner : Lantern.Proofs.RISCV64.BalanceChurn.Layout k (child k e l e.sail e.cpu) a l.chain
  separated : ∀ p, Within l.chain.callee.toNat l.chain.size p ∨ Within l.chain.epoch.toNat 24 p ∨
    Within l.chain.slot.toNat 12 p → ¬stack e p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : RAMWindow (addr a.state) a.stateBytes
  scratch : RAMWindow (addr a.scratch) a.scratchBytes
  sr : ∀ p, Within a.state a.stateBytes p → e.canRead p 1 = true
  sw : ∀ p, Within a.scratch a.scratchBytes p → e.canRead p 1 = true ∧ e.canWrite p 1 = true

def machine (k : Kind) : Machine Args where
  Env := Contract.Env
  Final := Contract.Final
  admissible e m a := Valid k e m a ∧ ∃ l, Layout k e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout k e a l) → (∃ l, Layout k d a l) →
      ∃ l, Layout k e a l ∧ Layout k d a l

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

theorem placed (h : Layout k e a l) (v : Valid k e m a) :
    RAMWindow e.base (extent k) ∧ e.base.toNat % 4 = 0 ∧ Loaded k e l e.cpu :=
  h.placed ▸ v.placed

theorem imageReads (h : Layout k e a l) (v : Valid k e m a) :
    ∀ p, Within e.base.toNat (extent k) p → e.canRead p 1 = true :=
  h.read ▸ v.imageRead

theorem byteIn {b : Addr} {len i : Nat} (win : RAMWindow b len) (hi : i < len) :
    Within b.toNat len (b + BitVec.ofNat 64 i) := by
  have := win.noWrap
  unfold Within
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem reloadText (h : Layout k e a l) (v : Valid k e m a)
    (same : ∀ p, image e p → s.mem p = e.cpu.mem p) : Loaded k e l s := by
  intro i hi
  obtain ⟨win,_,text⟩ := placed h v
  rw [same _ (by unfold image; rw [h.text]; exact byteIn ⟨win.1,by have := win.2; unfold extent at this; omega⟩ hi)]
  exact text i hi

theorem nested {cr : Addr → Nat → Bool} {i : Nat} {evs : List Event}
    (walk : SailDWalk cr i u s w t evs) :
    ∀ {j : Nat} {tail : List Event}, SailDWalk cr j w t z f tail →
      SailDWalk cr (j + 1 + i) u s z f (evs ++ tail) := by
  induction walk with
  | done hr hs he ha =>
    intro j tail rest
    exact .ret hr hs he ha rest
  | ret hr hs he ha _ ih =>
    intro j tail rest
    exact .ret hr hs he ha (ih rest)
  | call hc hs he ha _ ih =>
    intro j tail rest
    exact .call hc hs he ha (ih rest)
  | step hc hr hs he ha _ ih =>
    intro j tail rest
    exact .step hc hr hs he ha (ih rest)

theorem agreed {cr : Addr → Nat → Bool} {i : Nat} {evs : List Event}
    (walk : SailDWalk cr i u s w t evs) : StateAgrees cr w t := by
  induction walk with
  | done _ _ _ ha => exact ha
  | ret _ _ _ _ _ ih | call _ _ _ _ _ ih | step _ _ _ _ _ _ ih => exact ih

def Segment (e : Env) (u : SailMachine) (s : CPU) (w : SailMachine) (t : CPU) (xs : List Event) :=
  ∀ ⦃z f ys⦄, SailDWalk e.canRead 0 w t z f ys → SailDWalk e.canRead 0 u s z f (xs ++ ys)

theorem Segment.join {xs ys : List Event} (x : Segment e u s w t xs) (y : Segment e w t z f ys) :
    Segment e u s z f (xs ++ ys) := by
  intro v g tr rest
  rw [List.append_assoc]
  exact x (y rest)

theorem Segment.one {i : instruction}
    (nc : _root_.Lantern.RISCV64.lantern_get_total_active_balance.isCall i = false) (nr : _root_.Lantern.RISCV64.lantern_get_total_active_balance.isRet i = false)
    (hs : stepScalar.run u = .ok (some i) w) (he : t = cpuStep s i)
    (ha : StateAgrees e.canRead w t) : Segment e u s w t [mkEvent s i] := by
  intro z f ys rest
  exact .step nc nr hs he ha rest

abbrev sp (e : Env) := e.cpu.reg 2#5
abbrev frame (e : Env) := sp e - 48#64

abbrev tmp (k : Kind) (e : Env) := (frame e + BitVec.ofNat 64 (bias k + 16)).toNat
def args (k : Kind) (e : Env) (a : Args) := Lantern.Reference.ActivationCall.redirect a (tmp k e)
def Saved (e : Env) (s : CPU) :=
  ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)

end Lantern.Proofs.RISCV64.ActivationChurn
