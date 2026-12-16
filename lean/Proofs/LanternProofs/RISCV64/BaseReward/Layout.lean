import LanternProofs.RISCV64.BaseReward.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

structure Site where
  callee : Addr
  root : Addr
  rh : BitVec 20
  rl : BitVec 12
  epoch : Addr
  slot : Addr
  preset : Preset
  hi : BitVec 20
  lo : BitVec 12
  hi1 : BitVec 20
  lo1 : BitVec 12
  hi3 : BitVec 20
  lo3 : BitVec 12

def Site.size (l : Site) := _root_.Lantern.RISCV64.lantern_get_total_active_balance.fetchTextBytes l.preset

abbrev Valid (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 176 (readable m a) (Within a.out 8) e m

def Loaded (e : Env) (l : Site) (s : CPU) :=
  ∀ i < 60, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte l.hi l.lo l.rh l.rl i

def AtCall (l : Site) (s : CPU) :=
  ∀ i < _root_.Lantern.RISCV64.lantern_get_total_active_balance.presetTextBytes l.preset,
    s.mem (l.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte l.preset l.hi1 l.lo1 i

abbrev slotCode (l : Site) := _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes l.preset
abbrev epochByte (l : Site) := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte l.hi3 l.lo3

def child (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Env :=
  { e with
    sail := u
    cpu := s
    base := l.callee
    textBytes := l.size
    entryOffset := 0
    bound := 128
    board := ScalarBoard u
    view := StateAgrees e.canRead u s
    placed := RAMWindow l.callee l.size ∧ l.callee.toNat % 4 = 0 ∧ AtCall l s
    imageRead := ∀ q, Within l.callee.toNat l.size q → e.canRead q 1 = true
    execRun := SailDWalk e.canRead 0 }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  text : e.textBytes = 60
  entry : e.entryOffset = 0
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  placed : e.placed = (RAMWindow e.base 62 ∧ e.base.toNat % 4 = 0 ∧ Loaded e l e.cpu)
  read : e.imageRead = (∀ q, Within e.base.toNat 62 q → e.canRead q 1 = true)
  ram : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  run : e.execRun = SailDWalk e.canRead 0
  reachable : (e.base + 8#64 + (l.hi.signExtend 64 <<< 12)) + l.lo.signExtend 64 = l.callee
  rootReach : (e.base + 22#64 + (l.rh.signExtend 64 <<< 12)) + l.rl.signExtend 64 = l.root
  rootName : e.calleeName l.root = "lantern_integer_squareroot"
  rootWin : RAMWindow l.root 52
  rootAlign : l.root.toNat % 4 = 0
  rootPerm : ∀ p, Within l.root.toNat 52 p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true ∧
    ¬Within l.callee.toNat l.size p ∧ ¬Within l.epoch.toNat 24 p ∧ ¬Within l.slot.toNat 12 p
  rootCode : ∀ i < 50, e.cpu.mem (l.root + BitVec.ofNat 64 i) =
    _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte i
  writeRAM : ∀ p, e.canWrite p 1 = true → RAMWindow p 1
  name : e.calleeName l.callee = "lantern_get_total_active_balance"
  win : RAMWindow l.callee l.size
  aligned : l.callee.toNat % 4 = 0
  active : AtCall l e.cpu
  perm : ∀ p, Within l.callee.toNat l.size p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true
  epoch : (l.callee + 32#64 + (l.hi1.signExtend 64 <<< 12)) + l.lo1.signExtend 64 = l.epoch
  slot : (l.epoch + 8#64 + (l.hi3.signExtend 64 <<< 12)) + l.lo3.signExtend 64 = l.slot
  name1 : e.calleeName l.epoch = "lantern_get_current_epoch"
  name3 : e.calleeName l.slot = "lantern_compute_epoch_at_slot"
  win1 : RAMWindow l.epoch 24
  al1 : l.epoch.toNat % 4 = 0
  perm1 : ∀ p, Within l.epoch.toNat 24 p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬Within l.callee.toNat l.size p ∧
    ¬e.canWrite p 1 = true ∧ ¬image e p
  code1 : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
    e.cpu.mem (l.epoch + BitVec.ofNat 64 i) = epochByte l i
  win3 : RAMWindow l.slot 12
  al3 : l.slot.toNat % 4 = 0
  perm3 : ∀ p, Within l.slot.toNat 12 p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬Within l.callee.toNat l.size p ∧
    ¬Within l.epoch.toNat 24 p ∧ ¬e.canWrite p 1 = true ∧ ¬image e p
  code3 : ∀ i < (slotCode l).size, e.cpu.mem (l.slot + BitVec.ofNat 64 i) = (slotCode l)[i]!.toBitVec
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : RAMWindow (addr a.state) a.stateBytes
  scratch : RAMWindow (addr a.scratch) a.scratchBytes
  sr : ∀ p, Within a.state a.stateBytes p → e.canRead p 1 = true
  sw : ∀ p, Within a.scratch a.scratchBytes p → e.canRead p 1 = true ∧ e.canWrite p 1 = true

def machine : Machine Args where
  Env := Contract.Env
  Final := Contract.Final
  admissible e m a := Valid e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

theorem placed (h : Layout e a l) (v : Valid e m a) :
    RAMWindow e.base 62 ∧ e.base.toNat % 4 = 0 ∧ Loaded e l e.cpu :=
  h.placed ▸ v.placed

theorem imageReads (h : Layout e a l) (v : Valid e m a) :
    ∀ p, Within e.base.toNat 62 p → e.canRead p 1 = true :=
  h.read ▸ v.imageRead

theorem byteIn {b : Addr} {len i : Nat} (win : RAMWindow b len) (hi : i < len) :
    Within b.toNat len (b + BitVec.ofNat 64 i) := by
  have := win.noWrap
  unfold Within
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem reloadText (h : Layout e a l) (v : Valid e m a)
    (same : ∀ p, image e p → s.mem p = e.cpu.mem p) : Loaded e l s := by
  intro i hi
  obtain ⟨win,_,text⟩ := placed h v
  rw [same _ (by unfold image; rw [h.text]; exact byteIn ⟨win.1,by have := win.2; omega⟩ hi)]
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
abbrev tmp (e : Env) := (frame e + 8#64).toNat
def args (e : Env) (a : Args) := Lantern.Reference.BalanceCall.redirect a (tmp e)
def Saved (e : Env) (s : CPU) :=
  ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)

end Lantern.Proofs.RISCV64.BaseReward
