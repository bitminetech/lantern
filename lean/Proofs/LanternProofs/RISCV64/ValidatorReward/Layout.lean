import LanternProofs.RISCV64.ValidatorReward.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

structure Site extends BaseReward.Site where
  inc : Addr
  k : Bool
  ph : BitVec 20
  pl : BitVec 12
  sh : BitVec 20
  sl : BitVec 12

def Site.size (l : Site) := l.toSite.size
def Site.width (l : Site) := len l.k l.preset
def Site.byte (l : Site) := linkedByte l.k l.preset l.ph l.pl l.sh l.sl
def target (l : Site) := if l.k then l.callee else l.inc
def own (a : Args) := if early a then 64 else 48
def depth (a : Args) := if early a then 192 else 224
def save (a : Args) := own a - 16

theorem dims (a : Args) : 48 ≤ own a ∧ own a ≤ 64 ∧ own a % 16 = 0 ∧
    192 ≤ depth a ∧ depth a ≤ 224 := by
  unfold own depth;cases early a <;> decide

abbrev Valid (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (depth a) (readable m a) (Within a.out 8) e m

def Loaded (e : Env) (l : Site) (s : CPU) :=
  ∀ i < l.width, s.mem (e.base + BitVec.ofNat 64 i) = l.byte i

def child (e : Env) (l : Site) := BaseReward.child e l.toSite
def AtCall (l : Site) := BaseReward.AtCall l.toSite
abbrev slotCode (l : Site) := BaseReward.slotCode l.toSite
abbrev epochByte (l : Site) := BaseReward.epochByte l.toSite

def incEnv (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Env :=
  let b := {e with sail := u, cpu := s, base := l.inc, textBytes := 60, entryOffset := 0, bound := 176, board := ScalarBoard u, view := StateAgrees e.canRead u s, execRun := SailDWalk e.canRead 0}
  { b with
    placed := RAMWindow l.inc 62 ∧ l.inc.toNat % 4 = 0 ∧ BaseReward.Loaded b l.toSite s
    imageRead := ∀ q, Within l.inc.toNat 62 q → e.canRead q 1 = true }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  fork : l.k = early a
  text : e.textBytes = l.width
  entry : e.entryOffset = 0
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  placed : e.placed = (RAMWindow e.base (l.width+2) ∧ e.base.toNat % 4 = 0 ∧ Loaded e l e.cpu)
  read : e.imageRead = (∀ q, Within e.base.toNat (l.width+2) q → e.canRead q 1 = true)
  ram : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  run : e.execRun = Walk e.canRead
  reachable : (e.base + 14#64 + (l.ph.signExtend 64 <<< 12)) + l.pl.signExtend 64 = target l
  rootReach : l.k = true → (e.base + 28#64 + (l.sh.signExtend 64 <<< 12)) + l.sl.signExtend 64 = l.root
  incReach : l.k = false → (l.inc + 8#64 + (l.hi.signExtend 64 <<< 12)) + l.lo.signExtend 64 = l.callee
  incRoot : l.k = false → (l.inc + 22#64 + (l.rh.signExtend 64 <<< 12)) + l.rl.signExtend 64 = l.root
  incName : l.k = false → e.calleeName l.inc = "lantern_get_base_reward_per_increment"
  incWin : l.k = false → RAMWindow l.inc 62
  incAlign : l.k = false → l.inc.toNat % 4 = 0
  incCode : l.k = false → ∀ i < 60, e.cpu.mem (l.inc + BitVec.ofNat 64 i) =
    BaseReward.linkedByte l.hi l.lo l.rh l.rl i
  incPerm : l.k = false → ∀ p, Within l.inc.toNat 62 p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true ∧
    ¬Within l.callee.toNat l.size p ∧ ¬Within l.epoch.toNat 24 p ∧ ¬Within l.slot.toNat 12 p ∧
    ¬Within l.root.toNat 52 p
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
    RAMWindow e.base (l.width+2) ∧ e.base.toNat % 4 = 0 ∧ Loaded e l e.cpu :=
  h.placed ▸ v.placed

theorem imageReads (h : Layout e a l) (v : Valid e m a) :
    ∀ p, Within e.base.toNat (l.width+2) p → e.canRead p 1 = true :=
  h.read ▸ v.imageRead

theorem reloadText (h : Layout e a l) (v : Valid e m a)
    (same : ∀ p, image e p → s.mem p = e.cpu.mem p) : Loaded e l s := by
  intro i hi
  obtain ⟨win,_,text⟩ := placed h v
  rw [same _ (by unfold image; rw [h.text]; exact byteIn ⟨win.1,by have := win.2; omega⟩ hi)]
  exact text i hi


abbrev sp (e : Env) := e.cpu.reg 2#5
abbrev frame (e : Env) (a : Args) := sp e - addr (own a)
abbrev tmp (e : Env) (a : Args) := (frame e a + 24#64).toNat
def args (e : Env) (a : Args) := Lantern.Reference.BalanceCall.redirect a.toArgs (tmp e a)

end Lantern.Proofs.RISCV64.ValidatorReward
