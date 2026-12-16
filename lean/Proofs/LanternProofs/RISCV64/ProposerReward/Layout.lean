import LanternProofs.RISCV64.ProposerReward.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

structure Site extends base : ValidatorReward.Site where
  target : Addr
  high : BitVec 20
  low : BitVec 12

def Site.width (_ : Site) := 40
def Site.byte (l : Site) := linkedByte l.high l.low
def own (_ : Args) := 32
def depth (_ : Args) := 224
def save (_ : Args) := 16

theorem dims (a : Args) : 32 ≤ own a ∧ own a ≤ 32 ∧ own a % 16 = 0 ∧
    224 ≤ depth a ∧ depth a ≤ 224 := by unfold own depth;decide

abbrev Valid (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (depth a) (readable m a) (Within a.out 8) e m

def Loaded (e : Env) (l : Site) (s : CPU) :=
  ∀ i < l.width, s.mem (e.base + BitVec.ofNat 64 i) = l.byte i

abbrev sp (e : Env) := e.cpu.reg 2#5
abbrev frame (e : Env) (a : Args) := sp e - addr (own a)
abbrev tmp (e : Env) (a : Args) := (frame e a + 8#64).toNat
def args (e : Env) (a : Args) := redirect a (tmp e a)

def child (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Env :=
  let n := l.base.width
  let b := {e with sail := u, cpu := s, base := l.target, textBytes := n, entryOffset := 0, bound := 192, board := ScalarBoard u, view := StateAgrees e.canRead u s, execRun := ValidatorReward.Walk e.canRead}
  { b with
    placed := RAMWindow l.target (n+2) ∧ l.target.toNat % 4 = 0 ∧ ValidatorReward.Loaded b l.base s
    imageRead := ∀ q, Within l.target.toNat (n+2) q → e.canRead q 1 = true }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  fork : l.k = true
  text : e.textBytes = l.width
  entry : e.entryOffset = 0
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  placed : e.placed = (RAMWindow e.base (l.width+2) ∧ e.base.toNat % 4 = 0 ∧ Loaded e l e.cpu)
  read : e.imageRead = (∀ q, Within e.base.toNat (l.width+2) q → e.canRead q 1 = true)
  ram : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  run : e.execRun = Walk e.canRead
  reachable : (e.base + 8#64 + (l.high.signExtend 64 <<< 12)) + l.low.signExtend 64 = l.target
  name : e.calleeName l.target = "lantern_get_base_reward"
  win : RAMWindow l.target (l.base.width + 2)
  aligned : l.target.toNat % 4 = 0
  perm : ∀ p, Within l.target.toNat (l.base.width + 2) p →
    e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true
  bytes : ∀ i < l.base.width, e.cpu.mem (l.target + BitVec.ofNat 64 i) = l.base.byte i
  chain : ∀ u (s : CPU), s.reg 2#5 = frame e a → (∀ p, ¬stack e p → s.mem p = e.cpu.mem p) →
    ValidatorReward.Layout (child e l u s) (args e a) l.base
  writeRAM : ∀ p, e.canWrite p 1 = true → RAMWindow p 1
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

end Lantern.Proofs.RISCV64.ProposerReward
