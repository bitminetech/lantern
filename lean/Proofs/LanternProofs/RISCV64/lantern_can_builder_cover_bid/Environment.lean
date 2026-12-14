import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Footprint

/-! The RV64 core ABI over the fixed Sail board. The caller and callee are
different immutable executable images with linked, signed call placement. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000

def calleeSymbol : String := "lantern_get_pending_balance_to_withdraw_for_builder"

def codeMem (l : Placement) (p : Preset) (s : CPU) : Prop :=
  CallerCodePlaced l p s.mem ∧ CalleeTrace.CodePlaced p l.callee s.mem

def callerEnv (p : Preset) (l : Placement) (m : SailMachine) (s : CPU) : Env where
  sail := m
  cpu := s
  base := l.caller
  textBytes := fetchBytes p
  entryOffset := 0
  bound := 112
  calleeName := fun target => if target = l.callee then calleeSymbol else ""
  view := StateAgrees ramWindowPred m s
  board := ScalarBoard m
  placed := codeMem l p s
  imageRead := ∀ q, Within l.caller.toNat (fetchBytes p) q → ramWindowPred q 1 = true
  canRead := ramWindowPred
  canWrite := ramWindowPred
  execRun := CalleeTrace.SailDWalk ramWindowPred 0

def CalleeImage (l : Placement) (p : Preset) (q : Addr) : Prop :=
  Within l.callee.toNat (CalleeTrace.fetchTextBytes p) q

def coreArgs (a : Args) : List Nat := [a.state, a.builderIndex, a.bidAmount, a.out]

structure LinkedEntry (e : Env) (m : Memory) (a : Args) (l : Placement) : Prop where
  config : e = callerEnv a.preset l e.sail e.cpu
  placement : l.Valid a.preset
  abi : Admissible (coreArgs a) 112 (spec.readable m a) (spec.writable m a) e m
  calleeStack : ∀ q, stack e q → ¬CalleeImage l a.preset q
  calleeWritable : ∀ q, spec.writable m a q → ¬CalleeImage l a.preset q

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a := ∃ l, LinkedEntry e m a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

/-- Branches can skip the linked callee. Its bound is based on public list
counts and includes the complete outer caller path when taken. -/
def stepBound (m : Memory) (a : Args) : Nat :=
  79 + CalleeTrace.stepBound m (toCalleeArgs a 0)

def frameBase (s : CPU) : Addr := s.reg 2#5 - 112#64

theorem frameBaseNat (s : CPU) (hlo : 112 ≤ (s.reg 2#5).toNat) :
    (frameBase s).toNat = (s.reg 2#5).toNat - 112 := by
  unfold frameBase
  rw [BitVec.toNat_sub_of_le (by exact hlo)]
  rfl

theorem frameBaseRestores (s : CPU) : frameBase s + 112#64 = s.reg 2#5 := by
  unfold frameBase
  exact BitVec.sub_add_cancel _ _

theorem frameWindow {m : SailMachine} {s : CPU} {l : Placement} {p : Preset} {a : Args} {mem : Memory}
    (h : Admissible (coreArgs a) 112 (spec.readable mem a) (spec.writable mem a) (callerEnv p l m s) mem) :
    RAMWindow (frameBase s) 112 ∧ (frameBase s).toNat % 16 = 0 := by
  have hn := h.stackRAM
  have ha := h.spAligned
  change 0x80000000 + 112 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000 at hn
  change (s.reg 2#5).toNat % 16 = 0 at ha
  unfold RAMWindow
  rw [frameBaseNat s (by omega)]
  omega

theorem stackFrame {m : SailMachine} {s : CPU} {l : Placement} {p : Preset} {a : Args} {mem : Memory}
    (h : Admissible (coreArgs a) 112 (spec.readable mem a) (spec.writable mem a) (callerEnv p l m s) mem)
    (q : Addr) : stack (callerEnv p l m s) q ↔ Within (frameBase s).toNat 112 q := by
  have hn := h.stackRAM.1
  change 0x80000000 + 112 ≤ (s.reg 2#5).toNat at hn
  unfold stack Within
  change ((s.reg 2#5).toNat - 112 ≤ q.toNat ∧ q.toNat < (s.reg 2#5).toNat) ↔ _
  rw [frameBaseNat s (by omega)]
  omega

theorem codeByteIn {base : Addr} {n i : Nat} (h : RAMWindow base n) (hi : i < n) :
    Within base.toNat n (base + addr i) := by
  obtain ⟨_, hb⟩ := h
  have hsum : base.toNat + i < 2 ^ 64 := by omega
  have hi' : i < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hsum]
  omega

theorem keepCode {s t : CPU} {l : Placement} {p : Preset} (h : l.Valid p) (hc : codeMem l p s)
    (same : ∀ q, (Within l.caller.toNat (fetchBytes p) q ∨ CalleeImage l p q) → t.mem q = s.mem q) :
    codeMem l p t := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [same _ (Or.inl (codeByteIn h.1 (by unfold fetchBytes; omega)))]
    exact hc.1 i hi
  · refine ⟨hc.2.1, hc.2.2.1, ?_⟩
    intro i hi
    rw [same _ (Or.inr (codeByteIn h.2.1 (by unfold CalleeTrace.fetchTextBytes; omega)))]
    exact hc.2.2.2 i hi

theorem storeReads {m : Memory} {a : Args} (h : spec.entry m a) (s : Memory) (v : Addr) :
    ∀ q, spec.readable m a q → store64Mem s (addr a.out) v q = s q := by
  intro q hq
  apply store64Mem_outside s a.out v (outputWord h).1
  intro ho
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, hb, hw, hi, hd⟩
  unfold Lantern.Reference.Apart at hs hb hw hi hd
  unfold Within at ho
  rcases hq with hr | hr | hr | hr | hr <;> unfold Within at hr <;> omega

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
