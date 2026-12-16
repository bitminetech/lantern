import LanternProofs.RISCV64.GetAncestor.Prepared


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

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

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_BNEZ (3#8, .Cregidx 2#3)) =>
      {s with pc := if s.reg 10 ≠ 0 then s.pc + 6 else (cpuAdvance s 2).pc}
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 5#3, .Cregidx 3#3)) =>
      {cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 13) (s.reg 11)}
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      cpuPut (cpuAdvance s 2) 11 (read64Mem s.mem (s.reg 11))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 4#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12 (read64Mem s.mem (s.reg 12))
  | i => _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep s i

/-- The linked leaf has a complete scalar Sail walk ending at its own return.
Both boundaries carry the concrete machine, memory and CPU view. -/
inductive Walk (cr : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {u v : SailMachine} {s t : CPU} {i : instruction} :
      isRet i = true → stepScalar.run u = .ok (some i) v →
      t = cpuStep s i → StateAgrees cr v t →
      Walk cr u s v t [mkEvent s i]
  | next {u v z : SailMachine} {s t f : CPU} {i : instruction} {es : List Event} :
      isRet i = false → isCall i = false → stepScalar.run u = .ok (some i) v →
      t = cpuStep s i → StateAgrees cr v t →
      Walk cr v t z f es → Walk cr u s z f (mkEvent s i :: es)
  | call {u v w z : SailMachine} {s t r f : CPU} {i : instruction} {es tail : List Event} :
      isCall i = true → stepScalar.run u = .ok (some i) v →
      t = cpuStep s i → StateAgrees cr v t →
      Ancestor.SailWalk cr v t w r es → Walk cr w r z f tail →
      Walk cr u s z f (mkEvent s i :: es ++ tail)

theorem unique {cr u s v t es v' t' es'}
    (w : Walk cr u s v t es) (w' : Walk cr u s v' t' es') :
    v = v' ∧ t = t' ∧ es = es' := by
  induction w generalizing v' t' es' with
  | last ret step eq _ =>
    cases w' with
    | last _ step' eq' _ => rw [step] at step';cases step';rw [eq,eq']; exact ⟨rfl,rfl,rfl⟩
    | next nr _ step' _ _ _ => rw [step] at step';cases step';simp [ret] at nr
    | call hc step' _ _ _ _ =>
      rw [step] at step';cases step'
      rw [_root_.Lantern.RISCV64.lantern_get_total_active_balance.isCall_not_isRet hc] at ret
      contradiction
  | next nr nc step eq _ _ ih =>
    cases w' with
    | last ret step' _ _ => rw [step] at step';cases step';simp [ret] at nr
    | next _ _ step' eq' _ tail =>
      rw [step] at step';cases step';subst eq;subst eq'
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩
    | call hc step' _ _ _ _ => rw [step] at step';cases step';simp [hc] at nc
  | call hc step eq _ leaf _ ih =>
    cases w' with
    | last ret step' _ _ =>
      rw [step] at step';cases step'
      rw [_root_.Lantern.RISCV64.lantern_get_total_active_balance.isCall_not_isRet hc] at ret
      contradiction
    | next _ nc step' _ _ _ => rw [step] at step';cases step';simp [hc] at nc
    | call _ step' eq' _ leaf' tail =>
      rw [step] at step';cases step';subst eq;subst eq'
      obtain ⟨rfl,rfl,rfl⟩ := GenericSailWalk.unique leaf leaf'
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

structure Site where
  callee : Addr
  hi : BitVec 20
  lo : BitVec 12

def Loaded (g : Bool) (e : Env) (l : Site) (s : CPU) :=
  ∀ i < len g, s.mem (e.base + addr i) = linkedByte g l.hi l.lo i

def child (e : Env) (l : Site) (a : Args) (u : SailMachine) (s : CPU) : Env :=
  { e with
    sail := u
    cpu := s
    base := l.callee
    textBytes := 76
    entryOffset := 0
    bound := 0
    board := ScalarBoard u
    view := StateAgrees e.canRead u s
    placed := Ancestor.Placed a.shape e.canRead l.callee s.mem
    imageRead := ∀ q, Within l.callee.toNat 76 q → e.canRead q 1 = true
    execRun := Ancestor.SailWalk e.canRead }

structure Layout (g : Bool) (e : Env) (a : Args) (l : Site) : Prop where
  chosen : g = decide (a.fork = .gloas)
  text : e.textBytes = len g
  entry : e.entryOffset = 0
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  placed : e.placed = (RAMWindow e.base (len g+2) ∧ e.base.toNat % 4 = 0 ∧ Loaded g e l e.cpu)
  read : e.imageRead = (∀ q, Within e.base.toNat (len g+2) q → e.canRead q 1 = true)
  ram : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  run : e.execRun = Walk e.canRead
  reachable : (e.base + addr (site g) + (l.hi.signExtend 64 <<< 12)) + l.lo.signExtend 64 = l.callee
  name : e.calleeName l.callee = "lantern_ancestor"
  leaf : Ancestor.Placed a.shape e.canRead l.callee e.cpu.mem
  perm : ∀ p, Within l.callee.toNat 76 p →
    ¬stack e p ∧ ¬Within e.base.toNat (len g+2) p ∧ ¬e.canWrite p 1 = true
  store : RAMWindow (addr a.store) a.extent
  node : RAMWindow (addr a.node) (width a)
  slot : RAMWindow (addr a.slot) 8
  out : RAMWindow (addr a.out) (width a)

end Lantern.Proofs.RISCV64.GetAncestor
