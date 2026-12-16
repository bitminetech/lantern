import LanternProofs.RISCV64.lantern_get_builder_bid_limit.Equal
import LanternProofs.RISCV64.SidecarFulu.Program
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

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

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_S (.SHIFTIOP (n,.Regidx x,.Regidx y,.SRLI)) =>
      cpuPut (cpuAdvance s 4) y (s.reg x >>> n.toNat)
  | .Make_instruction_B (.BTYPE (off,.Regidx y,.Regidx x,.BNE)) =>
      {s with pc := if s.reg x ≠ s.reg y then s.pc + off.signExtend 64 else (cpuAdvance s 4).pc}
  | .Make_instruction_B (.BTYPE (off,.Regidx y,.Regidx x,.BEQ)) =>
      {s with pc := if s.reg x = s.reg y then s.pc + off.signExtend 64 else (cpuAdvance s 4).pc}
  | .Make_instruction_B (.BTYPE (off,.Regidx y,.Regidx x,.BLTU)) =>
      {s with pc := if (s.reg x).toNat < (s.reg y).toNat then s.pc + off.signExtend 64 else (cpuAdvance s 4).pc}
  | i => Lantern.RISCV64.lantern_get_builder_bid_limit.cpuStep s i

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
      Lantern.Proofs.RISCV64.lantern_get_blob_parameters.SailWalk cr v t w r es → Walk cr w r z f tail →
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

def Loaded (g : Bool) (base : Addr) (l : Site) (s : CPU) :=
  ∀ i < len g, s.mem (base + addr i) = linkedByte g l.hi l.lo i


def child (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Env :=
  { e with
    sail := u
    cpu := s
    base := l.callee
    textBytes := 64
    entryOffset := 0
    bound := 0
    canRead := ramWindowPred
    board := ScalarBoard u
    view := StateAgrees ramWindowPred u s
    placed := Lantern.Proofs.RISCV64.lantern_get_blob_parameters.Placed l.callee s
    imageRead := ∀ q, Within l.callee.toNat 64 q → ramWindowPred q 1 = true
    execRun := Lantern.Proofs.RISCV64.lantern_get_blob_parameters.SailWalk ramWindowPred }

structure Layout (g : Bool) (e : Env) (a : Args) (l : Site) : Prop where
  chosen : g = decide (a.preset = .minimal)
  text : e.textBytes = len g
  entry : e.entryOffset = 0
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = (RAMWindow e.base (len g+2) ∧ e.base.toNat % 2 = 0 ∧ Loaded g e.base l e.cpu)
  read : e.imageRead = (∀ q, Within e.base.toNat (len g+2) q → e.canRead q 1 = true)
  ram : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  run : e.execRun = Walk ramWindowPred
  reachable : (e.base + addr (site g) + (l.hi.signExtend 64 <<< 12)) + l.lo.signExtend 64 = l.callee

  name : e.calleeName l.callee = "lantern_get_blob_parameters"
  leaf : Lantern.Proofs.RISCV64.lantern_get_blob_parameters.Placed l.callee e.cpu
  perm : ∀ p, Within l.callee.toNat 64 p →
    ¬stack e p ∧ ¬Within e.base.toNat (len g+2) p ∧ ¬e.canWrite p 1 = true
  side : RAMWindow (addr a.sidecar) (sideBytes a)
  source : RAMWindow (addr a.source) (sourceBytes a)
  out : RAMWindow (addr a.out) 8

abbrev Valid (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 128 (readable m a) (Within a.out 8) e m

structure Instance extends Env where
  link : Site

def machine : Machine Args where
  Env := Instance
  Final := Final
  admissible p m a := ∃ g, Layout g p.toEnv a p.link ∧ Valid p.toEnv m a
  stack p := stack p.toEnv
  exec p := Exec p.toEnv
  returned p f := Returned p.toEnv f ∧ SystemRegistersAgree p.toEnv.sail f.sail
  samePublic p q := SamePublic p.toEnv q.toEnv ∧ p.link = q.link

end Lantern.Proofs.RISCV64.SidecarFulu
