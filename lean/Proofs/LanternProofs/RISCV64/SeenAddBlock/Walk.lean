import LanternProofs.RISCV64.SeenAddBlock.Link

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADD (.Regidx d,.Regidx x)) =>
      cpuPut (cpuAdvance s 2) d (s.reg d + s.reg x)
  | .Make_instruction_B (.BTYPE (v,.Regidx y,.Regidx x,.BEQ)) =>
      if s.reg x = s.reg y then {s with pc := s.pc + v.signExtend 64} else cpuAdvance s 4
  | .Make_instruction_L (.LOAD (v,.Regidx x,.Regidx d,false,8)) =>
      cpuPut (cpuAdvance s 4) d (read64Mem s.mem (s.reg x + v.signExtend 64))
  | .Make_instruction_S (.STORE (v,.Regidx y,.Regidx x,8)) =>
      {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg x + v.signExtend 64) (s.reg y)}
  | .Make_instruction_C (.C_LD (v,.Cregidx x,.Cregidx y)) =>
      cpuPut (cpuAdvance s 2) (8+y.setWidth 5) (read64Mem s.mem (s.reg (8+x.setWidth 5) + v.setWidth 64 * 8))
  | .Make_instruction_C (.C_SD (v,.Cregidx x,.Cregidx y)) =>
      {cpuAdvance s 2 with mem := store64Mem s.mem (s.reg (8+x.setWidth 5) + v.setWidth 64 * 8) (s.reg (8+y.setWidth 5))}
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx d,v)) =>
      cpuPut (cpuAdvance s 2) (8+d.setWidth 5) (s.reg 2 + v.setWidth 64 * 4)
  | .Make_instruction_C (.C_ADDI (v,.Regidx d)) =>
      cpuPut (cpuAdvance s 2) d (s.reg d + v.signExtend 64)
  | .Make_instruction_C (.C_BNEZ (v,.Cregidx x)) =>
      if s.reg (8+x.setWidth 5) ≠ 0 then {s with pc := s.pc + v.signExtend 64 * 2} else cpuAdvance s 2
  | .Make_instruction_C (.C_LI (v,.Regidx d)) =>
      cpuPut (cpuAdvance s 2) d (v.signExtend 64)
  | .Make_instruction_B (.BTYPE (v,.Regidx y,.Regidx x,.BGEU)) =>
      if s.reg y ≤ s.reg x then {s with pc := s.pc + v.signExtend 64} else cpuAdvance s 4
  | .Make_instruction_I (.ITYPE (v,.Regidx x,.Regidx d,.ADDI)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x + v.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.ADD)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x + s.reg y)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SUB)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x - s.reg y)
  | .Make_instruction_M (.MUL (.Regidx y,.Regidx x,.Regidx d,_)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x * s.reg y)
  | .Make_instruction_D (.DIV (.Regidx y,.Regidx x,.Regidx d,true)) =>
      cpuPut (cpuAdvance s 4) d (if s.reg y = 0 then -1 else s.reg x / s.reg y)
  | i => BaseReward.cpuStep s i

def mkEvent (s : CPU) (i : instruction) : Event :=
  let xs := match i with
    | .Make_instruction_C (.C_LD (v,.Cregidx x,_)) =>
      [DataAccess.mk false (s.reg (8+x.setWidth 5) + v.setWidth 64 * 8) 8]
    | .Make_instruction_C (.C_SD (v,.Cregidx x,_)) =>
      [DataAccess.mk true (s.reg (8+x.setWidth 5) + v.setWidth 64 * 8) 8]
    | .Make_instruction_S (.STORE (v,_,.Regidx x,8)) =>
      [DataAccess.mk true (s.reg x + v.signExtend 64) 8]
    | _ => (BaseReward.mkEvent s i).accesses
  {BaseReward.mkEvent s i with accesses := xs}

/-- Each nested call executes the complete scalar Sail walk of its linked callee. -/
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
      RootLookup.SailWalk cr v t w r es → Walk cr w r z f tail →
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

def Segment (e : Env) (u : SailMachine) (s : CPU) (w : SailMachine) (t : CPU) (xs : List Event) :=
  ∀ ⦃z f ys⦄, Walk e.canRead w t z f ys → Walk e.canRead u s z f (xs ++ ys)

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
  exact .next nr nc hs he ha rest

end Lantern.Proofs.RISCV64.SeenAddBlock
