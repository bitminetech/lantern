import LanternProofs.RISCV64.ValidatorReward.Link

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

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 6#8)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 2#5 + 24#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 6#8)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5 + 24#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 8#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 32#64)
  | .Make_instruction_C (.C_BNEZ (d, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + (d +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_LD (0, .Cregidx 3, .Cregidx 3)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_SLLI (7, .Regidx 11)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 <<< 7)
  | .Make_instruction_M (.MUL (.Regidx y, .Regidx 5, .Regidx 5, op)) =>
      cpuPut (cpuAdvance s 4) 5#5 (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg 5#5) (s.reg y) op.result_part)
  | .Make_instruction_S (.STORE (0, .Regidx 5, .Regidx 28, 8)) =>
      { cpuAdvance s 4 with mem := _root_.Lantern.RISCV64.lantern_get_total_active_balance.memWrite64 s.mem (s.reg 28#5) (s.reg 5#5) }
  | i => BaseReward.cpuStep s i

def mkEvent (s : CPU) : instruction → Event
  | .Make_instruction_C (.C_LD (0, .Cregidx 3, .Cregidx 3)) =>
      ⟨s.pc,s.reg 2#5,[{write := false,address := s.reg 11#5,bytes := 8}],none⟩
  | i => BaseReward.mkEvent s i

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
      SailDWalk cr 0 v t w r es → Walk cr w r z f tail →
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
      obtain ⟨rfl,rfl,rfl⟩ := SailDWalk.unique leaf leaf'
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

end Lantern.Proofs.RISCV64.ValidatorReward
