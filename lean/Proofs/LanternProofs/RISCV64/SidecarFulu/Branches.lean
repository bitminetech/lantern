import LanternProofs.RISCV64.SidecarFulu.Store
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

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

theorem natAddr (x : Nat) (lt : x < 2^64) : (addr x).toNat = x := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

theorem eqAddr (x y : Nat) (lx : x < 2^64) (ly : y < 2^64) : addr x = addr y ↔ x = y := by
  constructor
  · intro h; rw [←natAddr x lx,←natAddr y ly,h]
  · intro h;rw [h]

theorem test42 (p : Ready g e m a l u s 42) (_he : Entry m a)
    (v5 : s.reg 5 = addr (index m a)) (v6 : s.reg 6 = addr (128)) :
    ∃ v t, Ready g e m a l v t (if ¬index m a < 128 then 110 else 46) ∧
      t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧ Segment u s v t [tick e 42] := by
  have flag : ((s.reg 6).toNat ≤ (s.reg 5).toNat) ↔ (¬index m a < 128) := by
    rw [v5,v6,natAddr (index m a) (GetBlobParameters.u64At_lt _ _),natAddr 128 (by decide)]
    exact (Nat.not_lt).symm
  refine p.branch (go42 p) _ ?_ rfl
  change {s with pc := if (s.reg 6).toNat ≤ (s.reg 5).toNat then s.pc + addr 68 else s.pc + addr 4} = _
  rw [p.pc,pcAdvance,pcAdvance]
  by_cases h : ¬index m a < 128
  · rw [ite_eq_left h,ite_eq_left (flag.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt flag.mp h)]

theorem test50 (p : Ready g e m a l u s 50) (he : Entry m a)
    (v5 : s.reg 5 = addr (commits m a)) :
    ∃ v t, Ready g e m a l v t (if commits m a = 0 then 110 else 54) ∧
      t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧ Segment u s v t [tick e 50] := by
  have flag : (s.reg 5 = s.reg 0) ↔ (commits m a = 0) := by
    rw [v5];exact eqAddr _ 0 (by have := he.commitsBound;omega) (by decide)
  refine p.branch (go50 p) _ ?_ rfl
  change {s with pc := if s.reg 5 = s.reg 0 then s.pc + addr 60 else s.pc + addr 4} = _
  rw [p.pc,pcAdvance,pcAdvance]
  by_cases h : commits m a = 0
  · rw [ite_eq_left h,ite_eq_left (flag.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt flag.mp h)]

theorem test84 (p : Ready g e m a l u s 84) (he : Entry m a)
    (v5 : s.reg 5 = addr (commits m a)) (v6 : s.reg 6 = addr (limit m a)) :
    ∃ v t, Ready g e m a l v t (if ¬commits m a ≤ limit m a then 110 else 88) ∧
      t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧ Segment u s v t [tick e 84] := by
  have flag : ((s.reg 6).toNat < (s.reg 5).toNat) ↔ (¬commits m a ≤ limit m a) := by
    rw [v5,v6,natAddr _ (limit_lt m a),natAddr _ (by have := he.commitsBound;omega)]
    exact (Nat.not_le).symm
  refine p.branch (go84 p) _ ?_ rfl
  change {s with pc := if (s.reg 6).toNat < (s.reg 5).toNat then s.pc + addr 26 else s.pc + addr 4} = _
  rw [p.pc,pcAdvance,pcAdvance]
  by_cases h : ¬commits m a ≤ limit m a
  · rw [ite_eq_left h,ite_eq_left (flag.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt flag.mp h)]

theorem test92 (p : Ready g e m a l u s 92) (he : Entry m a)
    (v5 : s.reg 5 = addr (commits m a)) (v6 : s.reg 6 = addr (cells m a)) :
    ∃ v t, Ready g e m a l v t (if ¬cells m a = commits m a then 110 else 96) ∧
      t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧ Segment u s v t [tick e 92] := by
  have flag : (s.reg 6 ≠ s.reg 5) ↔ (¬cells m a = commits m a) := by
    rw [v5,v6];exact not_congr (eqAddr _ _ (by have := he.cellsBound;omega) (by have := he.commitsBound;omega))
  refine p.branch (go92 p) _ ?_ rfl
  change {s with pc := if s.reg 6 ≠ s.reg 5 then s.pc + addr 18 else s.pc + addr 4} = _
  rw [p.pc,pcAdvance,pcAdvance]
  by_cases h : ¬cells m a = commits m a
  · rw [ite_eq_left h,ite_eq_left (flag.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt flag.mp h)]

theorem test100 (p : Ready g e m a l u s 100) (he : Entry m a)
    (v5 : s.reg 5 = addr (commits m a)) (v6 : s.reg 6 = addr (proofs m a)) :
    ∃ v t, Ready g e m a l v t (if ¬proofs m a = commits m a then 110 else 104) ∧
      t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧ Segment u s v t [tick e 100] := by
  have flag : (s.reg 6 ≠ s.reg 5) ↔ (¬proofs m a = commits m a) := by
    rw [v5,v6];exact not_congr (eqAddr _ _ (by have := he.proofsBound;omega) (by have := he.commitsBound;omega))
  refine p.branch (go100 p) _ ?_ rfl
  change {s with pc := if s.reg 6 ≠ s.reg 5 then s.pc + addr 10 else s.pc + addr 4} = _
  rw [p.pc,pcAdvance,pcAdvance]
  by_cases h : ¬proofs m a = commits m a
  · rw [ite_eq_left h,ite_eq_left (flag.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt flag.mp h)]

end Lantern.Proofs.RISCV64.SidecarFulu
