import LanternProofs.RISCV64.BalanceChurn.Arithmetic
import LanternProofs.RISCV64.BalanceChurn.Transfers
import LanternProofs.RISCV64.BalanceChurn.Config

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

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

open Lantern.Reference.BalanceChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

private theorem read64Mem_eq_of_agree (mem : Lantern.Reference.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (hfit : Fits a 8) (hagree : ∀ p, Within a 8 p → mem p = m p) :
    read64Mem mem (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := read64Mem_eq_u64At mem a hfit
  have h2 : u64At mem a = u64At m a := by
    have hb : ∀ j < 8, mem (BitVec.ofNat 64 (a + j)) = m (BitVec.ofNat 64 (a + j)) := fun j hj => by
      apply hagree; unfold Within; unfold Fits at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have b0 := hb 0 (by omega); simp only [Nat.add_zero] at b0
    have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega); have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
    simp only [u64At, readLE, byteAt, addr, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt m a)]

theorem cfgRead (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume e m a t) (off : Nat) (ho : off = divisorOffset k ∨ off = 176) :
    RAMWindow (addr (a.config + off)) 8 ∧ (addr (a.config + off)).toNat % 8 = 0 ∧
    canReadSpan e.canRead (addr (a.config + off)) 8 = true ∧
    (read64Mem t.mem (addr (a.config + off))).toNat = u64At m (a.config + off) := by
  have cfg : a.config + 1928 ≤ 2^64 := ent.cfg
  have ub : divisorOffset k ≤ 1368 := by cases k <;> decide
  have fit : Fits (a.config + off) 8 := by unfold Fits; omega
  have inc (p : Addr) (hp : Within (a.config + off) 8 p) : readable k m a p := by
    right
    rcases ho with rfl|rfl
    · exact .inl hp
    · exact .inr hp
  have perm (j : Nat) (hj : j < 8) :
      e.canRead (addr (a.config + off) + BitVec.ofNat 64 j) 1 = true := by
    apply v.readPerm
    apply inc
    unfold Within addr
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨ramWindow_of_canRead8 e.canRead h.ram fit perm,?_,canReadSpan_of perm,?_⟩
  · have al := ent.aligned
    have da : divisorOffset k % 8 = 0 := by cases k <;> decide
    unfold addr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.config + off < 2^64 by omega)]
    rcases ho with rfl|rfl <;> omega
  · rw [read64Mem_eq_of_agree t.mem m _ fit (fun p hp =>
        (r.outside _ (fun st => (v.stackApart p st).2.1 (inc p hp))).trans (v.memory _)),
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Lantern.Reference.GetTotalActiveBalance.u64At_lt _ _)]

abbrev iDivisor (k : Kind) : instruction :=
  .Make_instruction_L (.LOAD (BitVec.ofNat 12 (divisorOffset k), .Regidx 11#5, .Regidx 6#5, false, 8))

theorem step_divisor (h : Layout k e a l) (v : Valid k e m a) (ready : Ready k e l u s (body k + 2))
    (cfg : s.reg 11#5 = addr a.config) (hw : RAMWindow (addr (a.config + divisorOffset k)) 8)
    (ha : (addr (a.config + divisorOffset k)).toNat % 8 = 0)
    (hr : canReadSpan e.canRead (addr (a.config + divisorOffset k)) 8 = true) :
    ∃ w, stepScalar.run u = .ok (some (iDivisor k)) w ∧
      ScalarBoard w ∧ StateAgrees e.canRead w (cpuStep s (iDivisor k)) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b,ag,pc,_,_,code⟩ := ready
  unfold addr at hw ha hr
  rw [BitVec.ofNat_add] at hw ha hr
  cases k with
  | balance =>
    exact step_ld160 u s e.base l.hi l.lo b ag win al read code pc
      (by rw [cfg]; exact hw) (by rw [cfg]; exact ha) (by rw [cfg]; exact hr)
  | exit =>
    exact step_ld1368 u s e.base l.hi l.lo b ag win al read code pc
      (by rw [cfg]; exact hw) (by rw [cfg]; exact ha) (by rw [cfg]; exact hr)

end Lantern.Proofs.RISCV64.BalanceChurn
