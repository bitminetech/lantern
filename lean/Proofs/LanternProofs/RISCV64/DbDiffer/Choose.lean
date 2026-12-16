import LanternProofs.RISCV64.DbDiffer.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

def chooseLog (e : Env) (a : Args) :=
  quiet e 20 ::
  (if a.common < a.start+8 then quiet e 48 :: scan e a a.start (a.stop-a.start) else fastLog e a)

theorem choose (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 20 u s)
    (state : s.reg 11 = addr a.state)
    (base : s.reg 10 = addr a.base)
    (common : s.reg 5 = addr a.common)
    (size : s.reg 6 = addr a.size)
    (ix : s.reg 7 = addr (a.start))
    (lim : s.reg 28 = addr (a.start+8)) :
    Runs e m a u s (ref m a) (chooseLog e a) := by
  have bounds := he.bounds
  unfold chooseLog
  by_cases short : a.common < a.start+8
  · simp only [short,ite_true,ite_false]
    refine branch ha h _ (by decide) (by decide) (by decide) (decode20 u h.board)
      rfl rfl (48) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireBltu u s h.agree h.board 5 28 (28)
        (readyAligned ha h _ 48 rfl (by decide) (by decide))
      have eq : cpuStep s (br 5 28 (28) .BLTU) = {s with pc := pcAt e (48)} := by
        change (if decide ((s.reg 5).toNat < (s.reg 28).toNat) then {s with pc := s.pc + ((28) : BitVec 13).signExtend 64}
          else cpuAdvance s 4) = _
        rw [show s.reg 5 = _ from common,show s.reg 28 = _ from lim,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.common < 2^64),Nat.mod_eq_of_lt (by omega : a.start+8 < 2^64)]
        have dst : (48) = if (a.common) < (a.start+8) then 48 else 24 := by split <;> first | rfl | omega
        rw [congrArg (pcAt e) dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s (br 5 28 (28) .BLTU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u1 h1
    let s1 := {s with pc := pcAt e (48)}
    change Ready e (48) u1 s1 at h1
    refine putStep ha h1 _ (by decide) (by decide) (by decide) (decode48 u1 h1.board)
      rfl 29 (by decide) (0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u1 s1 h1.agree h1.board 29 0 0
      have eq : cpuStep s1 (addi 29 0 0) = cpuPut (cpuAdvance s1 4) 29 0 := by
        rfl
      change StateAgrees e.canRead w (cpuStep s1 (addi 29 0 0)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq,rfl⟩
    intro u2 s2 h2 _ val2 keep2
    exact loop he ha (a.stop-a.start) a.start (by omega) 0 (startGood he)
      (by rw [ite_eq_left bounds.1];exact h2)
      ((keep2 11 (by decide)).trans state)
      ((keep2 10 (by decide)).trans base)
      ((keep2 5 (by decide)).trans common)
      ((keep2 6 (by decide)).trans size)
      ((keep2 7 (by decide)).trans ix)
      ((keep2 28 (by decide)).trans lim)
      val2
  · simp only [short,ite_true,ite_false]
    refine branch ha h _ (by decide) (by decide) (by decide) (decode20 u h.board)
      rfl rfl (24) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireBltu u s h.agree h.board 5 28 (28)
        (readyAligned ha h _ 48 rfl (by decide) (by decide))
      have eq : cpuStep s (br 5 28 (28) .BLTU) = {s with pc := pcAt e (24)} := by
        change (if decide ((s.reg 5).toNat < (s.reg 28).toNat) then {s with pc := s.pc + ((28) : BitVec 13).signExtend 64}
          else cpuAdvance s 4) = _
        rw [show s.reg 5 = _ from common,show s.reg 28 = _ from lim,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.common < 2^64),Nat.mod_eq_of_lt (by omega : a.start+8 < 2^64)]
        have dst : (24) = if (a.common) < (a.start+8) then 48 else 24 := by split <;> first | rfl | omega
        rw [congrArg (pcAt e) dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s (br 5 28 (28) .BLTU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u1 h1
    let s1 := {s with pc := pcAt e (24)}
    change Ready e (24) u1 s1 at h1
    exact fast he ha (by omega) h1 ix base

end Lantern.Proofs.RISCV64.DbDiffer
