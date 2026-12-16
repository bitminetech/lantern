import LanternProofs.RISCV64.DbDiffer.Fast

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

def mergeLog (e : Env) (a : Args) (i : Nat) (log : List Event) :=
  quiet e 76 :: quiet e 80 :: quiet e 84 ::
  (if i+1 < a.size then quiet e 88 :: log else log)

theorem merge (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i < a.stop) (v : BitVec 64)
    (h : Ready e 76 u s)
    (state : s.reg 11 = addr a.state)
    (base : s.reg 10 = addr a.base)
    (common : s.reg 5 = addr a.common)
    (size : s.reg 6 = addr a.size)
    (ix : s.reg 7 = addr (i))
    (lim : s.reg 28 = addr (a.start+8))
    (acc : s.reg 29 = v) (byte : s.reg 30 = delta m a i)
    (log : List Event)
    (next : ∀ w t, Ready e (if i+1 < a.stop then 52 else 92) w t →
      t.reg 11 = addr a.state →
      t.reg 10 = addr a.base →
      t.reg 5 = addr a.common →
      t.reg 6 = addr a.size →
      t.reg 7 = addr (i+1) →
      t.reg 28 = addr (a.start+8) →
      t.reg 29 = v ||| delta m a i →
      Runs e m a w t (ref m a) log) :
    Runs e m a u s (ref m a) (mergeLog e a i log) := by
  have bounds := he.bounds
  have stop : a.stop = min a.size (a.start+8) := rfl
  refine putStep ha h _ (by decide) (by decide) (by decide) (decode76 u h.board)
    rfl 29 (by decide) (v ||| delta m a i) [] ?_ _ ?_
  · have hv : s.reg 29 ||| s.reg 30 = v ||| delta m a i := by rw [acc,byte]
    obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h.agree h.board 4 (alu 29 29 30 .OR) 29 _
      (exec_RTYPE _ s (h.agree.regs.next _) 30 29 29 .OR)
    rw [← hv]
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u1 s1 h1 _ val1 keep1
  refine putStep ha h1 _ (by decide) (by decide) (by decide) (decode80 u1 h1.board)
    rfl 7 (by decide) (addr (i+1)) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u1 s1 h1.agree h1.board 7 7 1
    have eq : cpuStep s1 (addi 7 7 1) = cpuPut (cpuAdvance s1 4) 7 (addr (i+1)) := by
      change cpuPut _ 7 (s1.reg 7 + _) = _
      rw [show s1.reg 7 = _ from ((keep1 7 (by decide)).trans ix)]
      exact congrArg (cpuPut _ 7) (BitVec.ofNat_add ..).symm
    change StateAgrees e.canRead w (cpuStep s1 (addi 7 7 1)) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq,rfl⟩
  intro u2 s2 h2 _ val2 keep2
  by_cases more : i+1 < a.size
  · rw [ite_eq_left more]
    refine branch ha h2 _ (by decide) (by decide) (by decide) (decode84 u2 h2.board)
      rfl rfl (88) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := AppendPendingDeposit.retireBgeu u2 s2 h2.agree h2.board 7 6 (8)
        (by decide) (h2.even ha (by decide) (by decide))
      have eq : cpuStep s2 (br 7 6 (8) .BGEU) = {s2 with pc := pcAt e (88)} := by
        change (if decide ((s2.reg 6).toNat ≤ (s2.reg 7).toNat) then {s2 with pc := s2.pc + ((8) : BitVec 13).signExtend 64}
          else cpuAdvance s2 4) = _
        rw [show s2.reg 7 = _ from val2,show s2.reg 6 = _ from ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans size)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.size < 2^64)]
        have dst : (88) = if (a.size) ≤ (i+1) then 92 else 88 := by split <;> first | rfl | omega
        rw [dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h2.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s2 (br 7 6 (8) .BGEU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u3 h3
    let s3 := {s2 with pc := pcAt e (88)}
    change Ready e (88) u3 s3 at h3
    have dest : (if i+1 < a.stop then 52 else 92) = (if i+1 < a.start+8 then 52 else 92) := by split <;> split <;> omega
    rw [dest] at next
    refine branch ha h3 _ (by decide) (by decide) (by decide) (decode88 u3 h3.board)
      rfl rfl (if i+1 < a.start+8 then 52 else 92) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireBltu u3 s3 h3.agree h3.board 7 28 (-36)
        (readyAligned ha h3 _ 52 rfl (by decide) (by decide))
      have eq : cpuStep s3 (br 7 28 (-36) .BLTU) = {s3 with pc := pcAt e (if i+1 < a.start+8 then 52 else 92)} := by
        change (if decide ((s3.reg 7).toNat < (s3.reg 28).toNat) then {s3 with pc := s3.pc + ((-36) : BitVec 13).signExtend 64}
          else cpuAdvance s3 4) = _
        rw [show s3.reg 7 = _ from val2,show s3.reg 28 = _ from ((keep2 28 (by decide)).trans ((keep1 28 (by decide)).trans lim)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.start+8 < 2^64)]
        have dst : (if i+1 < a.start+8 then 52 else 92) = if (i+1) < (a.start+8) then 52 else 92 := by split <;> first | rfl | omega
        rw [dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h3.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s3 (br 7 28 (-36) .BLTU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u4 h4
    let s4 := {s3 with pc := pcAt e (if i+1 < a.start+8 then 52 else 92)}
    change Ready e (if i+1 < a.start+8 then 52 else 92) u4 s4 at h4
    exact next  _  _ h4
      ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans state))
      ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base))
      ((keep2 5 (by decide)).trans ((keep1 5 (by decide)).trans common))
      ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans size))
      val2
      ((keep2 28 (by decide)).trans ((keep1 28 (by decide)).trans lim))
      ((keep2 29 (by decide)).trans val1)
  · rw [ite_eq_right more]
    refine branch ha h2 _ (by decide) (by decide) (by decide) (decode84 u2 h2.board)
      rfl rfl (92) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := AppendPendingDeposit.retireBgeu u2 s2 h2.agree h2.board 7 6 (8)
        (by decide) (h2.even ha (by decide) (by decide))
      have eq : cpuStep s2 (br 7 6 (8) .BGEU) = {s2 with pc := pcAt e (92)} := by
        change (if decide ((s2.reg 6).toNat ≤ (s2.reg 7).toNat) then {s2 with pc := s2.pc + ((8) : BitVec 13).signExtend 64}
          else cpuAdvance s2 4) = _
        rw [show s2.reg 7 = _ from val2,show s2.reg 6 = _ from ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans size)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.size < 2^64)]
        have dst : (92) = if (a.size) ≤ (i+1) then 92 else 88 := by split <;> first | rfl | omega
        rw [dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h2.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s2 (br 7 6 (8) .BGEU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u3 h3
    let s3 := {s2 with pc := pcAt e (92)}
    change Ready e (92) u3 s3 at h3
    rw [ite_eq_right (by omega : ¬i+1 < a.stop)] at next
    exact next  _  _ h3
      ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans state))
      ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base))
      ((keep2 5 (by decide)).trans ((keep1 5 (by decide)).trans common))
      ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans size))
      val2
      ((keep2 28 (by decide)).trans ((keep1 28 (by decide)).trans lim))
      ((keep2 29 (by decide)).trans val1)

end Lantern.Proofs.RISCV64.DbDiffer
