import LanternProofs.RISCV64.DbDiffer.Merge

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

def roundLog (e : Env) (a : Args) (i : Nat) (log : List Event) :=
  quiet e 52 :: byteLog e 56 (a.state + i) :: quiet e 60 ::
  (if i < a.common then quiet e 64 :: byteLog e 68 (a.base + i) :: quiet e 72 :: (mergeLog e a i log) else (mergeLog e a i log))

theorem round (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i < a.stop) (v : BitVec 64)
    (h : Ready e 52 u s)
    (state : s.reg 11 = addr a.state)
    (base : s.reg 10 = addr a.base)
    (common : s.reg 5 = addr a.common)
    (size : s.reg 6 = addr a.size)
    (ix : s.reg 7 = addr (i))
    (lim : s.reg 28 = addr (a.start+8))
    (acc : s.reg 29 = v)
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
    Runs e m a u s (ref m a) (roundLog e a i log) := by
  have bounds := he.bounds
  refine putStep ha h _ (by decide) (by decide) (by decide) (decode52 u h.board)
    rfl 30 (by decide) (addr (a.state + i)) [] ?_ _ ?_
  · have hv : s.reg 11 + s.reg 7 = addr (a.state + i) := by rw [show s.reg 11 = _ from state,show s.reg 7 = _ from ix,← BitVec.ofNat_add]
    obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h.agree h.board 4 (alu 30 11 7 .ADD) 30 _
      (exec_RTYPE _ s (h.agree.regs.next _) 7 11 30 .ADD)
    rw [← hv]
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u1 s1 h1 _ val1 keep1
  refine putStep ha h1 _ (by decide) (by decide) (by decide) (decode56 u1 h1.board)
    rfl 30 (by decide) ((m (addr (a.state + i))).zeroExtend 64) [⟨false,addr (a.state + i),1⟩] ?_ _ ?_
  · exact loadByte h1 ha 30 30 _ val1 (.inl (.inr (byteWithin he.stateFit (by omega))))
  intro u2 s2 h2 _ val2 keep2
  by_cases inBase : i < a.common
  · simp only [inBase,ite_true,ite_false,dite_true,dite_false]
    refine branch ha h2 _ (by decide) (by decide) (by decide) (decode60 u2 h2.board)
      rfl rfl (64) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := AppendPendingDeposit.retireBgeu u2 s2 h2.agree h2.board 7 5 (16)
        (by decide) (h2.even ha (by decide) (by decide))
      have eq : cpuStep s2 (br 7 5 (16) .BGEU) = {s2 with pc := pcAt e (64)} := by
        change (if decide ((s2.reg 5).toNat ≤ (s2.reg 7).toNat) then {s2 with pc := s2.pc + ((16) : BitVec 13).signExtend 64}
          else cpuAdvance s2 4) = _
        rw [show s2.reg 7 = _ from ((keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans ix)),show s2.reg 5 = _ from ((keep2 5 (by decide)).trans ((keep1 5 (by decide)).trans common)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : a.common < 2^64)]
        have dst : (64) = if (a.common) ≤ (i) then 76 else 64 := by split <;> first | rfl | omega
        rw [congrArg (pcAt e) dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h2.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s2 (br 7 5 (16) .BGEU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u3 h3
    let s3 := {s2 with pc := pcAt e (64)}
    change Ready e (64) u3 s3 at h3
    refine putStep ha h3 _ (by decide) (by decide) (by decide) (decode64 u3 h3.board)
      rfl 31 (by decide) (addr (a.base + i)) [] ?_ _ ?_
    · have hv : s3.reg 10 + s3.reg 7 = addr (a.base + i) := by rw [show s3.reg 10 = _ from ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base)),show s3.reg 7 = _ from ((keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans ix)),← BitVec.ofNat_add]
      obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h3.agree h3.board 4 (alu 31 10 7 .ADD) 31 _
        (exec_RTYPE _ s3 (h3.agree.regs.next _) 7 10 31 .ADD)
      rw [← hv]
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u4 s4 h4 _ val4 keep4
    refine putStep ha h4 _ (by decide) (by decide) (by decide) (decode68 u4 h4.board)
      rfl 31 (by decide) ((m (addr (a.base + i))).zeroExtend 64) [⟨false,addr (a.base + i),1⟩] ?_ _ ?_
    · exact loadByte h4 ha 31 31 _ val4 (.inl (.inl (byteWithin he.baseFit (by omega))))
    intro u5 s5 h5 _ val5 keep5
    refine putStep ha h5 _ (by decide) (by decide) (by decide) (decode72 u5 h5.board)
      rfl 30 (by decide) (delta m a i) [] ?_ _ ?_
    · have hv : s5.reg 30 ^^^ s5.reg 31 = delta m a i := by rw [show s5.reg 30 = _ from ((keep5 30 (by decide)).trans ((keep4 30 (by decide)).trans val2)),show s5.reg 31 = _ from val5,delta,ite_eq_left inBase]
      obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h5.agree h5.board 4 (alu 30 30 31 .XOR) 30 _
        (exec_RTYPE _ s5 (h5.agree.regs.next _) 31 30 30 .XOR)
      rw [← hv]
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u6 s6 h6 _ val6 keep6
    exact merge he ha i hi v h6
      ((keep6 11 (by decide)).trans ((keep5 11 (by decide)).trans ((keep4 11 (by decide)).trans ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans state)))))
      ((keep6 10 (by decide)).trans ((keep5 10 (by decide)).trans ((keep4 10 (by decide)).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base)))))
      ((keep6 5 (by decide)).trans ((keep5 5 (by decide)).trans ((keep4 5 (by decide)).trans ((keep2 5 (by decide)).trans ((keep1 5 (by decide)).trans common)))))
      ((keep6 6 (by decide)).trans ((keep5 6 (by decide)).trans ((keep4 6 (by decide)).trans ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans size)))))
      ((keep6 7 (by decide)).trans ((keep5 7 (by decide)).trans ((keep4 7 (by decide)).trans ((keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans ix)))))
      ((keep6 28 (by decide)).trans ((keep5 28 (by decide)).trans ((keep4 28 (by decide)).trans ((keep2 28 (by decide)).trans ((keep1 28 (by decide)).trans lim)))))
      ((keep6 29 (by decide)).trans ((keep5 29 (by decide)).trans ((keep4 29 (by decide)).trans ((keep2 29 (by decide)).trans ((keep1 29 (by decide)).trans acc)))))
      val6 log next
  · simp only [inBase,ite_true,ite_false,dite_true,dite_false]
    refine branch ha h2 _ (by decide) (by decide) (by decide) (decode60 u2 h2.board)
      rfl rfl (76) ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := AppendPendingDeposit.retireBgeu u2 s2 h2.agree h2.board 7 5 (16)
        (by decide) (h2.even ha (by decide) (by decide))
      have eq : cpuStep s2 (br 7 5 (16) .BGEU) = {s2 with pc := pcAt e (76)} := by
        change (if decide ((s2.reg 5).toNat ≤ (s2.reg 7).toNat) then {s2 with pc := s2.pc + ((16) : BitVec 13).signExtend 64}
          else cpuAdvance s2 4) = _
        rw [show s2.reg 7 = _ from ((keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans ix)),show s2.reg 5 = _ from ((keep2 5 (by decide)).trans ((keep1 5 (by decide)).trans common)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : a.common < 2^64)]
        have dst : (76) = if (a.common) ≤ (i) then 76 else 64 := by split <;> first | rfl | omega
        rw [congrArg (pcAt e) dst]
        simp only [decide_eq_true_eq]
        split <;> unfold pcAt <;> simp only [cpuAdvance,h2.pc,pcAt,BitVec.add_assoc] <;> rfl
      change StateAgrees e.canRead w (cpuStep s2 (br 7 5 (16) .BGEU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro u3 h3
    let s3 := {s2 with pc := pcAt e (76)}
    change Ready e (76) u3 s3 at h3
    have padded : s3.reg 30 = delta m a i := by
      rw [show s3.reg 30 = _ from val2,delta,ite_eq_right inBase]
      exact BitVec.xor_zero.symm
    exact merge he ha i hi v h3
      ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans state))
      ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base))
      ((keep2 5 (by decide)).trans ((keep1 5 (by decide)).trans common))
      ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans size))
      ((keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans ix))
      ((keep2 28 (by decide)).trans ((keep1 28 (by decide)).trans lim))
      ((keep2 29 (by decide)).trans ((keep1 29 (by decide)).trans acc))
      padded log next

end Lantern.Proofs.RISCV64.DbDiffer
