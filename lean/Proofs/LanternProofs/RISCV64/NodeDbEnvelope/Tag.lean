import LanternProofs.RISCV64.NodeDbEnvelope.Ops

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeDbEnvelope

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}


theorem minusNat (x y : Nat) (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq := congrArg addr (Nat.sub_add_cancel h)
  unfold addr at eq
  rw [BitVec.ofNat_add] at eq
  exact (congrArg (fun z => z - addr y) eq.symm).trans (BitVec.add_sub_cancel _ _)

def finishLog (e : Env) (a : Args) := [writeLog e 84 a.out,quiet e 88,quiet e 92]

theorem closeResult (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 84 u s) (orig : s.mem = m) (dst : s.reg 12 = addr a.out)
    (val : s.reg 5 = addr (ref m a)) : Runs e m a u s (finishLog e a) := by
  obtain ⟨v,f,H,w⟩ := write ha h (by decide) (by decide) 5 12 0 a.out (ref m a)
    (by rw [dst];exact BitVec.add_zero _) val he.outFits he.outAligned ha.2.2.2.2 (refBound m a)
    (fun _ hw => hw) (by decide) (decode84 _ h.board)
  exact f.pre (finish ha H ⟨⟨rfl,w.holds⟩,fun p hp => (w.frame p hp).trans (congrFun orig p)⟩
    (by decide) (by decide) (by decide) (by decide) (decode88 _ H.board) decode92)

def tagLog (e : Env) (a : Args) :=
  quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: finishLog e a

theorem encode (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 56 u s) (orig : s.mem = m) (dst : s.reg 12 = addr a.out)
    (queryVal : s.reg 6 = addr a.slot) (wordVal : s.reg 5 = addr a.value)
    (live : a.live) (nz : a.value ≠ 0) :
    Runs e m a u s (tagLog e a) := by
  refine applyStep h (addi 5 5 (-1)) (by decide) (by decide) (by decide) (decode56 _ h.board)
    (retireAddi _ _ h.agree h.board _ _ _) rfl 5 (addr (a.value-1)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s 4) 5 (s.reg 5 + -1) = _
    rw [← BitVec.sub_eq_add_neg,show s.reg 5 = _ from wordVal]
    exact congrArg (cpuPut (cpuAdvance s 4) 5) (minusNat _ 1 (by omega))
  intro u1 s1 h1 mem1 val1 keep1
  refine applyStep h1 (shift 6 6 13 .SRLI) (by decide) (by decide) (by decide) (decode60 _ h1.board)
    (retireSrl _ _ h1.agree h1.board _ _ _) rfl 6 (addr a.slot >>> 13) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s1 4) 6 (s1.reg 6 >>> 13) = _;rw [show s1.reg 6 = _ from ((keep1 6 (by decide)).trans queryVal)]
  intro u2 s2 h2 mem2 val2 keep2
  refine applyStep h2 (shift 6 6 44 .SLLI) (by decide) (by decide) (by decide) (decode64 _ h2.board)
    (retireSll _ _ h2.agree h2.board _ _ _) rfl 6 ((addr a.slot >>> 13) <<< 44) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 6 (s2.reg 6 <<< 44) = _;rw [show s2.reg 6 = _ from val2]
  intro u3 s3 h3 mem3 val3 keep3
  refine applyStep h3 (alu 5 5 6 .OR) (by decide) (by decide) (by decide) (decode68 _ h3.board)
    (retireGpr h3.agree h3.board 4 _ 5 _ (exec_RTYPE _ s3 (h3.agree.regs.next _) 6 5 5 .OR)) rfl 5 (addr (a.value-1) ||| ((addr a.slot >>> 13) <<< 44)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s3 4) 5 (s3.reg 5 ||| s3.reg 6) = _;rw [show s3.reg 5 = _ from ((keep3 5 (by decide)).trans ((keep2 5 (by decide)).trans val1)),show s3.reg 6 = _ from val3]
  intro u4 s4 h4 mem4 val4 keep4
  refine applyStep h4 (addi 7 0 1) (by decide) (by decide) (by decide) (decode72 _ h4.board)
    (retireAddi _ _ h4.agree h4.board _ _ _) rfl 7 (1) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u5 s5 h5 mem5 val5 keep5
  refine applyStep h5 (shift 7 7 63 .SLLI) (by decide) (by decide) (by decide) (decode76 _ h5.board)
    (retireSll _ _ h5.agree h5.board _ _ _) rfl 7 (((1 : BitVec 64) <<< 63)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s5 4) 7 (s5.reg 7 <<< 63) = _;rw [show s5.reg 7 = _ from val5]
  intro u6 s6 h6 mem6 val6 keep6
  refine applyStep h6 (alu 5 5 7 .OR) (by decide) (by decide) (by decide) (decode80 _ h6.board)
    (retireGpr h6.agree h6.board 4 _ 5 _ (exec_RTYPE _ s6 (h6.agree.regs.next _) 7 5 5 .OR)) rfl 5 (addr (a.value-1) ||| ((addr a.slot >>> 13) <<< 44) ||| ((1 : BitVec 64) <<< 63)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s6 4) 5 (s6.reg 5 ||| s6.reg 7) = _;rw [show s6.reg 5 = _ from ((keep6 5 (by decide)).trans ((keep5 5 (by decide)).trans val4)),show s6.reg 7 = _ from val6]
  intro u7 s7 h7 mem7 val7 keep7
  refine closeResult he ha h7 (mem7.trans (mem6.trans (mem5.trans (mem4.trans (mem3.trans (mem2.trans (mem1.trans (orig)))))))) ((keep7 12 (by decide)).trans ((keep6 12 (by decide)).trans ((keep5 12 (by decide)).trans ((keep4 12 (by decide)).trans ((keep3 12 (by decide)).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans dst))))))) (val7.trans ?_)
  rw [reference he,ite_eq_right (Nat.not_lt.mpr live.1),ite_eq_right (Nat.not_le.mpr live.2),recordId,ite_eq_right nz]
  unfold addr;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] <;> rfl

end Lantern.Proofs.RISCV64.NodeDbEnvelope
