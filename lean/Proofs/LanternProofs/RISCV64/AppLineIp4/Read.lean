import LanternProofs.RISCV64.AppLineIp4.Send

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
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

theorem widenByte (x : Byte) : x.zeroExtend 64 = addr x.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

theorem readPart (he : Entry m a) (ha : admitted e m a) (lt : i < 4) (H : Core e a 20 i n u s)
    (pr : Progress m a s.mem n bs) (tail : Trail)
    (next : ∀ u s, Core e a 44 (i+1) n u s → s.reg 5 = addr a.ip[i]!.toNat →
      s.reg 29 = addr (pack (sep i)) →
      Progress m a s.mem n bs → Play e m a u s tail) :
    Play e m a u s (beginLog e a i tail) := by
  unfold beginLog
  have read : Readable a (addr (a.value + i)) :=
    .inl (inRange he.valueFit (by omega))
  refine applyStep H.pc (alu 29 10 28 .ADD) (by decide) (by decide) (by decide) (decode20 _ H.pc.board)
    (retireAdd _ _ H.pc.agree H.pc.board _ _ _) rfl 29 (addr (a.value + i)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s 4) 29 (s.reg 10 + s.reg 28) = _
    rw [H.ptr,H.pos,← BitVec.ofNat_add]
  intro u1 s1 h1 m1 v1 r1
  obtain ⟨w,rt,bd,ag,sys,cpu,obs⟩ := loadByte h1 ha 5 29 (a.value + i) v1 read
  have load : Retired e.canRead u1 s1 4 (octet 5 29) := ⟨w,rt,bd,by rw [cpu];exact ag,sys⟩
  refine applyStep h1 (octet 5 29) (by decide) (by decide) (by decide) (decode24 _ h1.board)
    (load) rfl 5 (addr a.ip[i]!.toNat) (by decide) ?_ [⟨false,addr (a.value + i),1⟩] obs _ ?_
  · rw [cpu,m1,pr.readOctet he lt,widenByte]
  intro u2 s2 h2 m2 v2 r2
  refine applyStep h2 (addi 28 28 1) (by decide) (by decide) (by decide) (decode28 _ h2.board)
    (retireAddi _ _ h2.agree h2.board _ _ _) rfl 28 (addr (i+1)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 28 (s2.reg 28 + addr 1) = _
    rw [show s2.reg 28 = _ from ((r2 28 (by decide)).trans ((r1 28 (by decide)).trans H.pos)),← BitVec.ofNat_add]
  intro u3 s3 h3 m3 v3 r3
  refine applyStep h3 (addi 29 0 0) (by decide) (by decide) (by decide) (decode32 _ h3.board)
    (retireAddi _ _ h3.agree h3.board _ _ _) rfl 29 (addr 0) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u4 s4 h4 m4 v4 r4
  by_cases last : i+1 = 4
  · rw [ite_eq_left last]
    refine finalOctet h4 (i+1) (by omega) ((r4 28 (by decide)).trans v3) ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.four)))) 44 (by simp [last]) _ ?_
    intro u5 s5 h5 m5 r5
    refine next u5 s5 ⟨h5,
      ((r5 10).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans H.ptr))))),
      ((r5 11).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans H.line))))),
      ((r5 6).trans ((r4 6 (by decide)).trans ((r3 6 (by decide)).trans ((r2 6 (by decide)).trans ((r1 6 (by decide)).trans H.ten))))),
      ((r5 7).trans ((r4 7 (by decide)).trans ((r3 7 (by decide)).trans ((r2 7 (by decide)).trans ((r1 7 (by decide)).trans H.used))))),
      ((r5 28).trans ((r4 28 (by decide)).trans v3)),
      ((r5 12).trans ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.four))))),
      ((r5 13).trans ((r4 13 (by decide)).trans ((r3 13 (by decide)).trans ((r2 13 (by decide)).trans ((r1 13 (by decide)).trans H.limit)))))⟩ ((r5 5).trans ((r4 5 (by decide)).trans ((r3 5 (by decide)).trans v2))) ?_ ?_
    · rw [sep,ite_eq_left last];exact ((r5 29).trans v4)
    · rw [(m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem))))))];exact pr
  · rw [ite_eq_right last]
    refine finalOctet h4 (i+1) (by omega) ((r4 28 (by decide)).trans v3) ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.four)))) 40 (by simp [last]) _ ?_
    intro u5 s5 h5 m5 r5
    refine applyStep h5 (addi 29 0 46) (by decide) (by decide) (by decide) (decode40 _ h5.board)
      (retireAddi _ _ h5.agree h5.board _ _ _) rfl 29 (addr 46) (by decide) ?_ [] rfl _ ?_
    · rfl
    intro u6 s6 h6 m6 v6 r6
    refine next u6 s6 ⟨h6,
      ((r6 10 (by decide)).trans ((r5 10).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans H.ptr)))))),
      ((r6 11 (by decide)).trans ((r5 11).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans H.line)))))),
      ((r6 6 (by decide)).trans ((r5 6).trans ((r4 6 (by decide)).trans ((r3 6 (by decide)).trans ((r2 6 (by decide)).trans ((r1 6 (by decide)).trans H.ten)))))),
      ((r6 7 (by decide)).trans ((r5 7).trans ((r4 7 (by decide)).trans ((r3 7 (by decide)).trans ((r2 7 (by decide)).trans ((r1 7 (by decide)).trans H.used)))))),
      ((r6 28 (by decide)).trans ((r5 28).trans ((r4 28 (by decide)).trans v3))),
      ((r6 12 (by decide)).trans ((r5 12).trans ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.four)))))),
      ((r6 13 (by decide)).trans ((r5 13).trans ((r4 13 (by decide)).trans ((r3 13 (by decide)).trans ((r2 13 (by decide)).trans ((r1 13 (by decide)).trans H.limit))))))⟩ ((r6 5 (by decide)).trans ((r5 5).trans ((r4 5 (by decide)).trans ((r3 5 (by decide)).trans v2)))) ?_ ?_
    · rw [sep,ite_eq_right last];exact v6
    · rw [(m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))))))];exact pr

end Lantern.Proofs.RISCV64.AppLineIp4
