import LanternProofs.RISCV64.AppLineIp4.Publish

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

theorem round  (H : Core e a 44 i n u s) (v : Nat) (hv : v < 256)
    (acc : List Byte) (val : s.reg 5 = addr v) (packed : s.reg 29 = addr (pack acc))
    (original : Lantern.Reference.Memory) (same : s.mem = original) (tail : Trail)
    (next : ∀ u s, Core e a (if v/10 ≠ 0 then 44 else 76) i n u s →
      s.reg 5 = addr (v/10) → s.reg 29 = addr (pack (ascii v :: acc)) →
      s.mem = original → Play e m a u s tail) :
    Play e m a u s (quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: tail) := by
  refine applyStep H.pc (quotient 30) (by decide) (by decide) (by decide) (decode44 _ H.pc.board)
    (retireDiv _ _ H.pc.agree H.pc.board _ (by rw [H.ten];decide)) rfl 30 (addr (v/10)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s 4) 30 (addr ((s.reg 5).toNat / (s.reg 6).toNat)) = _
    rw [H.ten,val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v < 2^64)];rfl
  intro u1 s1 h1 m1 v1 r1
  refine applyStep h1 (mulInst) (by decide) (by decide) (by decide) (decode48 _ h1.board)
    (retireProduct _ _ h1.agree h1.board) rfl 31 (addr (v/10) * addr 10) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s1 4) 31 (mult_to_bits_half .Signed .Signed (s1.reg 30) (s1.reg 6) .Low) = _
    rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,show s1.reg 30 = _ from v1,show s1.reg 6 = _ from ((r1 6 (by decide)).trans H.ten)]
  intro u2 s2 h2 m2 v2 r2
  refine applyStep h2 (alu 31 5 31 .SUB) (by decide) (by decide) (by decide) (decode52 _ h2.board)
    (retireSub _ _ h2.agree h2.board _ _ _) rfl 31 (addr (v%10)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 31 (s2.reg 5 - s2.reg 31) = _
    rw [show s2.reg 5 = _ from ((r2 5 (by decide)).trans ((r1 5 (by decide)).trans val)),show s2.reg 31 = _ from v2,remainder]
  intro u3 s3 h3 m3 v3 r3
  refine applyStep h3 (addi 31 31 48) (by decide) (by decide) (by decide) (decode56 _ h3.board)
    (retireAddi _ _ h3.agree h3.board _ _ _) rfl 31 (addr (v%10+48)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s3 4) 31 (s3.reg 31 + addr 48) = _
    rw [show s3.reg 31 = _ from v3,← BitVec.ofNat_add]
  intro u4 s4 h4 m4 v4 r4
  refine applyStep h4 (shift 29 29 8 .SLLI) (by decide) (by decide) (by decide) (decode60 _ h4.board)
    (retireSll _ _ h4.agree h4.board _ _ _) rfl 29 (addr (pack acc) <<< 8) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s4 4) 29 (s4.reg 29 <<< 8) = _
    rw [show s4.reg 29 = _ from ((r4 29 (by decide)).trans ((r3 29 (by decide)).trans ((r2 29 (by decide)).trans ((r1 29 (by decide)).trans packed))))]
  intro u5 s5 h5 m5 v5 r5
  refine applyStep h5 (alu 29 29 31 .ADD) (by decide) (by decide) (by decide) (decode64 _ h5.board)
    (retireAdd _ _ h5.agree h5.board _ _ _) rfl 29 (addr (pack (ascii v :: acc))) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s5 4) 29 (s5.reg 29 + s5.reg 31) = _
    rw [show s5.reg 29 = _ from v5,show s5.reg 31 = _ from ((r5 31 (by decide)).trans v4),pushDigit]
  intro u6 s6 h6 m6 v6 r6
  refine applyStep h6 (addi 5 30 0) (by decide) (by decide) (by decide) (decode68 _ h6.board)
    (retireAddi _ _ h6.agree h6.board _ _ _) rfl 5 (addr (v/10)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s6 4) 5 (s6.reg 30 + 0#64) = _
    rw [show s6.reg 30 = _ from ((r6 30 (by decide)).trans ((r5 30 (by decide)).trans ((r4 30 (by decide)).trans ((r3 30 (by decide)).trans ((r2 30 (by decide)).trans v1))))),BitVec.add_zero]
  intro u7 s7 h7 m7 v7 r7
  refine moreDigits h7 (v/10) (by omega) v7  (if v/10 ≠ 0 then 44 else 76) (rfl) _ ?_
  intro u8 s8 h8 m8 r8
  exact next u8 s8 ⟨h8,
    ((r8 10).trans ((r7 10 (by decide)).trans ((r6 10 (by decide)).trans ((r5 10 (by decide)).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans H.ptr)))))))),
    ((r8 11).trans ((r7 11 (by decide)).trans ((r6 11 (by decide)).trans ((r5 11 (by decide)).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans H.line)))))))),
    ((r8 6).trans ((r7 6 (by decide)).trans ((r6 6 (by decide)).trans ((r5 6 (by decide)).trans ((r4 6 (by decide)).trans ((r3 6 (by decide)).trans ((r2 6 (by decide)).trans ((r1 6 (by decide)).trans H.ten)))))))),
    ((r8 7).trans ((r7 7 (by decide)).trans ((r6 7 (by decide)).trans ((r5 7 (by decide)).trans ((r4 7 (by decide)).trans ((r3 7 (by decide)).trans ((r2 7 (by decide)).trans ((r1 7 (by decide)).trans H.used)))))))),
    ((r8 28).trans ((r7 28 (by decide)).trans ((r6 28 (by decide)).trans ((r5 28 (by decide)).trans ((r4 28 (by decide)).trans ((r3 28 (by decide)).trans ((r2 28 (by decide)).trans ((r1 28 (by decide)).trans H.pos)))))))),
    ((r8 12).trans ((r7 12 (by decide)).trans ((r6 12 (by decide)).trans ((r5 12 (by decide)).trans ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.four)))))))),
    ((r8 13).trans ((r7 13 (by decide)).trans ((r6 13 (by decide)).trans ((r5 13 (by decide)).trans ((r4 13 (by decide)).trans ((r3 13 (by decide)).trans ((r2 13 (by decide)).trans ((r1 13 (by decide)).trans H.limit))))))))⟩ ((r8 5).trans v7) ((r8 29).trans ((r7 29 (by decide)).trans v6)) ((m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem))))))))).trans same)


theorem divideAll  {u : SailMachine} {s : CPU} (H : Core e a 44 i n u s) (v : Nat) (hv : v < 256)
    (acc : List Byte) (val : s.reg 5 = addr v) (packed : s.reg 29 = addr (pack acc))
    (tail : Trail)
    (next : ∀ w b, Core e a 76 i n w b →
      b.reg 29 = addr (pack (digits v ++ acc)) → b.mem = s.mem →
      Play e m a w b tail) :
    Play e m a u s (divLog e (digits v).length tail) := by
  have len := congrArg List.length (digitsDiv v)
  rw [List.length_append,List.length_singleton] at len
  rw [len,divLog]
  refine round H v hv acc val packed s.mem rfl _ ?_
  intro w b hb quo bytes same
  by_cases eq : v/10 = 0
  · rw [ite_eq_right (fun h => h eq)] at hb
    rw [ite_eq_left eq]
    apply next _ _ hb _ same
    rw [digitsDiv,ite_eq_left eq];exact bytes
  · rw [ite_eq_left eq] at hb
    rw [ite_eq_right eq]
    refine divideAll hb (v/10) (by omega) (ascii v :: acc) quo bytes tail ?_
    intro w2 c hc digitsOut mem
    apply next _ _ hc _ (mem.trans same)
    rw [digitsDiv v,ite_eq_right eq,List.append_assoc]
    exact digitsOut
termination_by v
decreasing_by omega

end Lantern.Proofs.RISCV64.AppLineIp4
