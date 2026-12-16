import LanternProofs.RISCV64.AppLineIp4.ByteStore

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

theorem writeOne (he : Entry m a) (ha : admitted e m a) (H : Core e a 80 i n u s)
    (x : Byte) (xs : List Byte) (len : (x::xs).length ≤ 4)
    (hi : n < count a) (pr : Progress m a s.mem n (x::bs))
    (val : s.reg 29 = addr (pack (x::xs))) (tail : Trail)
    (next : ∀ u s, Core e a (if pack xs ≠ 0 then 76 else 100) i (n+1) u s → s.reg 29 = addr (pack xs) →
      Progress m a s.mem (n+1) bs → Play e m a u s tail) :
    Play e m a u s (quiet e 80 :: ⟨pcAt e 84,e.cpu.reg 2,[⟨true,addr (dst a+n),1⟩],none⟩ :: quiet e 88 :: quiet e 92 :: quiet e 96 :: tail) := by
  refine applyStep H.pc (alu 30 11 7 .ADD) (by decide) (by decide) (by decide) (decode80 _ H.pc.board)
    (retireAdd _ _ H.pc.agree H.pc.board _ _ _) rfl 30 (addr (a.line+(a.used+n))) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s 4) 30 (s.reg 11 + s.reg 7) = _
    rw [H.line,H.used,← BitVec.ofNat_add]
  intro u1 s1 h1 m1 v1 r1
  refine storeByte he ha h1 x xs hi (by rw [m1];exact pr) ?_ ((r1 29 (by decide)).trans val) _ ?_
  · rw [v1,show (8 : BitVec 12).signExtend 64 = addr 8 from rfl,← BitVec.ofNat_add,show a.line+(a.used+n)+8 = dst a+n by unfold dst;omega]
  intro u2 s2 h2 r2 done
  refine applyStep h2 (addi 7 7 1) (by decide) (by decide) (by decide) (decode88 _ h2.board)
    (retireAddi _ _ h2.agree h2.board _ _ _) rfl 7 (addr (a.used+n+1)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 7 (s2.reg 7 + addr 1) = _
    rw [show s2.reg 7 = _ from ((r2 7).trans ((r1 7 (by decide)).trans H.used)),← BitVec.ofNat_add]
  intro u3 s3 h3 m3 v3 r3
  refine applyStep h3 (shift 29 29 8 .SRLI) (by decide) (by decide) (by decide) (decode92 _ h3.board)
    (retireSrl _ _ h3.agree h3.board _ _ _) rfl 29 (addr (pack xs)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s3 4) 29 (s3.reg 29 >>> 8) = _
    rw [show s3.reg 29 = _ from ((r3 29 (by decide)).trans ((r2 29).trans ((r1 29 (by decide)).trans val))),shiftPack _ len]
  intro u4 s4 h4 m4 v4 r4
  refine moreBytes h4 (pack xs) (packSmall (by simp at len;omega)) v4  (if pack xs ≠ 0 then 76 else 100) (rfl) _ ?_
  intro u5 s5 h5 m5 r5
  refine next u5 s5 ⟨h5,
    ((r5 10).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10).trans ((r1 10 (by decide)).trans H.ptr))))),
    ((r5 11).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11).trans ((r1 11 (by decide)).trans H.line))))),
    ((r5 6).trans ((r4 6 (by decide)).trans ((r3 6 (by decide)).trans ((r2 6).trans ((r1 6 (by decide)).trans H.ten))))),
    ((r5 7).trans ((r4 7 (by decide)).trans v3)),
    ((r5 28).trans ((r4 28 (by decide)).trans ((r3 28 (by decide)).trans ((r2 28).trans ((r1 28 (by decide)).trans H.pos))))),
    ((r5 12).trans ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12).trans ((r1 12 (by decide)).trans H.four))))),
    ((r5 13).trans ((r4 13 (by decide)).trans ((r3 13 (by decide)).trans ((r2 13).trans ((r1 13 (by decide)).trans H.limit)))))⟩ ((r5 29).trans v4) ?_
  rw [(m5.trans (m4.trans (m3.trans (Eq.refl s2.mem))))]
  exact done

end Lantern.Proofs.RISCV64.AppLineIp4
