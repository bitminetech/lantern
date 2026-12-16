import LanternProofs.RISCV64.AppLineIp4.Emit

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

theorem send (he : Entry m a) (ha : admitted e m a) (ii : i ≤ 4)
    (xs : List Byte) (tail : Trail) {u : SailMachine} {s : CPU} {n : Nat}
    (H : Core e a 76 i n u s) (len : xs.length ≤ 4) (valid : Valid xs) (ne : xs ≠ [])
    (pr : Progress m a s.mem n (xs ++ bs)) (val : s.reg 29 = addr (pack xs))
    (next : ∀ u s, Core e a (if i < 4 then 20 else 104) i (n+xs.length) u s →
      Progress m a s.mem (n+xs.length) bs → Play e m a u s tail) :
    Play e m a u s (sendLog e a n xs.length tail) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.length_cons,sendLog]
    have bd := bounds he
    have lo := pr.le
    have hu : a.used+n < 2^64 := by unfold total at *;omega
    have pos : Progress m a s.mem n (x::(xs++bs)) := pr
    by_cases room : a.used+n < 512
    · rw [ite_eq_left room]
      refine full H.pc (a.used+n) (hu) H.used H.limit 80 (by simp [show ¬512 ≤ a.used+n by omega]) _ ?_
      intro u1 s1 h1 m1 r1
      refine writeOne he ha ⟨h1,
        ((r1 10).trans H.ptr),
        ((r1 11).trans H.line),
        ((r1 6).trans H.ten),
        ((r1 7).trans H.used),
        ((r1 28).trans H.pos),
        ((r1 12).trans H.four),
        ((r1 13).trans H.limit)⟩ x xs len (pos.more room) (bs := xs++bs)
        (by rw [m1];exact pos) ((r1 29).trans val) _ ?_
      intro u2 s2 H2 packed done
      cases xs with
      | nil =>
        rw [show pack [] = 0 from rfl,ite_eq_right (by simp)] at H2
        rw [List.length_nil,sendLog]
        refine nextOctet H2.pc (i) (by omega) H2.pos H2.four (if i < 4 then 20 else 104) (rfl) _ ?_
        intro u3 s3 h3 m3 r3
        refine next u3 s3 ⟨h3,
          ((r3 10).trans H2.ptr),
          ((r3 11).trans H2.line),
          ((r3 6).trans H2.ten),
          ((r3 7).trans H2.used),
          ((r3 28).trans H2.pos),
          ((r3 12).trans H2.four),
          ((r3 13).trans H2.limit)⟩ ?_
        rw [m3]
        exact done
      | cons y ys =>
        have good : Valid (y::ys) := fun z hz => valid z (List.mem_cons_of_mem x hz)
        have nz : pack (y::ys) ≠ 0 := Nat.ne_of_gt (packPositive good (by simp))
        rw [ite_eq_left nz] at H2
        refine send he ha ii (y::ys) tail H2 (by simp at len ⊢;omega) good (by simp) done packed ?_
        intro v b hb pr'
        have add : n + (x::y::ys).length = n+1+(y::ys).length := by simp;omega
        rw [add] at next
        exact next v b hb pr'
    · rw [ite_eq_right room]
      refine full H.pc (a.used+n) (hu) H.used H.limit 104 (by simp [show 512 ≤ a.used+n by omega]) _ ?_
      intro u1 s1 h1 m1 r1
      refine publishSize he ha h1 ((r1 11).trans H.line) ((r1 7).trans H.used) (bs := x::(xs++bs)) (n := n) ?_ (.inr (by omega))
      rw [m1]
      exact pos
termination_by xs.length
decreasing_by subst_vars; simp

end Lantern.Proofs.RISCV64.AppLineIp4
