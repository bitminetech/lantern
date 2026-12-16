import LanternProofs.ARM64.AppLineIp4.Emit

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

theorem send (he : Entry m a) (ha : admitted e m a) (ii : i ≤ 4)
    (xs : List Byte) (tail : Trail) {s : State} {n : Nat}
    (H : Core e a 17 i n s) (len : xs.length ≤ 4) (valid : Valid xs) (ne : xs ≠ [])
    (pr : Progress m a s.mem.read8 n (xs ++ bs)) (val : get s 13 = addr (pack xs))
    (next : ∀ s, Core e a (if i < 4 then 3 else 26) i (n+xs.length) s →
      Progress m a s.mem.read8 (n+xs.length) bs → Play e m a s tail) :
    Play e m a s (sendLog e a n xs.length tail) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.length_cons,sendLog]
    have bd := bounds he
    have lo := pr.le
    have hu : a.used+n < 2^64 := by unfold total at *;omega
    have pos : Progress m a s.mem.read8 n (x::(xs++bs)) := pr
    by_cases room : a.used+n < 512
    · rw [ite_eq_left room]
      refine full ha H.pc (a.used+n) (hu) H.used  19 (by simp [show ¬512 ≤ a.used+n by omega]) _ ?_
      intro s1 h1 m1 r1
      refine writeOne he ha ⟨h1,
        ((r1 0).trans H.ptr),
        ((r1 1).trans H.line),
        ((r1 10).trans H.ten),
        ((r1 11).trans H.used),
        ((r1 12).trans H.pos)⟩ x xs len (pos.more room) (bs := xs++bs)
        (by rw [m1];exact pos) ((r1 13).trans val) _ ?_
      intro s2 H2 packed done
      cases xs with
      | nil =>
        rw [show pack [] = 0 from rfl,ite_eq_right (by simp)] at H2
        rw [List.length_nil,sendLog]
        refine nextOctet ha H2.pc (i) (by omega) H2.pos  (if i < 4 then 3 else 26) (rfl) _ ?_
        intro s3 h3 m3 r3
        refine next s3 ⟨h3,
          ((r3 0).trans H2.ptr),
          ((r3 1).trans H2.line),
          ((r3 10).trans H2.ten),
          ((r3 11).trans H2.used),
          ((r3 12).trans H2.pos)⟩ ?_
        rw [m3]
        exact done
      | cons y ys =>
        have good : Valid (y::ys) := fun z hz => valid z (List.mem_cons_of_mem x hz)
        have nz : pack (y::ys) ≠ 0 := Nat.ne_of_gt (packPositive good (by simp))
        rw [ite_eq_left nz] at H2
        refine send he ha ii (y::ys) tail H2 (by simp at len ⊢;omega) good (by simp) done packed ?_
        intro b hb pr'
        have add : n + (x::y::ys).length = n+1+(y::ys).length := by simp;omega
        rw [add] at next
        exact next b hb pr'
    · rw [ite_eq_right room]
      refine full ha H.pc (a.used+n) (hu) H.used  26 (by simp [show 512 ≤ a.used+n by omega]) _ ?_
      intro s1 h1 m1 r1
      refine publishSize he ha h1 ((r1 1).trans H.line) ((r1 11).trans H.used) (bs := x::(xs++bs)) (n := n) ?_ (.inr (by omega))
      rw [m1]
      exact pos
termination_by xs.length
decreasing_by subst_vars; simp

end Lantern.ARM64.AppLineIp4
