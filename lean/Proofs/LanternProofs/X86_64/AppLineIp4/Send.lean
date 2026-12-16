import LanternProofs.X86_64.AppLineIp4.Emit

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : Cpu} {i n k : Nat} {bs : List Byte}

theorem send (he : Entry m a) (ha : admitted e m a) (ii : i ≤ 4)
    (xs : List Byte) (tail : Trail) {s : Cpu} {n : Nat}
    (H : Core e a 62 i n s) (len : xs.length ≤ 4) (valid : Valid xs) (ne : xs ≠ [])
    (pr : Progress m a s.mem.read n (xs ++ bs)) (val : s.regs.get .r10 = addr (pack xs))
    (next : ∀ s, Core e a (if i < 4 then 14 else 95) i (n+xs.length) s →
      Progress m a s.mem.read (n+xs.length) bs → Play e m a s tail) :
    Play e m a s (sendLog e a n xs.length tail) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.length_cons,sendLog]
    have bd := bounds he
    have lo := pr.le
    have hu : a.used+n < 2^64 := by unfold total at *;omega
    have pos : Progress m a s.mem.read n (x::(xs++bs)) := pr
    by_cases room : a.used+n < 512
    · rw [ite_eq_left room]
      refine full ha H.pc (a.used+n) (hu) H.used  71 (by simp [show ¬512 ≤ a.used+n by omega]) _ ?_
      intro s1 h1 m1 r1
      refine writeOne he ha ⟨h1,
        ((congrArg (fun regs => regs.get .rdi) r1).trans H.ptr),
        ((congrArg (fun regs => regs.get .rsi) r1).trans H.line),
        ((congrArg (fun regs => regs.get .rcx) r1).trans H.ten),
        ((congrArg (fun regs => regs.get .r8) r1).trans H.used),
        ((congrArg (fun regs => regs.get .r9) r1).trans H.pos)⟩ x xs len (pos.more room) (bs := xs++bs)
        (by rw [m1];exact pos) ((congrArg (fun regs => regs.get .r10) r1).trans val) _ ?_
      intro s2 H2 packed done
      cases xs with
      | nil =>
        rw [show pack [] = 0 from rfl,ite_eq_right (by simp)] at H2
        rw [List.length_nil,sendLog]
        refine nextOctet ha H2.pc (i) (by omega) H2.pos  (if i < 4 then 14 else 95) (rfl) _ ?_
        intro s3 h3 m3 r3
        refine next s3 ⟨h3,
          ((congrArg (fun regs => regs.get .rdi) r3).trans H2.ptr),
          ((congrArg (fun regs => regs.get .rsi) r3).trans H2.line),
          ((congrArg (fun regs => regs.get .rcx) r3).trans H2.ten),
          ((congrArg (fun regs => regs.get .r8) r3).trans H2.used),
          ((congrArg (fun regs => regs.get .r9) r3).trans H2.pos)⟩ ?_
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
      refine full ha H.pc (a.used+n) (hu) H.used  95 (by simp [show 512 ≤ a.used+n by omega]) _ ?_
      intro s1 h1 m1 r1
      refine publishSize he ha h1 ((congrArg (fun regs => regs.get .rsi) r1).trans H.line) ((congrArg (fun regs => regs.get .r8) r1).trans H.used) (bs := x::(xs++bs)) (n := n) ?_ (.inr (by omega))
      rw [m1]
      exact pos
termination_by xs.length
decreasing_by subst_vars; simp

end Lantern.X86_64.AppLineIp4
