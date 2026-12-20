import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Advance

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

structure Fixed (e : Setup) (init s : Cpu) : Prop where
  mem : s.mem = init.mem
  sp : s.regs.get .rsp = addr (frame e)
  kr13 : s.regs.get .r13 = init.regs.get .r13

variable {init : Cpu}

structure Loop (e : Setup) (init : Cpu) (m : Lantern.Reference.Memory) (a : Args)
    (i : Nat) (s : Cpu) : Prop where
  ready : Ready e (pos e 0) s
  fixed : Fixed e init s
  ptr : s.regs.get .r9 = addr (cursor m a i)
  left : s.regs.get .rcx = addr (total m a - i)
  epoch : s.regs.get .r8 = addr (u64At m a.epoch)
  count : s.regs.get .rax = addr (tally m a i)

structure EndScan (e : Setup) (init : Cpu) (n : Nat) (s : Cpu) : Prop where
  ready : Ready e (pos e 35) s
  fixed : Fixed e init s
  count : s.regs.get .rax = addr n

theorem iteration (ha : Admitted e m a) (he : Entry m a)
    (orig : Before (stack e.env) m init.mem.read)
    (sc : Scanning m a i) (loop : Loop e init m a i s) :
    ∃ t, Segment e s t (lapLog e (lap m a i)) (lapAccess (lap m a i)) ∧
      (if (lap m a i).next then Loop e init m a (i+1) t else EndScan e init (tally m a (i+1)) t) := by
  have before : Before (stack e.env) m s.mem.read := by rw [loop.fixed.mem];exact orig
  have below := sc.below
  have lim := sc.index
  have bound := countLt he
  have bn := (sc.bound he).2
  have h0 := loop.ready
  obtain ⟨s408,h408,w408,m408,x408,r408⟩ := run408 ha h0 he sc before loop.ptr loop.epoch
  obtain ⟨s412,h412,w412,m412,r412⟩ := jump412 ha h408 _ x408
  by_cases started : ¬entered m a i
  · rw [ite_eq_left started] at h412
    have act : ¬live m a i := fun h => started h.1
    have sat : ¬cutoff a.preset ≤ tally m a (i+1) := by rw [liveStep,ite_eq_right act];omega
    obtain ⟨s431,h431,w431,m431,x431,r431⟩ := run431 ha h412
    obtain ⟨s438,h438,w438,m438,x438,r438⟩ := run438 ha h431
    have rem : s438.regs.get .rcx = addr (total m a-(i+1)) := by
      rw [x438.1,r431 .rcx (by decide),r412,r408,loop.left,show total m a - i = total m a-(i+1)+1 by omega,
        addr,BitVec.ofNat_add]
      bv_omega
    have remNat : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
    obtain ⟨s441,h441,w441,m441,r441⟩ := jump441 ha h438 (i+1 < total m a)
      (by rw [x438.2,decide_eq_true_eq,← x438.1,rem];bv_omega)
    refine ⟨s441,?_,?_⟩
    · simp only [lapLog,lapAccess,lap,decide_eq_false started, decide_eq_false act, decide_eq_false sat,↓reduceIte]
      exact w408.join (w412.join (w431.join (w438.join (w441))))
    have fixed : Fixed e init s441 := by
      constructor
      · rw [m441,m438,m431,m412,m408,loop.fixed.mem]
      · rw [r441,r438 .rsp (by decide),r431 .rsp (by decide),r412,r408,loop.fixed.sp]
      · rw [r441,r438 .r13 (by decide),r431 .r13 (by decide),r412,r408,loop.fixed.kr13]
    have count : s441.regs.get .rax = addr (tally m a (i+1)) := by
      rw [r441,r438 .rax (by decide),r431 .rax (by decide),r412,r408,loop.count,liveStep,ite_eq_right act]
      rfl
    simp only [Lap.next,lap,decide_eq_false sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
    split at h441
    · rename_i yes
      rw [ite_eq_left yes]
      refine ⟨h441,fixed,?_,?_,?_,count⟩
      · rw [r441,r438 .r9 (by decide),x431,r412,r408,loop.ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
      · rw [r441,rem]
      · rw [r441,r438 .r8 (by decide),r431 .r8 (by decide),r412,r408,loop.epoch]
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨h441,fixed,count⟩
  rw [ite_eq_right started] at h412
  have started := Classical.byContradiction started
  obtain ⟨s414,h414,w414,m414,x414,r414⟩ := run414 ha h412 he sc (by rw [m412,m408];exact before)
    (by rw [r412,r408,loop.ptr]) (by rw [r412,r408,loop.epoch])
  obtain ⟨s418,h418,w418,m418,r418⟩ := jump418 ha h414 _ x414
  by_cases endOk : ¬unexited m a i
  · rw [ite_eq_left endOk] at h418
    have act : ¬live m a i := fun h => endOk h.2
    have sat : ¬cutoff a.preset ≤ tally m a (i+1) := by rw [liveStep,ite_eq_right act];omega
    obtain ⟨s431,h431,w431,m431,x431,r431⟩ := run431 ha h418
    obtain ⟨s438,h438,w438,m438,x438,r438⟩ := run438 ha h431
    have rem : s438.regs.get .rcx = addr (total m a-(i+1)) := by
      rw [x438.1,r431 .rcx (by decide),r418,r414,r412,r408,loop.left,show total m a - i = total m a-(i+1)+1 by omega,
        addr,BitVec.ofNat_add]
      bv_omega
    have remNat : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
    obtain ⟨s441,h441,w441,m441,r441⟩ := jump441 ha h438 (i+1 < total m a)
      (by rw [x438.2,decide_eq_true_eq,← x438.1,rem];bv_omega)
    refine ⟨s441,?_,?_⟩
    · simp only [lapLog,lapAccess,lap,decide_eq_true started, decide_eq_false act, decide_eq_false sat,↓reduceIte]
      exact w408.join (w412.join (w414.join (w418.join (w431.join (w438.join (w441))))))
    have fixed : Fixed e init s441 := by
      constructor
      · rw [m441,m438,m431,m418,m414,m412,m408,loop.fixed.mem]
      · rw [r441,r438 .rsp (by decide),r431 .rsp (by decide),r418,r414,r412,r408,loop.fixed.sp]
      · rw [r441,r438 .r13 (by decide),r431 .r13 (by decide),r418,r414,r412,r408,loop.fixed.kr13]
    have count : s441.regs.get .rax = addr (tally m a (i+1)) := by
      rw [r441,r438 .rax (by decide),r431 .rax (by decide),r418,r414,r412,r408,loop.count,liveStep,ite_eq_right act]
      rfl
    simp only [Lap.next,lap,decide_eq_false sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
    split at h441
    · rename_i yes
      rw [ite_eq_left yes]
      refine ⟨h441,fixed,?_,?_,?_,count⟩
      · rw [r441,r438 .r9 (by decide),x431,r418,r414,r412,r408,loop.ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
      · rw [r441,rem]
      · rw [r441,r438 .r8 (by decide),r431 .r8 (by decide),r418,r414,r412,r408,loop.epoch]
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨h441,fixed,count⟩
  rw [ite_eq_right endOk] at h418
  have endOk := Classical.byContradiction endOk
  have act : live m a i := ⟨started,endOk⟩
  obtain ⟨s420,h420,w420,m420,x420,r420⟩ := run420 ha h418
  have plus : s420.regs.get .rax = addr (tally m a (i+1)) := by
    rw [x420,r418,r414,r412,r408,loop.count,liveStep,ite_eq_left act,addr,addr,BitVec.ofNat_add];rfl
  obtain ⟨s423,h423,w423,m423,x423,r423⟩ := run423 ha h420
  rw [plus,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bn] at x423
  obtain ⟨s429,h429,w429,m429,r429⟩ := jump429 ha h423 _ x423
  by_cases sat : cutoff a.preset ≤ tally m a (i+1)
  · rw [ite_eq_left sat] at h429
    refine ⟨s429,?_,?_⟩
    · simp only [lapLog,lapAccess,lap,decide_eq_true started, decide_eq_true act, decide_eq_true sat,↓reduceIte]
      exact w408.join (w412.join (w414.join (w418.join (w420.join (w423.join (w429))))))
    have fixed : Fixed e init s429 := by
      constructor
      · rw [m429,m423,m420,m418,m414,m412,m408,loop.fixed.mem]
      · rw [r429,r423,r420 .rsp (by decide),r418,r414,r412,r408,loop.fixed.sp]
      · rw [r429,r423,r420 .r13 (by decide),r418,r414,r412,r408,loop.fixed.kr13]
    have count : s429.regs.get .rax = addr (tally m a (i+1)) := by
      rw [r429,r423,x420,r418,r414,r412,r408,loop.count,liveStep,ite_eq_left act]
      rw [addr,addr,BitVec.ofNat_add];rfl
    simp only [Lap.next,lap,decide_eq_true sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
    exact ⟨h429,fixed,count⟩
  rw [ite_eq_right sat] at h429
  obtain ⟨s431,h431,w431,m431,x431,r431⟩ := run431 ha h429
  obtain ⟨s438,h438,w438,m438,x438,r438⟩ := run438 ha h431
  have rem : s438.regs.get .rcx = addr (total m a-(i+1)) := by
    rw [x438.1,r431 .rcx (by decide),r429,r423,r420 .rcx (by decide),r418,r414,r412,r408,loop.left,show total m a - i = total m a-(i+1)+1 by omega,
      addr,BitVec.ofNat_add]
    bv_omega
  have remNat : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
  obtain ⟨s441,h441,w441,m441,r441⟩ := jump441 ha h438 (i+1 < total m a)
    (by rw [x438.2,decide_eq_true_eq,← x438.1,rem];bv_omega)
  refine ⟨s441,?_,?_⟩
  · simp only [lapLog,lapAccess,lap,decide_eq_true started, decide_eq_true act, decide_eq_false sat,↓reduceIte]
    exact w408.join (w412.join (w414.join (w418.join (w420.join (w423.join (w429.join (w431.join (w438.join (w441)))))))))
  have fixed : Fixed e init s441 := by
    constructor
    · rw [m441,m438,m431,m429,m423,m420,m418,m414,m412,m408,loop.fixed.mem]
    · rw [r441,r438 .rsp (by decide),r431 .rsp (by decide),r429,r423,r420 .rsp (by decide),r418,r414,r412,r408,loop.fixed.sp]
    · rw [r441,r438 .r13 (by decide),r431 .r13 (by decide),r429,r423,r420 .r13 (by decide),r418,r414,r412,r408,loop.fixed.kr13]
  have count : s441.regs.get .rax = addr (tally m a (i+1)) := by
    rw [r441,r438 .rax (by decide),r431 .rax (by decide),r429,r423,x420,r418,r414,r412,r408,loop.count,liveStep,ite_eq_left act]
    rw [addr,addr,BitVec.ofNat_add];rfl
  simp only [Lap.next,lap,decide_eq_false sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
  split at h441
  · rename_i yes
    rw [ite_eq_left yes]
    refine ⟨h441,fixed,?_,?_,?_,count⟩
    · rw [r441,r438 .r9 (by decide),x431,r429,r423,r420 .r9 (by decide),r418,r414,r412,r408,loop.ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
    · rw [r441,rem]
    · rw [r441,r438 .r8 (by decide),r431 .r8 (by decide),r429,r423,r420 .r8 (by decide),r418,r414,r412,r408,loop.epoch]
  · rename_i no
    rw [ite_eq_right no]
    exact ⟨h441,fixed,count⟩


def Span (e : Setup) (s t : Cpu) (xs : List Lap) :=
  Segment e s t (xs.flatMap (lapLog e)) (xs.flatMap lapAccess)

theorem Span.join {xs ys : List Lap}
    (x : Span e s t xs) (y : Span e t b ys) : Span e s b (xs++ys) := by
  unfold Span at *
  rw [List.flatMap_append,List.flatMap_append]
  exact x.join y

theorem scanExecution (ha : Admitted e m a) (he : Entry m a)
    (orig : Before (stack e.env) m init.mem.read)
    (sc : Scanning m a i) (loop : Loop e init m a i s) :
    ∃ t n, Span e s t (route m a i) ∧ EndScan e init n t ∧ Completed m a n ∧ n = tally m a (i+(route m a i).length) := by
  have each (j : Nat) (s : Cpu) (sj : Scanning m a j) (v : Loop e init m a j s) :
      ∃ t, Span e s t [lap m a j] ∧
        (if (lap m a j).next then Loop e init m a (j+1) t else EndScan e init (tally m a (j+1)) t) := by
    simpa only [Span,List.flatMap_cons,List.flatMap_nil,List.append_nil] using iteration ha he orig sj v
  have w := runScan (Span e) (fun l => [l]) (Loop e init m a) (EndScan e init) he
    (fun x y => x.join y) each sc loop
  have id (xs : List Lap) : xs.flatMap (fun x => [x]) = xs := by
    induction xs <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.singleton_append]
  rwa [id] at w

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
