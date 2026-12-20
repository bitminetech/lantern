import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Initialize


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

attribute [local irreducible] baseOffset

open ForkDataRoot (Put)


def fallbackLog (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :=
  [quiet e (pc324 e), quiet e (pc328 e), quiet e (pc332 e), rwEvent e (pc334 e) false (countAddr a) 8,
      quiet e (pc338 e), quiet e (pc340 e), quiet e (pc342 e)] ++
  if total m a < low a.preset then [] else
    [quiet e (pc346 e), quiet e (pc350 e), quiet e (pc354 e), rwEvent e (pc356 e) false (dataAddr a) 8,
        quiet e (pc360 e), rwEvent e (pc362 e) false a.epoch 8, quiet e (pc366 e), quiet e (pc368 e)] ++
    ((route m a 0).flatMap (lapLog e) ++ resultLog e a.preset (tally m a (route m a 0).length))

theorem fallback (ha : Admitted e m a) (he : Entry m a) (h : Ready e (pc324 e) u s)
    (before : Before (stack e.env) m s.mem) (sp : s.reg 2 = addr (frame e))
    (state : s.reg 9 = addr a.state) (ep : s.reg 18 = addr a.epoch) :
    ∃ v t, Ready e (finalPos e 12) v t ∧ Segment e u s v t (fallbackLog e m a) ∧
      Fixed e s t ∧ t.reg 5 = addr (answer m a) := by
  obtain ⟨u1,s1,h1,p1,x1⟩ := exec324 ha h sp
  obtain ⟨u2,s2,h2,p2,x2⟩ := exec328 ha h1 ((x1.other 2 (by decide)).trans sp)
  obtain ⟨u3,s3,h3,p3,x3⟩ := exec332 ha h2 ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp))
  have ptr4 : s3.reg 17 = addr (countAddr a) := by
    rw [x3.value,x2.value,x1.value,((x2.other 9 (by decide)).trans ((x1.other 9 (by decide)).trans state))]
    unfold countAddr countOffset
    rw [← ha.preset,addr,addr,addr,BitVec.ofNat_add,BitVec.add_comm]
    cases e.pr <;> rfl
  obtain ⟨u4, s4, h4, p4, x4⟩ := exec334 ha h3 ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans
      ((x1.other 2 (by decide)).trans sp))) (by rw [(x3.mem.trans (x2.mem.trans x1.mem))];exact before)
      (countInput he) ptr4
  obtain ⟨u5, s5, h5, p5, x5⟩ := exec338 ha h4 ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans
      ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp))))
  obtain ⟨u6, s6, h6, p6, x6⟩ := exec340 ha h5 ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans
      ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp)))))
  obtain ⟨u7, s7, h7, p7, m7, r7⟩ := branchLow ha he h6 ((x6.other 2 (by decide)).trans
      ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans
      ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp)))))) ((x6.other 15 (by decide)).trans
      ((x5.other 15 (by decide)).trans x4.value)) x6.value
  have initial := (p1.join (p2.join (p3.join (p4.join (p5.join (p6.join p7))))))
  unfold fallbackLog
  by_cases lo : total m a < low a.preset
  · rw [ite_eq_left lo] at h7
    rw [ite_eq_left lo]
    refine ⟨_, _, h7, initial, ⟨(m7.trans (x6.mem.trans (x5.mem.trans (x4.mem.trans (x3.mem.trans (x2.mem.trans
        x1.mem)))))), ((r7 2).trans ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans
        ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans
        ((x1.other 2 (by decide)).trans sp))))))), ((r7 3).trans ((x6.other 3 (by decide)).trans
        ((x5.other 3 (by decide)).trans ((x4.other 3 (by decide)).trans ((x3.other 3 (by decide)).trans
        ((x2.other 3 (by decide)).trans (x1.other 3 (by decide)))))))), ((r7 4).trans ((x6.other 4 (by decide)).trans
        ((x5.other 4 (by decide)).trans ((x4.other 4 (by decide)).trans ((x3.other 4 (by decide)).trans
        ((x2.other 4 (by decide)).trans (x1.other 4 (by decide)))))))), ((r7 8).trans ((x6.other 8 (by decide)).trans
        ((x5.other 8 (by decide)).trans ((x4.other 8 (by decide)).trans ((x3.other 8 (by decide)).trans
        ((x2.other 8 (by decide)).trans (x1.other 8 (by decide)))))))), ((r7 20).trans
        ((x6.other 20 (by decide)).trans ((x5.other 20 (by decide)).trans ((x4.other 20 (by decide)).trans
        ((x3.other 20 (by decide)).trans ((x2.other 20 (by decide)).trans (x1.other 20 (by decide)))))))),
        ((r7 27).trans ((x6.other 27 (by decide)).trans ((x5.other 27 (by decide)).trans
        ((x4.other 27 (by decide)).trans ((x3.other 27 (by decide)).trans ((x2.other 27 (by decide)).trans
        (x1.other 27 (by decide))))))))⟩, ?_⟩
    rw [((r7 5).trans ((x6.other 5 (by decide)).trans x5.value)),short he lo];rfl
  rw [ite_eq_right lo] at h7
  rw [ite_eq_right lo]
  obtain ⟨u8, s8, h8, p8, x8⟩ := exec346 ha h7 ((r7 2).trans ((x6.other 2 (by decide)).trans
      ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans
      ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp)))))))
  obtain ⟨u9, s9, h9, p9, x9⟩ := exec350 ha h8 ((x8.other 2 (by decide)).trans ((r7 2).trans
      ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans
      ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp))))))))
  obtain ⟨u10, s10, h10, p10, x10⟩ := exec354 ha h9 ((x9.other 2 (by decide)).trans ((x8.other 2 (by decide)).trans
      ((r7 2).trans ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans
      ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp)))))))))
  have ptr11 : s10.reg 17 = addr (dataAddr a) := by
    rw [x10.value, x9.value, x8.value, ((x9.other 9 (by decide)).trans ((x8.other 9 (by decide)).trans ((r7 9).trans
        ((x6.other 9 (by decide)).trans ((x5.other 9 (by decide)).trans ((x4.other 9 (by decide)).trans
        ((x3.other 9 (by decide)).trans ((x2.other 9 (by decide)).trans ((x1.other 9 (by decide)).trans state)))))))))]
    unfold dataAddr dataOffset
    rw [← ha.preset,addr,addr,addr,BitVec.ofNat_add,BitVec.add_comm]
    cases e.pr <;> rfl
  obtain ⟨u11, s11, h11, p11, x11⟩ := exec356 ha h10 ((x10.other 2 (by decide)).trans ((x9.other 2 (by decide)).trans
      ((x8.other 2 (by decide)).trans ((r7 2).trans ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans
      ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans
      ((x1.other 2 (by decide)).trans sp)))))))))) (by rw [(x10.mem.trans (x9.mem.trans (x8.mem.trans (m7.trans
      (x6.mem.trans (x5.mem.trans (x4.mem.trans (x3.mem.trans (x2.mem.trans x1.mem)))))))))];exact before)
      (baseInput he) ptr11
  obtain ⟨u12, s12, h12, p12, x12⟩ := exec360 ha h11 ((x11.other 2 (by decide)).trans ((x10.other 2 (by decide)).trans
      ((x9.other 2 (by decide)).trans ((x8.other 2 (by decide)).trans ((r7 2).trans ((x6.other 2 (by decide)).trans
      ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans
      ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp)))))))))))
  obtain ⟨u13, s13, h13, p13, x13⟩ := exec362 ha h12 ((x12.other 2 (by decide)).trans ((x11.other 2 (by decide)).trans
      ((x10.other 2 (by decide)).trans ((x9.other 2 (by decide)).trans ((x8.other 2 (by decide)).trans ((r7 2).trans
      ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans
      ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans
      sp)))))))))))) (by rw [(x12.mem.trans (x11.mem.trans (x10.mem.trans (x9.mem.trans (x8.mem.trans (m7.trans
      (x6.mem.trans (x5.mem.trans (x4.mem.trans (x3.mem.trans (x2.mem.trans
      x1.mem)))))))))))];exact before) (epochInput he) ((x12.other 18 (by decide)).trans
      ((x11.other 18 (by decide)).trans ((x10.other 18 (by decide)).trans ((x9.other 18 (by decide)).trans
      ((x8.other 18 (by decide)).trans ((r7 18).trans ((x6.other 18 (by decide)).trans
      ((x5.other 18 (by decide)).trans ((x4.other 18 (by decide)).trans ((x3.other 18 (by decide)).trans
      ((x2.other 18 (by decide)).trans ((x1.other 18 (by decide)).trans ep))))))))))))
  obtain ⟨u14, s14, h14, p14, x14⟩ := exec366 ha h13 ((x13.other 2 (by decide)).trans ((x12.other 2 (by decide)).trans
      ((x11.other 2 (by decide)).trans ((x10.other 2 (by decide)).trans ((x9.other 2 (by decide)).trans
      ((x8.other 2 (by decide)).trans ((r7 2).trans ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans
      ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans
      ((x1.other 2 (by decide)).trans sp)))))))))))))
  obtain ⟨u15, s15, h15, p15, x15⟩ := exec368 ha h14 ((x14.other 2 (by decide)).trans ((x13.other 2 (by decide)).trans
      ((x12.other 2 (by decide)).trans ((x11.other 2 (by decide)).trans ((x10.other 2 (by decide)).trans
      ((x9.other 2 (by decide)).trans ((x8.other 2 (by decide)).trans ((r7 2).trans ((x6.other 2 (by decide)).trans
      ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans ((x3.other 2 (by decide)).trans
      ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans sp))))))))))))))
  have init : Loop e s m a 0 u15 s15 := by
    refine ⟨?_, ⟨(x15.mem.trans (x14.mem.trans (x13.mem.trans (x12.mem.trans (x11.mem.trans (x10.mem.trans
        (x9.mem.trans (x8.mem.trans (m7.trans (x6.mem.trans (x5.mem.trans (x4.mem.trans (x3.mem.trans (x2.mem.trans
        x1.mem)))))))))))))), ((x15.other 2 (by decide)).trans ((x14.other 2 (by decide)).trans
        ((x13.other 2 (by decide)).trans ((x12.other 2 (by decide)).trans ((x11.other 2 (by decide)).trans
        ((x10.other 2 (by decide)).trans ((x9.other 2 (by decide)).trans ((x8.other 2 (by decide)).trans ((r7 2).trans
        ((x6.other 2 (by decide)).trans ((x5.other 2 (by decide)).trans ((x4.other 2 (by decide)).trans
        ((x3.other 2 (by decide)).trans ((x2.other 2 (by decide)).trans ((x1.other 2 (by decide)).trans
        sp))))))))))))))), ((x15.other 3 (by decide)).trans ((x14.other 3 (by decide)).trans
        ((x13.other 3 (by decide)).trans ((x12.other 3 (by decide)).trans ((x11.other 3 (by decide)).trans
        ((x10.other 3 (by decide)).trans ((x9.other 3 (by decide)).trans ((x8.other 3 (by decide)).trans ((r7 3).trans
        ((x6.other 3 (by decide)).trans ((x5.other 3 (by decide)).trans ((x4.other 3 (by decide)).trans
        ((x3.other 3 (by decide)).trans ((x2.other 3 (by decide)).trans (x1.other 3 (by decide)))))))))))))))),
        ((x15.other 4 (by decide)).trans ((x14.other 4 (by decide)).trans ((x13.other 4 (by decide)).trans
        ((x12.other 4 (by decide)).trans ((x11.other 4 (by decide)).trans ((x10.other 4 (by decide)).trans
        ((x9.other 4 (by decide)).trans ((x8.other 4 (by decide)).trans ((r7 4).trans ((x6.other 4 (by decide)).trans
        ((x5.other 4 (by decide)).trans ((x4.other 4 (by decide)).trans ((x3.other 4 (by decide)).trans
        ((x2.other 4 (by decide)).trans (x1.other 4 (by decide)))))))))))))))), ((x15.other 8 (by decide)).trans
        ((x14.other 8 (by decide)).trans ((x13.other 8 (by decide)).trans ((x12.other 8 (by decide)).trans
        ((x11.other 8 (by decide)).trans ((x10.other 8 (by decide)).trans ((x9.other 8 (by decide)).trans
        ((x8.other 8 (by decide)).trans ((r7 8).trans ((x6.other 8 (by decide)).trans ((x5.other 8 (by decide)).trans
        ((x4.other 8 (by decide)).trans ((x3.other 8 (by decide)).trans ((x2.other 8 (by decide)).trans
        (x1.other 8 (by decide)))))))))))))))), ((x15.other 20 (by decide)).trans ((x14.other 20 (by decide)).trans
        ((x13.other 20 (by decide)).trans ((x12.other 20 (by decide)).trans ((x11.other 20 (by decide)).trans
        ((x10.other 20 (by decide)).trans ((x9.other 20 (by decide)).trans ((x8.other 20 (by decide)).trans
        ((r7 20).trans ((x6.other 20 (by decide)).trans ((x5.other 20 (by decide)).trans
        ((x4.other 20 (by decide)).trans ((x3.other 20 (by decide)).trans ((x2.other 20 (by decide)).trans
        (x1.other 20 (by decide)))))))))))))))), ((x15.other 27 (by decide)).trans ((x14.other 27 (by decide)).trans
        ((x13.other 27 (by decide)).trans ((x12.other 27 (by decide)).trans ((x11.other 27 (by decide)).trans
        ((x10.other 27 (by decide)).trans ((x9.other 27 (by decide)).trans ((x8.other 27 (by decide)).trans
        ((r7 27).trans ((x6.other 27 (by decide)).trans ((x5.other 27 (by decide)).trans
        ((x4.other 27 (by decide)).trans ((x3.other 27 (by decide)).trans ((x2.other 27 (by decide)).trans
        (x1.other 27 (by decide))))))))))))))))⟩, ?_, ?_, ((x15.other 13 (by decide)).trans
        ((x14.other 13 (by decide)).trans x13.value)), ?_, ?_⟩
    · rw [show pos e 0 = pc372 e by unfold pos pc372;cases e.pr <;> rfl];exact h15
    · rw [((x15.other 14 (by decide)).trans ((x14.other 14 (by decide)).trans ((x13.other 14 (by decide)).trans
        x12.value))), x11.value, ((x11.other 9 (by decide)).trans ((x10.other 9 (by decide)).trans
        ((x9.other 9 (by decide)).trans ((x8.other 9 (by decide)).trans ((r7 9).trans ((x6.other 9 (by decide)).trans
        ((x5.other 9 (by decide)).trans ((x4.other 9 (by decide)).trans ((x3.other 9 (by decide)).trans
        ((x2.other 9 (by decide)).trans ((x1.other 9 (by decide)).trans state))))))))))), cursorEq, Nat.mul_zero,
        Nat.add_zero,
        addr,addr,addr,BitVec.ofNat_add,BitVec.add_comm]
    · rw [((x15.other 15 (by decide)).trans ((x14.other 15 (by decide)).trans ((x13.other 15 (by decide)).trans
        ((x12.other 15 (by decide)).trans ((x11.other 15 (by decide)).trans ((x10.other 15 (by decide)).trans
        ((x9.other 15 (by decide)).trans ((x8.other 15 (by decide)).trans ((r7 15).trans
        ((x6.other 15 (by decide)).trans ((x5.other 15 (by decide)).trans x4.value))))))))))), Nat.sub_zero]
    · rw [((x15.other 5 (by decide)).trans x14.value)];unfold tally;rfl
    · rw [x15.value,ha.preset]
  obtain ⟨v,t,n,path,post,ok,eq⟩ := scanExecution ha he before (beginScan (Nat.le_of_not_lt lo)) init
  obtain ⟨w,b,hb,fin,mem',res,other⟩ := finishCount ha ok post.ready post.fixed.sp post.count
  rw [Nat.zero_add] at eq
  rw [← eq]
  exact ⟨w, b, hb, initial.join (p8.join (p9.join (p10.join (p11.join (p12.join (p13.join (p14.join (p15.join (path.join fin))))))))),
    ⟨mem'.trans post.fixed.mem, (other 2 (by decide) (by decide)).trans post.fixed.sp,
        (other 3 (by decide) (by decide)).trans post.fixed.k3, (other 4 (by decide) (by decide)).trans post.fixed.k4,
        (other 8 (by decide) (by decide)).trans post.fixed.k8, (other 20 (by decide) (by decide)).trans
        post.fixed.k20, (other 27 (by decide) (by decide)).trans post.fixed.k27⟩, res⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
