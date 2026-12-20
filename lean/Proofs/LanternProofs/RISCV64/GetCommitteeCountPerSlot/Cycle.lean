import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Advance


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

abbrev Pair := SailMachine × CPU

structure Fixed (e : Setup) (init s : CPU) : Prop where
  mem : s.mem = init.mem
  sp : s.reg 2 = addr (frame e)
  k3 : s.reg 3 = init.reg 3
  k4 : s.reg 4 = init.reg 4
  k8 : s.reg 8 = init.reg 8
  k20 : s.reg 20 = init.reg 20
  k27 : s.reg 27 = init.reg 27

variable {init : CPU}

structure Loop (e : Setup) (init : CPU) (m : Lantern.Reference.Memory) (a : Args)
    (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e (pos e 0) u s
  fixed : Fixed e init s
  ptr : s.reg 14 = addr (cursor m a i)
  left : s.reg 15 = addr (total m a - i)
  epoch : s.reg 13 = addr (u64At m a.epoch)
  count : s.reg 5 = addr (tally m a i)
  cap : s.reg 28 = addr (cutoff a.preset)

structure EndScan (e : Setup) (init : CPU) (n : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e (pos e 30) u s
  fixed : Fixed e init s
  count : s.reg 5 = addr n

theorem iteration (ha : Admitted e m a) (he : Entry m a)
    (orig : Before (stack e.env) m init.mem)
    (sc : Scanning m a i) (loop : Loop e init m a i u s) :
    ∃ v t, Segment e u s v t (lapLog e (lap m a i)) ∧
      (if (lap m a i).next then Loop e init m a (i+1) v t else EndScan e init (tally m a (i+1)) v t) := by
  have before : Before (stack e.env) m s.mem := by rw [loop.fixed.mem];exact orig
  have below := sc.below
  have lim := sc.index
  have bound := countLt he
  have bn := (sc.bound he).2
  have h0 := loop.ready
  obtain ⟨u372,s372,h372,w372,z372⟩ := scanRead ha he sc h0
    (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    loop.fixed.sp before (by rw [loop.ptr])
    6 (by decide) 104 (by decide) (by decide) 104 rfl
    (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by rw [show pos e 0 = (if e.pr = .mainnet then 372 else 368) by unfold pos;cases e.pr <;> rfl]
        exact decode372 _ _ _ h0.board)
  obtain ⟨u376,s376,h376,w376,z376⟩ := scanRead ha he sc h372
    (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    (by rw [z372.other 2 (by decide),loop.fixed.sp]) (by rw [z372.mem];exact before) (by rw [z372.other 14 (by decide),loop.ptr])
    7 (by decide) 112 (by decide) (by decide) 112 rfl
    (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by rw [show pos e 0 + 4 = (if e.pr = .mainnet then 376 else 372) by unfold pos;cases e.pr <;> rfl]
        exact decode376 _ _ _ h372.board)
  obtain ⟨u380,s380,h380,w380,m380,r380⟩ := jump380 ha h376 (by rw [z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    (¬entered m a i) (by
      rw [z376.other 13 (by decide),z372.other 13 (by decide),loop.epoch,z376.other 6 (by decide),z372.value,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
      unfold entered;omega)
  by_cases started : ¬entered m a i
  · rw [ite_eq_left started] at h380
    have act : ¬live m a i := fun h => started h.1
    have sat : ¬cutoff a.preset ≤ tally m a (i+1) := by rw [liveStep,ite_eq_right act];omega
    obtain ⟨u394,s394,h394,w394,z394⟩ := exec394 ha h380 (by rw [r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    obtain ⟨u398,s398,h398,w398,z398⟩ := exec398 ha h394 (by rw [z394.other 2 (by decide),r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    have rem : s398.reg 15 = addr (total m a-(i+1)) := by
      rw [z398.value,z394.other 15 (by decide),r380 15,z376.other 15 (by decide),z372.other 15 (by decide),loop.left,show total m a - i = total m a-(i+1)+1 by omega,
        addr,BitVec.ofNat_add]
      bv_omega
    have remNat : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
    obtain ⟨u400,s400,h400,w400,m400,r400⟩ := jump400 ha h398 (by rw [z398.other 2 (by decide),z394.other 2 (by decide),r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
      (i+1 < total m a) (by rw [rem];bv_omega)
    refine ⟨u400,s400,?_,?_⟩
    · simp only [lapLog,lap,decide_eq_false started, decide_eq_false act, decide_eq_false sat,↓reduceIte]
      exact w372.join (w376.join (w380.join (w394.join (w398.join (w400)))))
    have fixed : Fixed e init s400 := by
      constructor
      · rw [m400,z398.mem,z394.mem,m380,z376.mem,z372.mem,loop.fixed.mem]
      · rw [r400 2,z398.other 2 (by decide),z394.other 2 (by decide),r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp]
      · rw [r400 3,z398.other 3 (by decide),z394.other 3 (by decide),r380 3,z376.other 3 (by decide),z372.other 3 (by decide),loop.fixed.k3]
      · rw [r400 4,z398.other 4 (by decide),z394.other 4 (by decide),r380 4,z376.other 4 (by decide),z372.other 4 (by decide),loop.fixed.k4]
      · rw [r400 8,z398.other 8 (by decide),z394.other 8 (by decide),r380 8,z376.other 8 (by decide),z372.other 8 (by decide),loop.fixed.k8]
      · rw [r400 20,z398.other 20 (by decide),z394.other 20 (by decide),r380 20,z376.other 20 (by decide),z372.other 20 (by decide),loop.fixed.k20]
      · rw [r400 27,z398.other 27 (by decide),z394.other 27 (by decide),r380 27,z376.other 27 (by decide),z372.other 27 (by decide),loop.fixed.k27]
    have count : s400.reg 5 = addr (tally m a (i+1)) := by
      rw [r400 5,z398.other 5 (by decide),z394.other 5 (by decide),r380 5,z376.other 5 (by decide),z372.other 5 (by decide),loop.count,liveStep,ite_eq_right act]
      rfl
    simp only [Lap.next,lap,decide_eq_false sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
    split at h400
    · rename_i yes
      rw [ite_eq_left yes]
      refine ⟨h400,fixed,?_,?_,?_,count,?_⟩
      · rw [r400 14,z398.other 14 (by decide),z394.value,r380 14,z376.other 14 (by decide),z372.other 14 (by decide),loop.ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
      · rw [r400 15,rem]
      · rw [r400 13,z398.other 13 (by decide),z394.other 13 (by decide),r380 13,z376.other 13 (by decide),z372.other 13 (by decide),loop.epoch]
      · rw [r400 28,z398.other 28 (by decide),z394.other 28 (by decide),r380 28,z376.other 28 (by decide),z372.other 28 (by decide),loop.cap]
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨h400,fixed,count⟩
  rw [ite_eq_right started] at h380
  have started := Classical.byContradiction started
  obtain ⟨u384,s384,h384,w384,m384,r384⟩ := jump384 ha h380 (by rw [r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    (¬unexited m a i) (by
      rw [r380 13,z376.other 13 (by decide),z372.other 13 (by decide),loop.epoch,r380 7,z376.value,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
      unfold unexited;omega)
  by_cases endOk : ¬unexited m a i
  · rw [ite_eq_left endOk] at h384
    have act : ¬live m a i := fun h => endOk h.2
    have sat : ¬cutoff a.preset ≤ tally m a (i+1) := by rw [liveStep,ite_eq_right act];omega
    obtain ⟨u394,s394,h394,w394,z394⟩ := exec394 ha h384 (by rw [r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    obtain ⟨u398,s398,h398,w398,z398⟩ := exec398 ha h394 (by rw [z394.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    have rem : s398.reg 15 = addr (total m a-(i+1)) := by
      rw [z398.value,z394.other 15 (by decide),r384 15,r380 15,z376.other 15 (by decide),z372.other 15 (by decide),loop.left,show total m a - i = total m a-(i+1)+1 by omega,
        addr,BitVec.ofNat_add]
      bv_omega
    have remNat : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
    obtain ⟨u400,s400,h400,w400,m400,r400⟩ := jump400 ha h398 (by rw [z398.other 2 (by decide),z394.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
      (i+1 < total m a) (by rw [rem];bv_omega)
    refine ⟨u400,s400,?_,?_⟩
    · simp only [lapLog,lap,decide_eq_true started, decide_eq_false act, decide_eq_false sat,↓reduceIte]
      exact w372.join (w376.join (w380.join (w384.join (w394.join (w398.join (w400))))))
    have fixed : Fixed e init s400 := by
      constructor
      · rw [m400,z398.mem,z394.mem,m384,m380,z376.mem,z372.mem,loop.fixed.mem]
      · rw [r400 2,z398.other 2 (by decide),z394.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp]
      · rw [r400 3,z398.other 3 (by decide),z394.other 3 (by decide),r384 3,r380 3,z376.other 3 (by decide),z372.other 3 (by decide),loop.fixed.k3]
      · rw [r400 4,z398.other 4 (by decide),z394.other 4 (by decide),r384 4,r380 4,z376.other 4 (by decide),z372.other 4 (by decide),loop.fixed.k4]
      · rw [r400 8,z398.other 8 (by decide),z394.other 8 (by decide),r384 8,r380 8,z376.other 8 (by decide),z372.other 8 (by decide),loop.fixed.k8]
      · rw [r400 20,z398.other 20 (by decide),z394.other 20 (by decide),r384 20,r380 20,z376.other 20 (by decide),z372.other 20 (by decide),loop.fixed.k20]
      · rw [r400 27,z398.other 27 (by decide),z394.other 27 (by decide),r384 27,r380 27,z376.other 27 (by decide),z372.other 27 (by decide),loop.fixed.k27]
    have count : s400.reg 5 = addr (tally m a (i+1)) := by
      rw [r400 5,z398.other 5 (by decide),z394.other 5 (by decide),r384 5,r380 5,z376.other 5 (by decide),z372.other 5 (by decide),loop.count,liveStep,ite_eq_right act]
      rfl
    simp only [Lap.next,lap,decide_eq_false sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
    split at h400
    · rename_i yes
      rw [ite_eq_left yes]
      refine ⟨h400,fixed,?_,?_,?_,count,?_⟩
      · rw [r400 14,z398.other 14 (by decide),z394.value,r384 14,r380 14,z376.other 14 (by decide),z372.other 14 (by decide),loop.ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
      · rw [r400 15,rem]
      · rw [r400 13,z398.other 13 (by decide),z394.other 13 (by decide),r384 13,r380 13,z376.other 13 (by decide),z372.other 13 (by decide),loop.epoch]
      · rw [r400 28,z398.other 28 (by decide),z394.other 28 (by decide),r384 28,r380 28,z376.other 28 (by decide),z372.other 28 (by decide),loop.cap]
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨h400,fixed,count⟩
  rw [ite_eq_right endOk] at h384
  have endOk := Classical.byContradiction endOk
  have act : live m a i := ⟨started,endOk⟩
  obtain ⟨u388,s388,h388,w388,z388⟩ := exec388 ha h384 (by rw [r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
  have plus : s388.reg 5 = addr (tally m a (i+1)) := by
    rw [z388.value,r384 5,r380 5,z376.other 5 (by decide),z372.other 5 (by decide),loop.count,liveStep,ite_eq_left act,addr,addr,BitVec.ofNat_add];rfl
  obtain ⟨u390,s390,h390,w390,m390,r390⟩ := jump390 ha h388 (by rw [z388.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    (cutoff a.preset ≤ tally m a (i+1)) (by
      rw [z388.other 28 (by decide),r384 28,r380 28,z376.other 28 (by decide),z372.other 28 (by decide),loop.cap,plus,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by cases a.preset <;> decide : cutoff a.preset < 2^64),Nat.mod_eq_of_lt bn])
  by_cases sat : cutoff a.preset ≤ tally m a (i+1)
  · rw [ite_eq_left sat] at h390
    refine ⟨u390,s390,?_,?_⟩
    · simp only [lapLog,lap,decide_eq_true started, decide_eq_true act, decide_eq_true sat,↓reduceIte]
      exact w372.join (w376.join (w380.join (w384.join (w388.join (w390)))))
    have fixed : Fixed e init s390 := by
      constructor
      · rw [m390,z388.mem,m384,m380,z376.mem,z372.mem,loop.fixed.mem]
      · rw [r390 2,z388.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp]
      · rw [r390 3,z388.other 3 (by decide),r384 3,r380 3,z376.other 3 (by decide),z372.other 3 (by decide),loop.fixed.k3]
      · rw [r390 4,z388.other 4 (by decide),r384 4,r380 4,z376.other 4 (by decide),z372.other 4 (by decide),loop.fixed.k4]
      · rw [r390 8,z388.other 8 (by decide),r384 8,r380 8,z376.other 8 (by decide),z372.other 8 (by decide),loop.fixed.k8]
      · rw [r390 20,z388.other 20 (by decide),r384 20,r380 20,z376.other 20 (by decide),z372.other 20 (by decide),loop.fixed.k20]
      · rw [r390 27,z388.other 27 (by decide),r384 27,r380 27,z376.other 27 (by decide),z372.other 27 (by decide),loop.fixed.k27]
    have count : s390.reg 5 = addr (tally m a (i+1)) := by
      rw [r390 5,z388.value,r384 5,r380 5,z376.other 5 (by decide),z372.other 5 (by decide),loop.count,liveStep,ite_eq_left act]
      rw [addr,addr,BitVec.ofNat_add];rfl
    simp only [Lap.next,lap,decide_eq_true sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
    exact ⟨h390,fixed,count⟩
  rw [ite_eq_right sat] at h390
  obtain ⟨u394,s394,h394,w394,z394⟩ := exec394 ha h390 (by rw [r390 2,z388.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
  obtain ⟨u398,s398,h398,w398,z398⟩ := exec398 ha h394 (by rw [z394.other 2 (by decide),r390 2,z388.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
  have rem : s398.reg 15 = addr (total m a-(i+1)) := by
    rw [z398.value,z394.other 15 (by decide),r390 15,z388.other 15 (by decide),r384 15,r380 15,z376.other 15 (by decide),z372.other 15 (by decide),loop.left,show total m a - i = total m a-(i+1)+1 by omega,
      addr,BitVec.ofNat_add]
    bv_omega
  have remNat : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
  obtain ⟨u400,s400,h400,w400,m400,r400⟩ := jump400 ha h398 (by rw [z398.other 2 (by decide),z394.other 2 (by decide),r390 2,z388.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp])
    (i+1 < total m a) (by rw [rem];bv_omega)
  refine ⟨u400,s400,?_,?_⟩
  · simp only [lapLog,lap,decide_eq_true started, decide_eq_true act, decide_eq_false sat,↓reduceIte]
    exact w372.join (w376.join (w380.join (w384.join (w388.join (w390.join (w394.join (w398.join (w400))))))))
  have fixed : Fixed e init s400 := by
    constructor
    · rw [m400,z398.mem,z394.mem,m390,z388.mem,m384,m380,z376.mem,z372.mem,loop.fixed.mem]
    · rw [r400 2,z398.other 2 (by decide),z394.other 2 (by decide),r390 2,z388.other 2 (by decide),r384 2,r380 2,z376.other 2 (by decide),z372.other 2 (by decide),loop.fixed.sp]
    · rw [r400 3,z398.other 3 (by decide),z394.other 3 (by decide),r390 3,z388.other 3 (by decide),r384 3,r380 3,z376.other 3 (by decide),z372.other 3 (by decide),loop.fixed.k3]
    · rw [r400 4,z398.other 4 (by decide),z394.other 4 (by decide),r390 4,z388.other 4 (by decide),r384 4,r380 4,z376.other 4 (by decide),z372.other 4 (by decide),loop.fixed.k4]
    · rw [r400 8,z398.other 8 (by decide),z394.other 8 (by decide),r390 8,z388.other 8 (by decide),r384 8,r380 8,z376.other 8 (by decide),z372.other 8 (by decide),loop.fixed.k8]
    · rw [r400 20,z398.other 20 (by decide),z394.other 20 (by decide),r390 20,z388.other 20 (by decide),r384 20,r380 20,z376.other 20 (by decide),z372.other 20 (by decide),loop.fixed.k20]
    · rw [r400 27,z398.other 27 (by decide),z394.other 27 (by decide),r390 27,z388.other 27 (by decide),r384 27,r380 27,z376.other 27 (by decide),z372.other 27 (by decide),loop.fixed.k27]
  have count : s400.reg 5 = addr (tally m a (i+1)) := by
    rw [r400 5,z398.other 5 (by decide),z394.other 5 (by decide),r390 5,z388.value,r384 5,r380 5,z376.other 5 (by decide),z372.other 5 (by decide),loop.count,liveStep,ite_eq_left act]
    rw [addr,addr,BitVec.ofNat_add];rfl
  simp only [Lap.next,lap,decide_eq_false sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_eq_true_eq,↓reduceIte]
  split at h400
  · rename_i yes
    rw [ite_eq_left yes]
    refine ⟨h400,fixed,?_,?_,?_,count,?_⟩
    · rw [r400 14,z398.other 14 (by decide),z394.value,r390 14,z388.other 14 (by decide),r384 14,r380 14,z376.other 14 (by decide),z372.other 14 (by decide),loop.ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
    · rw [r400 15,rem]
    · rw [r400 13,z398.other 13 (by decide),z394.other 13 (by decide),r390 13,z388.other 13 (by decide),r384 13,r380 13,z376.other 13 (by decide),z372.other 13 (by decide),loop.epoch]
    · rw [r400 28,z398.other 28 (by decide),z394.other 28 (by decide),r390 28,z388.other 28 (by decide),r384 28,r380 28,z376.other 28 (by decide),z372.other 28 (by decide),loop.cap]
  · rename_i no
    rw [ite_eq_right no]
    exact ⟨h400,fixed,count⟩


def Span (e : Setup) (x y : Pair) (log : List Event) :=
  Segment e x.1 x.2 y.1 y.2 log

theorem scanExecution (ha : Admitted e m a) (he : Entry m a)
    (orig : Before (stack e.env) m init.mem)
    (sc : Scanning m a i) (loop : Loop e init m a i u s) :
    ∃ v t n, Segment e u s v t ((route m a i).flatMap (lapLog e)) ∧ EndScan e init n v t ∧
      Completed m a n ∧ n = tally m a (i+(route m a i).length) := by
  have w := runScan (Span e) (lapLog e)
    (fun j x => Loop e init m a j x.1 x.2) (fun n x => EndScan e init n x.1 x.2) he
    (fun x y => Segment.join x y) (by
      intro j x sj v
      obtain ⟨u',s',path,post⟩ := iteration ha he orig sj v
      exact ⟨(u',s'),path,post⟩) (s := (u,s)) sc loop
  obtain ⟨⟨v,t⟩,n,run,ok,r⟩ := w
  exact ⟨v,t,n,run,ok,r⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
