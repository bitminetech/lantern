import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Probe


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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false

def testCacheLog (e : Setup) := [quiet e (beforeCopy e 34)]
theorem testCache (ha : Admitted e m a) (h : Ready e (beforeCopy e 34) u s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : s.reg 22 = 0 ↔ flag) :
    ∃ v t, Ready e (if flag then pc324 e else (beforeCopy e 38)) v t ∧
      Segment e u s v t (testCacheLog e) ∧ t.mem = s.mem ∧ Anchor e a t := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold beforeCopy;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : (beforeCopy e 34) % 2 = 0 := (by unfold beforeCopy;cases e.pr <;> decide)
    omega
  have rt : Retired u s 4 i72 := by
    obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 22 0 252 (by decide) hp
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s i72 = lantern_validator_room.cpuStep s (lantern_validator_room.branch 22 0 252 .BEQ) := by
      change (if decide (s.reg 22 = s.reg 0) then {s with pc := s.pc + (252#13).signExtend 64}
        else cpuAdvance s 4) = {s with pc := if s.reg 22 = s.reg 0 then s.pc + (252#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then pc324 e else (beforeCopy e 38))}
  have cpu : cpuStep s i72 = t := by
    change (if decide (s.reg 22 = 0) then {s with pc := s.pc + (252#13).signExtend 64}
      else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold beforeCopy pc324;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte]
      exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
     i72 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode72 _ _ _ h.board) rt rfl cpu h.code
    (quiet e (beforeCopy e 34)) (Event.mk.injEq .. |>.mpr ⟨h.pc,base.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,⟨base.sp,base.state,base.ep,base.cache,base.out,base.k3,base.k4,base.k8,base.k27⟩⟩
theorem bnez102 (h : Ready e ((beforeCopy e 64)) u s) (pc : s.pc.toNat % 2 = 0) : Retired u s 2 i102 := by
  let next := setNextPC u (cpuAdvance s 2).pc
  let wide := (111#8 +++ 0#1).signExtend 13
  let exp := instruction.Make_instruction_B (.BTYPE (wide,zreg,.Regidx 10,.BNE))
  have expand : (executeSupported i102).run next = .ok (.ExecuteAs exp) next := by
    have hc : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := rfl
    simp [executeSupported,executeScalar,hc,zreg,sign_extend,Sail.BitVec.signExtend,exp,wide,i102,
      show (zero_extend 0#2 : BitVec 5) = 0#5 from rfl]
  obtain ⟨w,ret,bd,ag,sys⟩ := retireExpandedBranch u s h.agree h.board 2 i102 exp
    (decide (s.reg 10 ≠ 0)) (s.pc + wide.signExtend 64) expand (by
      have board := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
      have ex := run_BTYPE_BNE next s (h.agree.regs.next _) board 10 0 wide (by decide) pc
      simp only [decide_eq_true_eq]
      rw [show s.reg 0 = 0 from rfl] at ex
      exact ex)
  refine ⟨w,ret,bd,?_,sys⟩
  have eq : cpuStep s i102 = {s with pc := if decide (s.reg 10 ≠ 0) then (s.pc + wide.signExtend 64) else (cpuAdvance s 2).pc} := by
    change (if s.reg 10 ≠ 0 then {s with pc := s.pc + (111#8 +++ 0#1).signExtend 64}
      else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq];split <;> rfl
  rw [eq];exact ag


def testSeedLog (e : Setup) := [quiet e (beforeCopy e 64)]
theorem testSeed (ha : Admitted e m a) (h : Ready e (beforeCopy e 64) u s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : s.reg 10 ≠ 0 ↔ flag) :
    ∃ v t, Ready e (if flag then pc324 e else (beforeCopy e 66)) v t ∧
      Segment e u s v t (testSeedLog e) ∧ t.mem = s.mem ∧ Anchor e a t := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold beforeCopy;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : (beforeCopy e 64) % 2 = 0 := (by unfold beforeCopy;cases e.pr <;> decide)
    omega
  have rt : Retired u s 2 i102 := bnez102 h hp
  let t := {s with pc := start e + addr (if flag then pc324 e else (beforeCopy e 66))}
  have cpu : cpuStep s i102 = t := by
    change (if s.reg 10 ≠ 0 then {s with pc := s.pc + (111#8 +++ 0#1).signExtend 64}
      else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold beforeCopy pc324;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte]
      exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 2)
  obtain ⟨v,l,w⟩ := execute16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    (by unfold beforeCopy;cases e.pr <;> decide) i102 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode102 _ _ _ h.board) rt rfl cpu h.code
    (quiet e (beforeCopy e 64)) (Event.mk.injEq .. |>.mpr ⟨h.pc,base.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,⟨base.sp,base.state,base.ep,base.cache,base.out,base.k3,base.k4,base.k8,base.k27⟩⟩
theorem bnez118 (h : Ready e ((beforeCopy e 80)) u s) (pc : s.pc.toNat % 2 = 0) : Retired u s 2 i118 := by
  let next := setNextPC u (cpuAdvance s 2).pc
  let wide := (103#8 +++ 0#1).signExtend 13
  let exp := instruction.Make_instruction_B (.BTYPE (wide,zreg,.Regidx 10,.BNE))
  have expand : (executeSupported i118).run next = .ok (.ExecuteAs exp) next := by
    have hc : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := rfl
    simp [executeSupported,executeScalar,hc,zreg,sign_extend,Sail.BitVec.signExtend,exp,wide,i118,
      show (zero_extend 0#2 : BitVec 5) = 0#5 from rfl]
  obtain ⟨w,ret,bd,ag,sys⟩ := retireExpandedBranch u s h.agree h.board 2 i118 exp
    (decide (s.reg 10 ≠ 0)) (s.pc + wide.signExtend 64) expand (by
      have board := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
      have ex := run_BTYPE_BNE next s (h.agree.regs.next _) board 10 0 wide (by decide) pc
      simp only [decide_eq_true_eq]
      rw [show s.reg 0 = 0 from rfl] at ex
      exact ex)
  refine ⟨w,ret,bd,?_,sys⟩
  have eq : cpuStep s i118 = {s with pc := if decide (s.reg 10 ≠ 0) then (s.pc + wide.signExtend 64) else (cpuAdvance s 2).pc} := by
    change (if s.reg 10 ≠ 0 then {s with pc := s.pc + (103#8 +++ 0#1).signExtend 64}
      else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq];split <;> rfl
  rw [eq];exact ag


def testKeyLog (e : Setup) := [quiet e (beforeCopy e 80)]
theorem testKey (ha : Admitted e m a) (h : Ready e (beforeCopy e 80) u s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : s.reg 10 ≠ 0 ↔ flag) :
    ∃ v t, Ready e (if flag then pc324 e else (beforeCopy e 82)) v t ∧
      Segment e u s v t (testKeyLog e) ∧ t.mem = s.mem ∧ Anchor e a t := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold beforeCopy;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : (beforeCopy e 80) % 2 = 0 := (by unfold beforeCopy;cases e.pr <;> decide)
    omega
  have rt : Retired u s 2 i118 := bnez118 h hp
  let t := {s with pc := start e + addr (if flag then pc324 e else (beforeCopy e 82))}
  have cpu : cpuStep s i118 = t := by
    change (if s.reg 10 ≠ 0 then {s with pc := s.pc + (103#8 +++ 0#1).signExtend 64}
      else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold beforeCopy pc324;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte]
      exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 2)
  obtain ⟨v,l,w⟩ := execute16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    (by unfold beforeCopy;cases e.pr <;> decide) i118 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode118 _ _ _ h.board) rt rfl cpu h.code
    (quiet e (beforeCopy e 80)) (Event.mk.injEq .. |>.mpr ⟨h.pc,base.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,⟨base.sp,base.state,base.ep,base.cache,base.out,base.k3,base.k4,base.k8,base.k27⟩⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
