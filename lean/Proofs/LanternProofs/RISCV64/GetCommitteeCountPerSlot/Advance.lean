import LanternProofs.RISCV64.lantern_can_builder_cover_bid.System
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Lap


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

open lantern_can_builder_cover_bid (retireExpandedKeepsSystem)
private theorem expandedBranchKeepsSystem {m m' : SailMachine} {s : CPU} {n : Nat} {i expanded : instruction}
    (h : StateAgrees ramWindowPred m s) (taken : Bool) (target : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' := by
  cases taken
  · exact retireExpandedKeepsSystem h hx he (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC _ _)
  · exact retireExpandedKeepsSystem h hx he (lookup_setNextPC _ _) hr
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retireExpandedBranch (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i expanded : instruction) (taken : Bool) (target : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' { s with pc := if taken then target else (cpuAdvance s n).pc } ∧
      SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_branch_expanded m s agree board n i expanded taken target hx he
  exact ⟨m', hr, hb, ha, expandedBranchKeepsSystem agree taken target hx he hr⟩


theorem bnez (h : Ready e (pos e 28) u s) (pc : s.pc.toNat % 2 = 0) : Retired u s 2 i400 := by
  let next := setNextPC u (cpuAdvance s 2).pc
  let wide := (242#8 +++ 0#1).signExtend 13
  let exp := instruction.Make_instruction_B (.BTYPE (wide,zreg,.Regidx 15,.BNE))
  have expand : (executeSupported i400).run next = .ok (.ExecuteAs exp) next := by
    have hc : creg2reg_idx (.Cregidx 7#3) = .Regidx 15#5 := rfl
    simp [executeSupported,executeScalar,hc,zreg,sign_extend,Sail.BitVec.signExtend,exp,wide,i400,
      show (zero_extend 0#2 : BitVec 5) = 0#5 from rfl]
  obtain ⟨w,ret,bd,ag,sys⟩ := retireExpandedBranch u s h.agree h.board 2 i400 exp
    (decide (s.reg 15 ≠ 0)) (s.pc + wide.signExtend 64) expand (by
      have board := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
      have ex := run_BTYPE_BNE next s (h.agree.regs.next _) board 15 0 wide (by decide) pc
      simp only [decide_eq_true_eq]
      rw [show s.reg 0 = 0 from rfl] at ex
      exact ex)
  refine ⟨w,ret,bd,?_,sys⟩
  have eq : cpuStep s i400 = {s with pc := if decide (s.reg 15 ≠ 0) then (s.pc + wide.signExtend 64) else (cpuAdvance s 2).pc} := by
    change (if s.reg 15 ≠ 0 then {s with pc := s.pc + (242#8 +++ 0#1).signExtend 64}
      else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq];split <;> rfl
  rw [eq];exact ag

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

theorem jump380 (ha : Admitted e m a) (h : Ready e (pos e 8) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : (s.reg 13).toNat < (s.reg 6).toNat ↔ flag) :
    ∃ v t, Ready e (if flag then pos e 22 else pos e 12) v t ∧
      Segment e u s v t [quiet e (pos e 8)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pos;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : pos e 8 % 2 = 0 := by unfold pos;cases e.pr <;> decide
    omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 6 14 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s 4 i380 := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s i380 =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 6 14 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (14#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 6).toNat then s.pc + (14#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then pos e 22 else pos e 12)}
  have cpu : cpuStep s i380 = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (14#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold pos;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  have dec := decode380 e.pr (deltas e.layout e.pr) u h.board
  rw [← show pos e 8 = (if e.pr = .mainnet then 380 else 376) by unfold pos;cases e.pr <;> rfl] at dec
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    _ (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (pos e 8)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩

theorem jump384 (ha : Admitted e m a) (h : Ready e (pos e 12) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : (s.reg 7).toNat ≤ (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e (if flag then pos e 22 else pos e 16) v t ∧
      Segment e u s v t [quiet e (pos e 12)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pos;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : pos e 12 % 2 = 0 := by unfold pos;cases e.pr <;> decide
    omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 13 7 10 (by decide) hp
  have rt : Retired u s 4 i384 := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s i384 =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 7 10 .BGEU) := by
      change (if decide ((s.reg 7).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + (10#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat ≤ (s.reg 13).toNat then s.pc + (10#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then pos e 22 else pos e 16)}
  have cpu : cpuStep s i384 = t := by
    change (if decide ((s.reg 7).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + (10#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold pos;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  have dec := decode384 e.pr (deltas e.layout e.pr) u h.board
  rw [← show pos e 12 = (if e.pr = .mainnet then 384 else 380) by unfold pos;cases e.pr <;> rfl] at dec
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    _ (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (pos e 12)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩

theorem jump390 (ha : Admitted e m a) (h : Ready e (pos e 18) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : (s.reg 28).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e (if flag then pos e 30 else pos e 22) v t ∧
      Segment e u s v t [quiet e (pos e 18)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pos;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : pos e 18 % 2 = 0 := by unfold pos;cases e.pr <;> decide
    omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 28 12 (by decide) hp
  have rt : Retired u s 4 i390 := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s i390 =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 28 12 .BGEU) := by
      change (if decide ((s.reg 28).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 28).toNat ≤ (s.reg 5).toNat then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then pos e 30 else pos e 22)}
  have cpu : cpuStep s i390 = t := by
    change (if decide ((s.reg 28).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold pos;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  have dec := decode390 e.pr (deltas e.layout e.pr) u h.board
  rw [← show pos e 18 = (if e.pr = .mainnet then 390 else 386) by unfold pos;cases e.pr <;> rfl] at dec
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    _ (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (pos e 18)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩

theorem jump400 (ha : Admitted e m a) (h : Ready e (pos e 28) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : s.reg 15 ≠ 0 ↔ flag) :
    ∃ v t, Ready e (if flag then pos e 0 else pos e 30) v t ∧
      Segment e u s v t [quiet e (pos e 28)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pos;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : pos e 28 % 2 = 0 := by unfold pos;cases e.pr <;> decide
    omega
  have rt := bnez h hp
  let t := {s with pc := start e + addr (if flag then pos e 0 else pos e 30)}
  have cpu : cpuStep s i400 = t := by
    change (if s.reg 15 ≠ 0 then {s with pc := s.pc + (242#8 +++ 0#1).signExtend 64} else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold pos;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 2)
  have dec := decode400 e.pr (deltas e.layout e.pr) u h.board
  rw [← show pos e 28 = (if e.pr = .mainnet then 400 else 396) by unfold pos;cases e.pr <;> rfl] at dec
  obtain ⟨v,l,w⟩ := execute16 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) _ (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (pos e 28)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
