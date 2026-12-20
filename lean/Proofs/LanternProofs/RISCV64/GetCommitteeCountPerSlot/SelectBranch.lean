import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.SelectOps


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



attribute [local irreducible] selected stride Lantern.Reference.GetCommitteeCountPerSlot.row
theorem beqz (h : Ready e (pc316 e) u s) (pc : s.pc.toNat % 2 = 0) : Retired u s 2 i316 := by
  let next := setNextPC u (cpuAdvance s 2).pc
  let wide := (4#8 +++ 0#1).signExtend 13
  let exp := instruction.Make_instruction_B (.BTYPE (wide,zreg,.Regidx 10,.BEQ))
  have expand : (executeSupported i316).run next = .ok (.ExecuteAs exp) next := by
    have hc : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := rfl
    simp [executeSupported,executeScalar,hc,zreg,sign_extend,Sail.BitVec.signExtend,exp,wide,i316,
      show (zero_extend 0#2 : BitVec 5) = 0#5 from rfl]
  obtain ⟨w,ret,bd,ag,sys⟩ := retireExpandedBranch u s h.agree h.board 2 i316 exp
    (decide (s.reg 10 = 0)) (s.pc + wide.signExtend 64) expand (by
      have board := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
      have ex := run_BTYPE_BEQ next s (h.agree.regs.next _) board 10 0 wide (by decide) pc
      simp only [decide_eq_true_eq]
      rw [show s.reg 0 = 0 from rfl] at ex
      exact ex)
  refine ⟨w,ret,bd,?_,sys⟩
  have eq : cpuStep s i316 = {s with pc := if decide (s.reg 10 = 0) then (s.pc + wide.signExtend 64) else (cpuAdvance s 2).pc} := by
    change (if s.reg 10 = 0 then {s with pc := s.pc + (4#8 +++ 0#1).signExtend 64}
      else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq];split <;> rfl
  rw [eq];exact ag

theorem jump316 (ha : Admitted e m a) (h : Ready e (pc316 e) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : s.reg 10 = 0 ↔ flag) :
    ∃ v t, Ready e (if flag then pc324 e else pc318 e) v t ∧
      Segment e u s v t [quiet e (pc316 e)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pc316;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : pc316 e % 2 = 0 := by unfold pc316;cases e.pr <;> decide
    omega
  have rt := beqz h hp
  let t := {s with pc := start e + addr (if flag then pc324 e else pc318 e)}
  have cpu : cpuStep s i316 = t := by
    change (if s.reg 10 = 0 then {s with pc := s.pc + (4#8 +++ 0#1).signExtend 64} else cpuAdvance s 2) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold pc316 pc324;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte]
      rw [show pc318 e = pc316 e+2 by unfold pc318 pc316;cases e.pr <;> rfl]
      exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 2)
  have dec := decode316 e.pr (deltas e.layout e.pr) u h.board
  obtain ⟨v,l,w⟩ := execute16 ha h (by unfold pc316;cases e.pr <;> decide) (by unfold pc316;cases e.pr <;> decide)
    (by unfold pc316;cases e.pr <;> decide) _ (by unfold pc316;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (pc316 e)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩



theorem jump322 (ha : Admitted e m a) (h : Ready e (pc322 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pos e 30) v t ∧ Segment e u s v t [quiet e (pc322 e)] ∧
      t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pc322;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : pc322 e % 2 = 0 := by unfold pc322;cases e.pr <;> decide
    omega
  have rt : Retired u s 2 (i322 e.pr) := by
    cases e.pr
    · exact lantern_zero_deltas.retireCJump u s h.agree h.board 40 hp
    · exact lantern_zero_deltas.retireCJump u s h.agree h.board 39 hp
  let t := {s with pc := start e + addr (pos e 30)}
  have cpu : cpuStep s (i322 e.pr) = t := by
    have jmp : s.pc + (if e.pr = .mainnet then 80 else 78) = start e + addr (pos e 30) := by
      rw [h.pc,BitVec.add_assoc];unfold pc322 pos;cases e.pr <;> rfl
    unfold t
    rw [← jmp]
    cases e.pr <;> rfl
  obtain ⟨v,l,w⟩ := execute16 ha h (by unfold pc322;cases e.pr <;> decide)
    (by unfold pc322;cases e.pr <;> decide) (by unfold pc322;cases e.pr <;> decide)
    _ (by unfold pc322;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (decode322 _ _ _ h.board) rt (by cases e.pr <;> rfl) cpu h.code (quiet e (pc322 e))
    (by cases e.pr <;> exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩

theorem exec282 (ha : Admitted e m a) (h : Ready e (pc282 e) u s) (sp : s.reg 2 = addr (frame e))
    (fit : Fits p 8) (al : p % 8 = 0) (perm : ∀ t, Within p 8 t → ramWindowPred t 1 = true)
    (ptr : s.reg 5 + 120 = addr p) (val : u64At s.mem p = n) :
    ∃ v t, Ready e (pc286 e) v t ∧ Segment e u s v t [rwEvent e (pc282 e) false p 8] ∧
      Put s t 6 (addr n) := by
  rw [← val,show pc286 e = pc282 e + 4 by unfold pc286 pc282;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc282;cases e.pr <;> decide) (by unfold pc282;cases e.pr <;> decide)
    6 (by decide) 5 120 (by unfold pc282;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode282 _ _ _ h.board) p fit al perm ptr

theorem exec286 (ha : Admitted e m a) (h : Ready e (pc286 e) u s) (sp : s.reg 2 = addr (frame e))
    (fit : Fits p 8) (al : p % 8 = 0) (perm : ∀ t, Within p 8 t → ramWindowPred t 1 = true)
    (ptr : s.reg 5 + 128 = addr p) (val : u64At s.mem p = n) :
    ∃ v t, Ready e (pc290 e) v t ∧ Segment e u s v t [rwEvent e (pc286 e) false p 8] ∧
      Put s t 7 (addr n) := by
  rw [← val,show pc290 e = pc286 e + 4 by unfold pc290 pc286;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc286;cases e.pr <;> decide) (by unfold pc286;cases e.pr <;> decide)
    7 (by decide) 5 128 (by unfold pc286;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode286 _ _ _ h.board) p fit al perm ptr

theorem exec290 (ha : Admitted e m a) (h : Ready e (pc290 e) u s) (sp : s.reg 2 = addr (frame e))
    (fit : Fits p 8) (al : p % 8 = 0) (perm : ∀ t, Within p 8 t → ramWindowPred t 1 = true)
    (ptr : s.reg 5 + 136 = addr p) (val : u64At s.mem p = n) :
    ∃ v t, Ready e (pc294 e) v t ∧ Segment e u s v t [rwEvent e (pc290 e) false p 8] ∧
      Put s t 28 (addr n) := by
  rw [← val,show pc294 e = pc290 e + 4 by unfold pc294 pc290;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc290;cases e.pr <;> decide) (by unfold pc290;cases e.pr <;> decide)
    28 (by decide) 5 136 (by unfold pc290;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode290 _ _ _ h.board) p fit al perm ptr

theorem exec318 (ha : Admitted e m a) (h : Ready e (pc318 e) u s) (sp : s.reg 2 = addr (frame e))
    (fit : Fits p 8) (al : p % 8 = 0) (perm : ∀ t, Within p 8 t → ramWindowPred t 1 = true)
    (ptr : s.reg 10 + 16 = addr p) (val : u64At s.mem p = n) :
    ∃ v t, Ready e (pc322 e) v t ∧ Segment e u s v t [rwEvent e (pc318 e) false p 8] ∧
      Put s t 5 (addr n) := by
  rw [← val,show pc322 e = pc318 e + 4 by unfold pc322 pc318;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc318;cases e.pr <;> decide) (by unfold pc318;cases e.pr <;> decide)
    5 (by decide) 10 16 (by unfold pc318;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode318 _ _ _ h.board) p fit al perm ptr

theorem mask (x : Addr) : (0 : Addr) - (if 0 < (x+1).toNat then 1 else 0) =
    if x = -1 then 0 else -1 := by split <;> split <;> bv_omega

theorem masked (x y : Addr) : y &&& (if x = -1 then 0 else -1) =
    if x = -1 then 0 else y := by
  split
  · exact BitVec.and_zero
  · exact BitVec.and_allOnes

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
