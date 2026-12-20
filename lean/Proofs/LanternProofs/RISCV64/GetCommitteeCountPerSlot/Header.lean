import LanternProofs.GetCommitteeCountPerSlot.Header
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Result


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
open lantern_can_builder_cover_bid (retireExpandedGpr retireGpr)
theorem run_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (d : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d ((imm ++ 0#12).signExtend 64)) := by
  dsimp only [executeSupported, executeScalar, Option.getD, execute_UTYPE, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]
  simp only [↓run_bind, ↓run_pure, run_writeGpr]


abbrev pc324 (e : Setup) := (if e.pr = .mainnet then 324 else 322)
abbrev pc328 (e : Setup) := (if e.pr = .mainnet then 328 else 324)
abbrev pc332 (e : Setup) := (if e.pr = .mainnet then 332 else 328)
abbrev pc334 (e : Setup) := (if e.pr = .mainnet then 334 else 330)
abbrev pc338 (e : Setup) := (if e.pr = .mainnet then 338 else 334)
abbrev pc340 (e : Setup) := (if e.pr = .mainnet then 340 else 336)
abbrev pc342 (e : Setup) := (if e.pr = .mainnet then 342 else 340)
abbrev pc346 (e : Setup) := (if e.pr = .mainnet then 346 else 344)
abbrev pc350 (e : Setup) := (if e.pr = .mainnet then 350 else 346)
abbrev pc354 (e : Setup) := (if e.pr = .mainnet then 354 else 350)
abbrev pc356 (e : Setup) := (if e.pr = .mainnet then 356 else 352)
abbrev pc360 (e : Setup) := (if e.pr = .mainnet then 360 else 356)
abbrev pc362 (e : Setup) := (if e.pr = .mainnet then 362 else 358)
abbrev pc366 (e : Setup) := (if e.pr = .mainnet then 366 else 362)
abbrev pc368 (e : Setup) := (if e.pr = .mainnet then 368 else 364)
abbrev pc372 (e : Setup) := (if e.pr = .mainnet then 372 else 368)

theorem exec324 (ha : Admitted e m a) (h : Ready e (pc324 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc328 e) v t ∧ Segment e u s v t [quiet e (pc324 e)] ∧
      Put s t 17 (addr (if e.pr = .mainnet then 524288 else 4096)) := by
  have dec := decode324 e.pr (deltas e.layout e.pr) u h.board
  cases hp : e.pr <;> rw [hp] at dec
  · rw [show pc328 e = pc324 e + 4 by unfold pc328 pc324;rw [hp];rfl]
    refine write32 ha h (by unfold pc324;rw [hp];decide) (by unfold pc324;rw [hp];decide) (i324 .mainnet)
      (by unfold pc324;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc324;rw [hp];exact dec) (retireGpr u s h.agree h.board 4 (i324 .mainnet) 17 _ (run_UTYPE_LUI ..)) rfl 17 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  · rw [show pc328 e = pc324 e + 2 by unfold pc328 pc324;rw [hp];rfl]
    refine write16 ha h (by unfold pc324;rw [hp];decide) (by unfold pc324;rw [hp];decide) (by unfold pc324;rw [hp];decide) (i324 .minimal)
      (by unfold pc324;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc324;rw [hp];exact dec) (retireExpandedGpr u s h.agree h.board 2 (i324 .minimal) (high 17 1) 17 _ rfl (run_UTYPE_LUI ..)) rfl 17 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec328 (ha : Admitted e m a) (h : Ready e (pc328 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc332 e) v t ∧ Segment e u s v t [quiet e (pc328 e)] ∧
      Put s t 17 (s.reg 17 + 304) := by
  have dec := decode328 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc332 e = pc328 e + 4 by unfold pc332 pc328;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc328;cases e.pr <;> decide) (by unfold pc328;cases e.pr <;> decide) i328
    (by unfold pc328;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireAddi u s h.agree h.board 17 17 304) rfl 17 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec332 (ha : Admitted e m a) (h : Ready e (pc332 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc334 e) v t ∧ Segment e u s v t [quiet e (pc332 e)] ∧
      Put s t 17 (s.reg 17 + s.reg 9) := by
  have dec := decode332 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc334 e = pc332 e + 2 by unfold pc334 pc332;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc332;cases e.pr <;> decide) (by unfold pc332;cases e.pr <;> decide) (by unfold pc332;cases e.pr <;> decide) i332
    (by unfold pc332;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCAdd u s h.agree h.board 17 9) rfl 17 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec338 (ha : Admitted e m a) (h : Ready e (pc338 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc340 e) v t ∧ Segment e u s v t [quiet e (pc338 e)] ∧
      Put s t 5 (1) := by
  have dec := decode338 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc340 e = pc338 e + 2 by unfold pc340 pc338;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc338;cases e.pr <;> decide) (by unfold pc338;cases e.pr <;> decide) (by unfold pc338;cases e.pr <;> decide) i338
    (by unfold pc338;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCLi u s h.agree h.board 5 1) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec340 (ha : Admitted e m a) (h : Ready e (pc340 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc342 e) v t ∧ Segment e u s v t [quiet e (pc340 e)] ∧
      Put s t 6 (addr (low e.pr)) := by
  have dec := decode340 e.pr (deltas e.layout e.pr) u h.board
  cases hp : e.pr <;> rw [hp] at dec
  · rw [show pc342 e = pc340 e + 2 by unfold pc342 pc340;rw [hp];rfl]
    refine write16 ha h (by unfold pc340;rw [hp];decide) (by unfold pc340;rw [hp];decide) (by unfold pc340;rw [hp];decide) (i340 .mainnet)
      (by unfold pc340;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc340;rw [hp];exact dec) (retireExpandedGpr u s h.agree h.board 2 (i340 .mainnet) (high 6 2) 6 _ rfl (run_UTYPE_LUI ..)) rfl 6 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  · rw [show pc342 e = pc340 e + 4 by unfold pc342 pc340;rw [hp];rfl]
    refine write32 ha h (by unfold pc340;rw [hp];decide) (by unfold pc340;rw [hp];decide) (i340 .minimal)
      (by unfold pc340;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc340;rw [hp];exact dec) (lantern_validator_room.retireAddi u s h.agree h.board 6 0 64) rfl 6 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec346 (ha : Admitted e m a) (h : Ready e (pc346 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc350 e) v t ∧ Segment e u s v t [quiet e (pc346 e)] ∧
      Put s t 17 (addr (if e.pr = .mainnet then 524288 else 4096)) := by
  have dec := decode346 e.pr (deltas e.layout e.pr) u h.board
  cases hp : e.pr <;> rw [hp] at dec
  · rw [show pc350 e = pc346 e + 4 by unfold pc350 pc346;rw [hp];rfl]
    refine write32 ha h (by unfold pc346;rw [hp];decide) (by unfold pc346;rw [hp];decide) (i346 .mainnet)
      (by unfold pc346;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc346;rw [hp];exact dec) (retireGpr u s h.agree h.board 4 (i346 .mainnet) 17 _ (run_UTYPE_LUI ..)) rfl 17 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  · rw [show pc350 e = pc346 e + 2 by unfold pc350 pc346;rw [hp];rfl]
    refine write16 ha h (by unfold pc346;rw [hp];decide) (by unfold pc346;rw [hp];decide) (by unfold pc346;rw [hp];decide) (i346 .minimal)
      (by unfold pc346;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc346;rw [hp];exact dec) (retireExpandedGpr u s h.agree h.board 2 (i346 .minimal) (high 17 1) 17 _ rfl (run_UTYPE_LUI ..)) rfl 17 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec350 (ha : Admitted e m a) (h : Ready e (pc350 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc354 e) v t ∧ Segment e u s v t [quiet e (pc350 e)] ∧
      Put s t 17 (s.reg 17 + 296) := by
  have dec := decode350 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc354 e = pc350 e + 4 by unfold pc354 pc350;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc350;cases e.pr <;> decide) (by unfold pc350;cases e.pr <;> decide) i350
    (by unfold pc350;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireAddi u s h.agree h.board 17 17 296) rfl 17 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec354 (ha : Admitted e m a) (h : Ready e (pc354 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc356 e) v t ∧ Segment e u s v t [quiet e (pc354 e)] ∧
      Put s t 17 (s.reg 17 + s.reg 9) := by
  have dec := decode354 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc356 e = pc354 e + 2 by unfold pc356 pc354;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc354;cases e.pr <;> decide) (by unfold pc354;cases e.pr <;> decide) (by unfold pc354;cases e.pr <;> decide) i354
    (by unfold pc354;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCAdd u s h.agree h.board 17 9) rfl 17 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec360 (ha : Admitted e m a) (h : Ready e (pc360 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc362 e) v t ∧ Segment e u s v t [quiet e (pc360 e)] ∧
      Put s t 14 (s.reg 14 + s.reg 9) := by
  have dec := decode360 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc362 e = pc360 e + 2 by unfold pc362 pc360;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc360;cases e.pr <;> decide) (by unfold pc360;cases e.pr <;> decide) (by unfold pc360;cases e.pr <;> decide) i360
    (by unfold pc360;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCAdd u s h.agree h.board 14 9) rfl 14 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec366 (ha : Admitted e m a) (h : Ready e (pc366 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc368 e) v t ∧ Segment e u s v t [quiet e (pc366 e)] ∧
      Put s t 5 (0) := by
  have dec := decode366 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc368 e = pc366 e + 2 by unfold pc368 pc366;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc366;cases e.pr <;> decide) (by unfold pc366;cases e.pr <;> decide) (by unfold pc366;cases e.pr <;> decide) i366
    (by unfold pc366;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCLi u s h.agree h.board 5 0) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec368 (ha : Admitted e m a) (h : Ready e (pc368 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc372 e) v t ∧ Segment e u s v t [quiet e (pc368 e)] ∧
      Put s t 28 (addr (cutoff e.pr)) := by
  have dec := decode368 e.pr (deltas e.layout e.pr) u h.board
  cases hp : e.pr <;> rw [hp] at dec
  · rw [show pc372 e = pc368 e + 4 by unfold pc372 pc368;rw [hp];rfl]
    refine write32 ha h (by unfold pc368;rw [hp];decide) (by unfold pc368;rw [hp];decide) (i368 .mainnet)
      (by unfold pc368;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc368;rw [hp];exact dec) (retireGpr u s h.agree h.board 4 (i368 .mainnet) 28 _ (run_UTYPE_LUI ..)) rfl 28 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  · rw [show pc372 e = pc368 e + 4 by unfold pc372 pc368;rw [hp];rfl]
    refine write32 ha h (by unfold pc368;rw [hp];decide) (by unfold pc368;rw [hp];decide) (i368 .minimal)
      (by unfold pc368;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc368;rw [hp];exact dec) (lantern_validator_room.retireAddi u s h.agree h.board 28 0 128) rfl 28 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
