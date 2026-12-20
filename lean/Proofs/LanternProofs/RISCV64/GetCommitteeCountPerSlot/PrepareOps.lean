import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.CopyKey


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

open ForkDataRoot (Put)
abbrev beforeCopy (e : Setup) (j : Nat) := (if e.pr = .mainnet then 38 else 36) + j

theorem exec24 (ha : Admitted e m a) (h : Ready e 24 u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (24+2) v t ∧ Segment e u s v t [quiet e 24] ∧
      Put s t 9 (s.reg 10) := by
  exact write16 ha h (by cases e.pr <;> decide) (by cases e.pr <;> decide) (by cases e.pr <;> decide) i24
    (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode24 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 9 10) rfl 9 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec26 (ha : Admitted e m a) (h : Ready e 26 u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (26+2) v t ∧ Segment e u s v t [quiet e 26] ∧
      Put s t 18 (s.reg 11) := by
  exact write16 ha h (by cases e.pr <;> decide) (by cases e.pr <;> decide) (by cases e.pr <;> decide) i26
    (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode26 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 18 11) rfl 18 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec28 (ha : Admitted e m a) (h : Ready e 28 u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (28+2) v t ∧ Segment e u s v t [quiet e 28] ∧
      Put s t 22 (s.reg 12) := by
  exact write16 ha h (by cases e.pr <;> decide) (by cases e.pr <;> decide) (by cases e.pr <;> decide) i28
    (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode28 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 22 12) rfl 22 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec30 (ha : Admitted e m a) (h : Ready e 30 u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (30+2) v t ∧ Segment e u s v t [quiet e 30] ∧
      Put s t 19 (s.reg 13) := by
  exact write16 ha h (by cases e.pr <;> decide) (by cases e.pr <;> decide) (by cases e.pr <;> decide) i30
    (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode30 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 19 13) rfl 19 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec32 (ha : Admitted e m a) (h : Ready e 32 u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (32+2) v t ∧ Segment e u s v t [quiet e 32] ∧
      Put s t 20 (s.reg 14) := by
  exact write16 ha h (by cases e.pr <;> decide) (by cases e.pr <;> decide) (by cases e.pr <;> decide) i32
    (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode32 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 20 14) rfl 20 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec48 (ha : Admitted e m a) (h : Ready e (beforeCopy e 10) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 10)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 10)] ∧
      Put s t 5 (s.reg 5 <<< (3 : Nat)) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i48
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode48 _ _ _ h.board)
    (lantern_seen_size.retireCSll u s h.agree h.board 5 3) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec50 (ha : Admitted e m a) (h : Ready e (beforeCopy e 12) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 12)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 12)] ∧
      Put s t 5 (s.reg 5 + 24) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i50
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode50 _ _ _ h.board)
    (lantern_seen_size.retireCAddi u s h.agree h.board 5 24) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec52 (ha : Admitted e m a) (h : Ready e (beforeCopy e 14) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 14)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 14)] ∧
      Put s t 6 (1) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i52
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode52 _ _ _ h.board)
    (lantern_seen_size.retireCLi u s h.agree h.board 6 1) rfl 6 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec62 (ha : Admitted e m a) (h : Ready e (beforeCopy e 24) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 24)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 24)] ∧
      Put s t 5 (s.reg 5 + s.reg 6) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i62
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode62 _ _ _ h.board)
    (lantern_seen_size.retireCAdd u s h.agree h.board 5 6) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec76 (ha : Admitted e m a) (h : Ready e (beforeCopy e 38) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 38)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 38)] ∧
      Put s t 10 (s.reg 9) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i76
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode76 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 10 9) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec78 (ha : Admitted e m a) (h : Ready e (beforeCopy e 40) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 40)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 40)] ∧
      Put s t 11 (s.reg 18) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i78
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode78 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 11 18) rfl 11 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec80 (ha : Admitted e m a) (h : Ready e (beforeCopy e 42) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 42)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 42)] ∧
      Put s t 12 (s.reg 2) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i80
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode80 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 12 2) rfl 12 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec82 (ha : Admitted e m a) (h : Ready e (beforeCopy e 44) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 44)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 44)] ∧
      Put s t 5 (1) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i82
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode82 _ _ _ h.board)
    (lantern_seen_size.retireCLi u s h.agree h.board 5 1) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec88 (ha : Admitted e m a) (h : Ready e (beforeCopy e 50) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 50)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 50)] ∧
      Put s t 13 (s.reg 12) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i88
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode88 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 13 12) rfl 13 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec90 (ha : Admitted e m a) (h : Ready e (beforeCopy e 52) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 52)+4) v t ∧ Segment e u s v t [quiet e (beforeCopy e 52)] ∧
      Put s t 12 (s.reg 12 + 32) := by
  exact write32 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)  i90
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode90 _ _ _ h.board)
    (lantern_validator_room.retireAddi u s h.agree h.board 12 12 32) rfl 12 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec104 (ha : Admitted e m a) (h : Ready e (beforeCopy e 66) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 66)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 66)] ∧
      Put s t 10 (s.reg 9) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i104
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode104 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 10 9) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec106 (ha : Admitted e m a) (h : Ready e (beforeCopy e 68) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 68)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 68)] ∧
      Put s t 11 (s.reg 18) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i106
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode106 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 11 18) rfl 11 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec108 (ha : Admitted e m a) (h : Ready e (beforeCopy e 70) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 70)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 70)] ∧
      Put s t 12 (s.reg 2) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i108
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode108 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 12 2) rfl 12 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec120 (ha : Admitted e m a) (h : Ready e (beforeCopy e 82) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 82)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 82)] ∧
      Put s t 10 (s.reg 22) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i120
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode120 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 10 22) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec126 (ha : Admitted e m a) (h : Ready e (beforeCopy e 88) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 88)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 88)] ∧
      Put s t 12 (s.reg 2) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i126
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode126 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 12 2) rfl 12 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec128 (ha : Admitted e m a) (h : Ready e (beforeCopy e 90) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 90)+4) v t ∧ Segment e u s v t [quiet e (beforeCopy e 90)] ∧
      Put s t 5 (s.reg 2 + 96) := by
  exact write32 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)  i128
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode128 _ _ _ h.board)
    (lantern_validator_room.retireAddi u s h.agree h.board 5 2 96) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec132 (ha : Admitted e m a) (h : Ready e (beforeCopy e 94) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 94)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 94)] ∧
      Put s t 6 (1) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i132
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode132 _ _ _ h.board)
    (lantern_seen_size.retireCLi u s h.agree h.board 6 1) rfl 6 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec142 (ha : Admitted e m a) (h : Ready e (beforeCopy e 104) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 104)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 104)] ∧
      Put s t 6 (4) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i142
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode142 _ _ _ h.board)
    (lantern_seen_size.retireCLi u s h.agree h.board 6 4) rfl 6 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec248 (ha : Admitted e m a) (h : Ready e (beforeCopy e 210) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 210)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 210)] ∧
      Put s t 6 (s.reg 6 <<< (3 : Nat)) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i248
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode248 _ _ _ h.board)
    (lantern_seen_size.retireCSll u s h.agree h.board 6 3) rfl 6 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec250 (ha : Admitted e m a) (h : Ready e (beforeCopy e 212) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 212)+4) v t ∧ Segment e u s v t [quiet e (beforeCopy e 212)] ∧
      Put s t 6 (s.reg 6 + 152) := by
  exact write32 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)  i250
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode250 _ _ _ h.board)
    (lantern_validator_room.retireAddi u s h.agree h.board 6 6 152) rfl 6 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec258 (ha : Admitted e m a) (h : Ready e (beforeCopy e 220) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 220)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 220)] ∧
      Put s t 10 (s.reg 10 + 24) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i258
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode258 _ _ _ h.board)
    (lantern_seen_size.retireCAddi u s h.agree h.board 10 24) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec264 (ha : Admitted e m a) (h : Ready e (beforeCopy e 226) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 226)+2) v t ∧ Segment e u s v t [quiet e (beforeCopy e 226)] ∧
      Put s t 11 (s.reg 5) := by
  exact write16 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) i264
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode264 _ _ _ h.board)
    (lantern_seen_size.retireCMv u s h.agree h.board 11 5) rfl 11 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec266 (ha : Admitted e m a) (h : Ready e (beforeCopy e 228) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e ((beforeCopy e 228)+4) v t ∧ Segment e u s v t [quiet e (beforeCopy e 228)] ∧
      Put s t 12 (s.reg 5 + 128) := by
  exact write32 ha h (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)  i266
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode266 _ _ _ h.board)
    (lantern_validator_room.retireAddi u s h.agree h.board 12 5 128) rfl 12 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
