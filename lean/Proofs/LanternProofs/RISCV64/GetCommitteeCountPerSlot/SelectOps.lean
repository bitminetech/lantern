import LanternProofs.RISCV64.BuilderPaymentQuorum.Arithmetic
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Scalar
import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Fallback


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
abbrev pc278 (e : Setup) := if e.pr = .mainnet then 278 else 276
abbrev pc282 (e : Setup) := if e.pr = .mainnet then 282 else 280
abbrev pc286 (e : Setup) := if e.pr = .mainnet then 286 else 284
abbrev pc290 (e : Setup) := if e.pr = .mainnet then 290 else 288
abbrev pc294 (e : Setup) := if e.pr = .mainnet then 294 else 292
abbrev pc298 (e : Setup) := if e.pr = .mainnet then 298 else 296
abbrev pc302 (e : Setup) := if e.pr = .mainnet then 302 else 300
abbrev pc304 (e : Setup) := if e.pr = .mainnet then 304 else 302
abbrev pc308 (e : Setup) := if e.pr = .mainnet then 308 else 306
abbrev pc312 (e : Setup) := if e.pr = .mainnet then 312 else 310
abbrev pc316 (e : Setup) := if e.pr = .mainnet then 316 else 314
abbrev pc318 (e : Setup) := if e.pr = .mainnet then 318 else 316
abbrev pc322 (e : Setup) := if e.pr = .mainnet then 322 else 320

theorem exec278 (ha : Admitted e m a) (h : Ready e (pc278 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc282 e) v t ∧ Segment e u s v t [quiet e (pc278 e)] ∧
      Put s t 5 (s.reg 2 + 96) := by
  have dec := decode278 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc282 e = pc278 e + 4 by unfold pc282 pc278;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc278;cases e.pr <;> decide) (by unfold pc278;cases e.pr <;> decide) i278
    (by unfold pc278;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireAddi u s h.agree h.board 5 2 96) rfl 5 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec294 (ha : Admitted e m a) (h : Ready e (pc294 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc298 e) v t ∧ Segment e u s v t [quiet e (pc294 e)] ∧
      Put s t 6 (s.reg 6 * s.reg 7) := by
  have dec := decode294 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc298 e = pc294 e + 4 by unfold pc298 pc294;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc294;cases e.pr <;> decide) (by unfold pc294;cases e.pr <;> decide) i294
    (by unfold pc294;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireMultiply u s h.agree h.board 6 6 7 mulOp) rfl 6 (by decide) _ (by
      change cpuPut (cpuAdvance s 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s.reg 6) (s.reg 7) .Low) = _
      rw [BuilderPaymentQuorum.mult_signed_low];apply congrArg (cpuPut (cpuAdvance s 4) 6)
      apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_mod])
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec298 (ha : Admitted e m a) (h : Ready e (pc298 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc302 e) v t ∧ Segment e u s v t [quiet e (pc298 e)] ∧
      Put s t 10 (s.reg 28 + s.reg 6) := by
  have dec := decode298 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc302 e = pc298 e + 4 by unfold pc302 pc298;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc298;cases e.pr <;> decide) (by unfold pc298;cases e.pr <;> decide) i298
    (by unfold pc298;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireAdd u s h.agree h.board 10 28 6) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec302 (ha : Admitted e m a) (h : Ready e (pc302 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc304 e) v t ∧ Segment e u s v t [quiet e (pc302 e)] ∧
      Put s t 7 (s.reg 7 + 1) := by
  have dec := decode302 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc304 e = pc302 e + 2 by unfold pc304 pc302;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc302;cases e.pr <;> decide) (by unfold pc302;cases e.pr <;> decide) (by unfold pc302;cases e.pr <;> decide) i302
    (by unfold pc302;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCAddi u s h.agree h.board 7 1) rfl 7 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec304 (ha : Admitted e m a) (h : Ready e (pc304 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc308 e) v t ∧ Segment e u s v t [quiet e (pc304 e)] ∧
      Put s t 7 (if (s.reg 0).toNat < (s.reg 7).toNat then 1 else 0) := by
  have dec := decode304 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc308 e = pc304 e + 4 by unfold pc308 pc304;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc304;cases e.pr <;> decide) (by unfold pc304;cases e.pr <;> decide) i304
    (by unfold pc304;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_can_builder_cover_bid.retireSltu u s h.board h.agree 0 7 7) rfl 7 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec308 (ha : Admitted e m a) (h : Ready e (pc308 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc312 e) v t ∧ Segment e u s v t [quiet e (pc308 e)] ∧
      Put s t 7 (s.reg 0 - s.reg 7) := by
  have dec := decode308 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc312 e = pc308 e + 4 by unfold pc312 pc308;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc308;cases e.pr <;> decide) (by unfold pc308;cases e.pr <;> decide) i308
    (by unfold pc308;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireSub u s h.agree h.board 7 0 7) rfl 7 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec312 (ha : Admitted e m a) (h : Ready e (pc312 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc316 e) v t ∧ Segment e u s v t [quiet e (pc312 e)] ∧
      Put s t 10 (s.reg 10 &&& s.reg 7) := by
  have dec := decode312 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc316 e = pc312 e + 4 by unfold pc316 pc312;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc312;cases e.pr <;> decide) (by unfold pc312;cases e.pr <;> decide) i312
    (by unfold pc312;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireAnd u s h.agree h.board 10 10 7) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
