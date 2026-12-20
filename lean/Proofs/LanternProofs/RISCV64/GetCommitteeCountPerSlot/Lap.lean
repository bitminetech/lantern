import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Basic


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
set_option maxHeartbeats 5000000
attribute [local irreducible] seed count tally total cursor answer
def beginAt (pr : Preset) := if pr = .mainnet then 372 else 368
abbrev pos (e : Setup) (off : Nat) := beginAt e.pr + off

def lapLog (e : Setup) (x : Lap) : List Event :=
  [rwEvent e (pos e 0) false (x.ptr+104) 8,rwEvent e (pos e 4) false (x.ptr+112) 8,
    quiet e (pos e 8)] ++
  (if x.started then [quiet e (pos e 12)] else []) ++
  (if x.active then [quiet e (pos e 16),quiet e (pos e 18)] else []) ++
  if x.saturated then [] else [quiet e (pos e 22),quiet e (pos e 26),quiet e (pos e 28)]

theorem lapCost (e : Setup) (x : Lap) : (lapLog e x).length ≤ 10 := by
  unfold lapLog
  split_ifs <;> simp

theorem routeCost (e : Setup) (sc : Scanning m a i) :
    ((route m a i).flatMap (lapLog e)).length ≤ 10*(total m a - i) :=
  route_cost sc _ fun _ _ => lapCost _ _


open ForkDataRoot (Put)

theorem scanRead (ha : Admitted e m a) (he : Entry m a)
    (sc : Scanning m a j) (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ length e.pr)
    (sp : s.reg 2 = addr (frame e)) (same : Before (stack e.env) m s.mem)
    (ptr : s.reg 14 = addr (cursor m a j))
    (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (off : Nat) (al : off%8 = 0) (limit : off+8 ≤ 128)
    (imm : BitVec 12) (ext : imm.signExtend 64 = addr off)
    (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = false)
    (dec : Dec32 e.pr (deltas e.layout e.pr) u i (readAt d 14 imm)) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false (cursor m a j+off) 8] ∧
      Put s t d (addr (u64At m (cursor m a j+off))) := by
  have loc := cursorRoom he sc.index
  have fit := he.stateFit
  have eq := sameWord (x := cursor m a j+off) (same.state (space ha) he) (by omega) (by omega)
  rw [← eq]
  refine load8 ha h sp even lim d hd 14 imm wide dec _ (by unfold Fits at *;omega) (by omega) ?_ ?_
  · intro q hq
    apply ha.entry.readPerm q
    left;unfold Within at *;omega
  · rw [ptr,ext,← BitVec.ofNat_add]

theorem exec388 (ha : Admitted e m a) (h : Ready e (pos e 16) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pos e 18) v t ∧ Segment e u s v t [quiet e (pos e 16)] ∧
      Put s t 5 (s.reg 5 + 1) := by
  apply write16 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) i388 (by unfold pos;cases e.pr <;>
      (simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])) ?_ ?_ rfl 5 (by decide) _ rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩
  · have dec := decode388 e.pr (deltas e.layout e.pr) u h.board
    rw [show pos e 16 = (if e.pr = .mainnet then 388 else 384) by unfold pos;cases e.pr <;> rfl]
    exact dec
  · exact lantern_seen_size.retireCAddi u s h.agree h.board 5 1

theorem exec398 (ha : Admitted e m a) (h : Ready e (pos e 26) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pos e 28) v t ∧ Segment e u s v t [quiet e (pos e 26)] ∧
      Put s t 15 (s.reg 15 + 0xffffffffffffffff) := by
  apply write16 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) i398 (by unfold pos;cases e.pr <;>
      (simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])) ?_ ?_ rfl 15 (by decide) _ rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩
  · have dec := decode398 e.pr (deltas e.layout e.pr) u h.board
    rw [show pos e 26 = (if e.pr = .mainnet then 398 else 394) by unfold pos;cases e.pr <;> rfl]
    exact dec
  · exact lantern_seen_size.retireCAddi u s h.agree h.board 15 63

theorem exec394 (ha : Admitted e m a) (h : Ready e (pos e 22) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pos e 26) v t ∧ Segment e u s v t [quiet e (pos e 22)] ∧
      Put s t 14 (s.reg 14 + 128) := by
  apply write32 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    i394 (by unfold pos;cases e.pr <;>
      (simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])) ?_ ?_ rfl 14 (by decide) _ rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩
  · have dec := decode394 e.pr (deltas e.layout e.pr) u h.board
    rw [show pos e 22 = (if e.pr = .mainnet then 394 else 390) by unfold pos;cases e.pr <;> rfl]
    exact dec
  · exact lantern_validator_room.retireAddi u s h.agree h.board 14 14 128


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
