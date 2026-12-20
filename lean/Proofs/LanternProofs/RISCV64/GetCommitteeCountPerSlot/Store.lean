import LanternProofs.GetCommitteeCountPerSlot.Draft
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Lookup
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Trip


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


theorem stackFit (ha : Admitted e m a) (_lo : frame e ≤ p) (hi : p+n ≤ frame e+336) : Fits p n := by
  have := frameFit ha
  unfold Fits at *;omega

theorem stacked (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → stack e.env z := by
  intro z hz
  apply inFrame ha
  unfold Within at *;omega

theorem frameSafe (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → ¬image e.env z :=
  fun z hz => (ha.entry.stackApart z (stacked ha lo hi z hz)).1

theorem retain (ha : Admitted e m a) {v : Nat} {b : Lantern.Reference.Memory}
    (prev : Before (stack e.env) m b)
    (sv : SameBytes s.mem b (frame e+240) 88) (w : Stored b t.mem p n v)
    (lo : area e ≤ p) (hi : p+n ≤ area e+240) :
    Before (stack e.env) m t.mem ∧ Saved e s t := by
  have sz := frameFit ha
  have unchanged := w.kept (i := frame e+240) (j := 88) (by unfold Fits at *;omega)
    (by unfold area at lo hi;unfold Apart;omega)
  refine ⟨w.before prev (stacked ha (by unfold area at lo;omega) (by unfold area at hi;omega)),
    fun j hj => (unchanged j hj).trans (sv j hj)⟩


open StateCopySize (advanceAt)

theorem storeCode {b : Lantern.Reference.Memory} {k : Nat} (ha : Admitted e m a)
    (h : Ready e i u s) (w : Stored s.mem b p n k)
    (safe : ∀ q, Within p n q → ¬image e.env q) :
    Placed e.pr (deltas e.layout e.pr) ramWindowPred (start e) b := by
  refine {h.code with loaded := fun j hj => ?_}
  have im : image e.env (start e + addr j) :=
    subByte (bodyFit ha) (fun _ => bodyInside ha) (Nat.lt_of_lt_of_le hj (extendsBody _))
  exact (w.away _ (fun hw => safe _ hw im)).trans (h.code.loaded j hj)

theorem dataWrite (ha : Admitted e m a) (h : Ready e i u s)
    (sp : s.reg 2 = addr (frame e)) (even : i%2 = 0) (lim : i+4 ≤ length e.pr)
    (d base : Reg) (off : BitVec 12)
    (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = false)
    (dec : Dec32 e.pr (deltas e.layout e.pr) u i (sd d base off))
    (fit : Fits p 8) (al : p%8 = 0) (can : ∀ q, Within p 8 q → ramWindowPred q 1 = true)
    (safe : ∀ q, Within p 8 q → ¬image e.env q)
    (ptr : s.reg base + off.signExtend 64 = addr p) {x : Nat} (bound : x < 2^64)
    (val : s.reg d = addr x) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Stored s.mem t.mem p 8 x := by
  obtain ⟨win,align,_⟩ := span fit can (by decide) al ptr
  have rt : Retired u s 4 (sd d base off) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 d base off win align
  let c := store64Mem s.mem (addr p) (s.reg d)
  have eq : cpuStep s (sd d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  have wr : Stored s.mem c p 8 x := by
    have value : (s.reg d).toNat = x := by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ⟨(u64At_store64Mem _ _ _ fit).trans value,store64Mem_outside _ _ _ fit⟩
  obtain ⟨v,l,w⟩ := execute32 ha h even lim _ wide dec rt rfl eq (storeCode ha h wr safe) _
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)
  exact ⟨_,_,⟨l,advanceAt h.pc 4⟩,w,fun _ => rfl,wr⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
