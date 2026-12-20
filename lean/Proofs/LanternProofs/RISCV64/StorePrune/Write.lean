import LanternProofs.RISCV64.StorePrune.Transition

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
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
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem keepFrame {b : Lantern.Reference.Memory} (ha : Admitted e m a) (h : At e i s)
    (r : Write a p) (w : Stored (bytes s) b p 8 n) (lt : j < 11) :
    u64At b (slot e j) = (savedWord e j).toNat := by
  refine (wordEq (slotFit ha lt) ?_).trans (h.saved j lt)
  intro q hq
  apply w.away
  have hs := stacked ha (p:=slot e j) (n:=8) (by unfold slot;omega) (by unfold slot;omega) _ hq
  exact fun hp => (ha.entry.stackApart _ hs).2.2 (r.valid _ hp)

theorem keepBytes {b c : Lantern.Reference.Memory} (r : Write a p) (w : Stored b c p 8 n) :
    ∀ q, ¬Writable a q → c q = b q :=
  fun q hq => w.away q (fun hp => hq (r.valid q hp))
section
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


open StateCopySize (advanceAt)
theorem dataWrite (ha : Admitted e m a) (h : Ready e i u s)
    (sp : s.reg 2 = addr (frame e)) (even : i%2 = 0) (lim : i+4 ≤ 452)
    (d base : Reg) (off : BitVec 12)
    (wide : isRVC (half e.pr i) = false)
    (dec : Dec32 e.pr u i (sd d base off))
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

end

end Lantern.Proofs.RISCV64.StorePrune
