import LanternProofs.ARM64.StorePrune.Skip

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem op57 (ha : Admitted e m a) (h : At e 57 s) (r : Write a p)
    (loc : get s 20 + (get s 24 <<< (3 : Nat)) = addr p) (bound : k < 2^64) (val : get s 9 = addr k) :
    ∃ t : State, At e 58 t ∧ Segment e s t [ev e 57 (wr p 8)] ∧
      (∀ g, get t g = get s g) ∧ Stored (bytes s) (bytes t) p 8 k := by

  let b := s.mem.write64 (addr p) (addr k)
  have stable := stableWrite h.ready.stable r.fit (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) (addr k)
  have cpu := storeIdxStep e.env.prog s 9 24 (loc.symm ▸ canStore ha h r)
  rw [loc,val] at cpu
  have ad : evalAddrMode s (.RegOffset (lantern_app_store_slot.r 20) (lantern_app_store_slot.r 24) .UXTX 3) = (addr p,none) := by
    simp [evalAddrMode,extendVal];exact loc
  have obs : event (storeIdx 9 24) s = ev e 57 (wr p 8) :=
    Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,by simp [event,dataAccesses,storeIdx,wr,ad,MemWidth.bytes],rfl⟩
  have w : Stored s.mem.read8 b.read8 p 8 k :=
    ⟨(readLE_write64 s.mem _ (addr k) r.fit).trans (Nat.mod_eq_of_lt bound),
      read8_write64_outside s.mem p r.fit (addr k)⟩
  exact ⟨(s.setMem b).advancePC,⟨⟨forward (s:=s.setMem b) h.ready.pc,h.ready.running,stable⟩,
    h.sp,fun _ hj => keepFrame ha h r w hj,h.k18⟩,
    one ha h.ready (by decide) (op:=storeIdx 9 24) (by unfold inst;cases e.pr <;> rfl)
      rfl rfl cpu obs,fun _ => rfl,w⟩

end Lantern.Proofs.ARM64.StorePrune
