import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

open Lantern.Reference.ForkDataRoot (Wrote)
theorem zeroByte (ha : admitted e m a) (h : Ready e i s) (hi : i < 109)
    (loc : Place a p 1) (base : Nat)
    (code : inst a i = .str .B8 .xzr (.Offset (r base) 0))
    (ptr : get s base = addr p) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 1)] ∧
      Wrote s.mem.read8 t.mem.read8 p 1 0 ∧ ∀ j, get t j = get s j := by
  let b := s.mem.write8 (addr p) 0
  have same (q : Lantern.Reference.Address) (nq : ¬Within p 1 q) : b.read8 q = s.mem.read8 q :=
    read8_write8_ne _ _ (diff loc.fit nq)
  have stable : Stable e b :=
    ⟨fun q im => (same q (fun z => ha.2.dataApart q (loc.wr q z) im)).trans (h.stable.unchanged q im),
      fun q => (perm_write8 _ _ _ _).trans (h.stable.perm q),
      fun q z => isLazyFree_write8_false _ _ _ _ (h.stable.lazy q z)⟩
  have hc : s.mem.canWrite (get s base) 1 = true := by
    rw [ptr];exact h.stable.write (ha.2.writePerm _ (loc.wr _ (first loc.fit))).2
  have cpu : e.prog.evalInst (.str .B8 .xzr (.Offset (r base) 0)) s = (s.setMem b).advancePC := by
    unfold b
    rw [← ptr]
    change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base))) 1 = true at hc
    simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
      evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc,lantern_app_store_slot.get,r]
  have eq : get s base + 0#64 = addr p := by rw [BitVec.add_zero,ptr]
  have obs : mkEvent (.str .B8 .xzr (.Offset (r base) 0)) s = ev e i (wr p 1) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 1]) eq,rfl⟩
  refine ⟨_,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.saved,stable⟩,
    one ha h hi code rfl rfl cpu _ obs,⟨?_,same⟩,fun _ => rfl⟩
  change readLE b.read8 p 1 = 0
  simp [readLE,b,byteAt,read8_write8_eq]

end Lantern.Proofs.ARM64.AddValidatorToRegistry
