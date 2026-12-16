import LanternProofs.ARM64.SeenIndex.Tests

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


variable {l : Layout} {T : Index}

open Lantern.Reference.SeenProbe (WriteIndex)

theorem store6 (hv : Valid l a) (ha : admitted e m a) (hi : i < l.slots) (H : At e a s 6)
    (ptr : get s 2 + (get s 3 <<< 2) = addr (l.cell i)) (bound : v < 2^32)
    (val : 0#64 = addr v) :
    let buf := s.mem.write32 (addr (l.cell i)) ((addr v).setWidth 32)
    let t := (s.setMem buf).advancePC
    Fragment e s t (indexLog e 6 (l.cell i)) ∧ At e a t 7 ∧ WriteIndex s.mem.read8 (l.cell i) v buf.read8 := by
  intro buf t
  have fit := hv.cellFit hi
  have perm : s.mem.canWrite (get s 2 + (get s 3 <<< 2)) 4 = true := by
    rw [ptr]
    exact canWrite4_of_canWrite1 _ _ (fun j hj => H.write _ (hv.cellByte hi
      (by rw [← BitVec.ofNat_add];exact inRange fit hj)))
  refine ⟨?_,H.afterIndex _ _ (codeAfterIndex ha.1 fit _ (fun q hq => ha.2.dataApart q (hv.cellByte hi hq)) H.code),
    indexWrite s.mem _ _ fit bound⟩
  apply one (op := .str .W32 .xzr (.RegOffset (r 2) (r 3) .UXTX 2)) ha.1 (op _ ⟨6,by decide⟩) H.code H.run H.pc rfl rfl
  · rw [zeroCell _ _ perm,ptr,(show (0#64) = addr v from val)]
  · exact Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun t => [DataAccess.mk true t 4]) ptr,rfl⟩

theorem store31 (hv : Valid l a) (ha : admitted e m a) (hi : i < l.slots) (H : At e a s 31)
    (ptr : get s 2 + (get s 6 <<< 2) = addr (l.cell i)) (bound : v < 2^32)
    (val : get s 5 = addr v) :
    let buf := s.mem.write32 (addr (l.cell i)) ((addr v).setWidth 32)
    let t := (s.setMem buf).advancePC
    Fragment e s t (indexLog e 31 (l.cell i)) ∧ At e a t 32 ∧ WriteIndex s.mem.read8 (l.cell i) v buf.read8 := by
  intro buf t
  have fit := hv.cellFit hi
  have perm : s.mem.canWrite (get s 2 + (get s 6 <<< 2)) 4 = true := by
    rw [ptr]
    exact canWrite4_of_canWrite1 _ _ (fun j hj => H.write _ (hv.cellByte hi
      (by rw [← BitVec.ofNat_add];exact inRange fit hj)))
  refine ⟨?_,H.afterIndex _ _ (codeAfterIndex ha.1 fit _ (fun q hq => ha.2.dataApart q (hv.cellByte hi hq)) H.code),
    indexWrite s.mem _ _ fit bound⟩
  apply one (op := .str .W32 (r 5) (.RegOffset (r 2) (r 6) .UXTX 2)) ha.1 (op _ ⟨31,by decide⟩) H.code H.run H.pc rfl rfl
  · rw [writeCell _ _ perm,ptr,val]
  · exact Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun t => [DataAccess.mk true t 4]) ptr,rfl⟩

end Lantern.ARM64.SeenIndex
