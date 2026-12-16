import LanternProofs.ARM64.SeenAddBits.Byte

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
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


theorem storeByte (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    (b : Cursor e m a i s 31) (val : (get s 10).setWidth 8 = payload m a i) :
    ∃ t, At e a t 32 ∧ Filled m a t.mem.read8 (i+1) ∧ get t 8 = addr i ∧
      get t 7 = addr (dest m a+64) ∧ get t 9 = addr (span a) ∧ get t 3 = addr a.bits ∧
      Fragment e s t (octetLog e 31 true (dest m a+64+i)) := by

  have H := b.live
  let p := dest m a+64+i
  let x := (get s 10).setWidth 8
  have hw := he.byteOut hi
  have eq : get s 7 + get s 8 = addr p := by rw [b.ptr,b.num,← BitVec.ofNat_add]
  have fit : Fits p 1 := he.byteFit hi
  have code := codeAfterByte ha.1 fit x (fun q hq => ha.2.dataApart _ (by
    apply he.affected
    right
    unfold p Within at *
    omega)) H.code
  have perms := bytePerm (addr p) x H.read H.write
  let t := (s.setMem (s.mem.write8 (addr p) x)).advancePC
  have f : Fragment e s t (octetLog e 31 true p) := by
    apply one (op := .str .B8 (r 10) (.RegOffset (r 7) (r 8) .UXTX 0)) ha.1
      (op _ ⟨31,by decide⟩) H.code H.run H.pc rfl rfl
    · rw [writeOctet _ _ (by rw [eq];exact H.write _ hw),eq]
    · refine Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,?_,rfl⟩
      apply congrArg (fun p => [DataAccess.mk true p 1])
      simp [evalAddrMode,extendVal,State.readReg]
      exact eq
  refine ⟨t,H.memNext _ code perms.1 perms.2,b.progress.extend he hi ?_ ?_,b.num,b.ptr,b.lim,b.bits,f⟩
  · change (s.mem.write8 (addr p) x).read8 (addr p) = _
    rw [read8_write8_eq]
    exact val
  · intro q hq
    exact read8_write8_ne _ x hq

end Lantern.ARM64.SeenAddBits
