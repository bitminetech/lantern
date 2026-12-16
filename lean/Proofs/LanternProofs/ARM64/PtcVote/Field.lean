import LanternProofs.ARM64.PtcVote.Steps

namespace Lantern.ARM64.PtcVote

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j : Nat}

theorem address (ptr : get s 12 = addr (a.node+i/8)) :
    get s 12 + addr (disp a.preset k) = addr (loc a k i) := by
  rw [ptr,disp,sizeLimit,← BitVec.ofNat_add,loc,base,span]
  congr 1; omega

theorem storeField (he : Entry m a) (ha : admitted e m a) (hi : i < size a) (hk : k < 4)
    (h : At e a s j) (ins : Enc a.preset j (writeByte (disp a.preset k)))
    (ptr : get s 12 = addr (a.node+i/8)) (b : Bool)
    (v : (get s 13).setWidth 8 = replace b i (s.mem.read8 (addr (loc a k i)))) :
    let t := (s.setMem (s.mem.write8 (addr (loc a k i)) ((get s 13).setWidth 8))).advancePC
    Fragment e s t (octetLog e j true (loc a k i)) ∧ At e a t (j+1) ∧
    Changed a k i b s.mem.read8 t.mem.read8 := by
  intro t
  have ok := address (k := k) ptr
  have allow := h.write _ (.inl (nodeField (field he hi hk).1))
  have code := codeAfterByte ha.1 (fitField he hi hk) ((get s 13).setWidth 8)
    (fun q hq => ha.2.dataApart _ (.inl (slotField he hi hk hq))) h.code
  have perm := bytePerm (addr (loc a k i)) ((get s 13).setWidth 8) h.read h.write
  refine ⟨one ha.1 ins h.code h.run h.pc rfl rfl ?_ ?_,h.memNext _ code perm.1 perm.2,?_,?_⟩
  · rw [byteStep _ _ _ (ok.symm ▸ allow),ok]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 1]) ok,rfl⟩
  · change (s.mem.write8 _ _).read8 _ = _
    rw [read8_write8_eq,v]
  · intro q hq; exact read8_write8_ne _ _ hq

theorem loadFieldByte (he : Entry m a) (ha : admitted e m a) (hi : i < size a) (hk : k < 4)
    (h : At e a s j) (ins : Enc a.preset j (readByte (disp a.preset k)))
    (ptr : get s 12 = addr (a.node+i/8)) :
    Fragment e s (put s 13 ((s.mem.read8 (addr (loc a k i))).zeroExtend 64)).advancePC
      (octetLog e j false (loc a k i)) := by
  have ok := address (k := k) ptr
  have allow := h.read _ (.inr (nodeField (field he hi hk).1))
  apply one ha.1 ins h.code h.run h.pc rfl rfl
  · rw [readStep _ _ _ (ok.symm ▸ allow),ok]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 1]) ok,rfl⟩

theorem At.cmp (h : At e a s j) (x y : BitVec 64) :
    At e a (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC (j+1) := by
  refine ⟨advancePcAt (s := s.setPState _) h.pc,h.code,h.run,h.sp,h.fp,?_,h.read,h.write⟩
  intro n l u
  simp only [getNext,getPS,h.saved _ l u]

theorem selectStep (p : Program) (s : State) :
    p.evalInst selectMask s =
      (put s 14 (if s.pstate.z then 0 else ((get s 11).setWidth 32).zeroExtend 64)).advancePC := by
  cases e : s.pstate.z <;> simp [Program.evalInst,selectMask,execInstWithSvc,execCondSelect,ConditionHolds,e,State.readReg,State.writeReg] <;> rfl

theorem merged (x : BitVec 8) (z : BitVec 64) (h : z.setWidth 8 = mask i) :
    (((x.zeroExtend 32 ||| z.setWidth 32).zeroExtend 64).setWidth 8) = replace true i x := by
  simp [replace,← h]

theorem replaced (x : BitVec 8) (z : BitVec 64) (h : z.setWidth 8 = mask i) (b : Bool) :
    ((((x.zeroExtend 32 &&& ~~~(z.setWidth 32)) |||
      (if b then z.setWidth 32 else 0)).zeroExtend 64).setWidth 8) = replace b i x := by
  rw [← masked]
  cases b <;> simp [← h]

end Lantern.ARM64.PtcVote
