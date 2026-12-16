import LanternProofs.ARM64.SeenAddKey.Store

namespace Lantern.ARM64.SeenAddKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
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


theorem At.afterWord (H : At e a s k) (p v : Nat)
    (code : e.prog.CodeLoaded (s.mem.write64 (addr p) (addr v))) :
    At e a (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC (k+1) := by
  apply H.memNext _ code
  · intro q hq
    have h1 := H.read q hq
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true,Bool.and_true,Bool.not_eq_true'] at h1 ⊢
    exact ⟨by rw [perm_write64];exact h1.1,by rw [isLazyFree_write64_false _ _ _ _ h1.2]⟩
  · intro q hq
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using H.write q hq

def indexLog (e : Env) (p : Nat) : Event := ⟨pcAt e 33,e.state.sp,[⟨true,addr p,4⟩],none⟩
def endLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :=
  [writeLog e 32 (a.seen+16),indexLog e (cell m a h),quiet e 34,quiet e 35]

theorem publishCount (he : Entry .add m a) (ha : admitted e m a)
    (p : Seek .add m a (start m a) n h v) (H : At e a s 32)
    (seen : get s 0 = addr a.seen) (value : get s 6 = addr (count m a+1))
    (ptr : get s 7 + (get s 5 <<< 2) = addr (cell m a h))
    (prog : Copy m a s.mem.read8 32) :
    Runs e m a s (endLog e m a h) := by
  have bound := he.countBound
  obtain ⟨f,code,w⟩ := emit ha H.code H.run H.sp 32 (r 6) 0 16 (a.seen+16) (count m a+1)
    H.pc (op _ ⟨32,by decide⟩) (by rw [seen,← BitVec.ofNat_add]) value (by omega)
    he.counterFit H.write (fun _ => he.counterByte)
  let b := (s.setMem (s.mem.write64 (addr (a.seen+16)) (addr (count m a+1)))).advancePC
  have J : At e a b 33 := H.afterWord _ _ code
  have loc : get b 7 + (get b 5 <<< 2) = addr (cell m a h) := ptr
  have val : get b 6 = addr (count m a+1) := value
  let num := (addr (count m a+1)).setWidth 32
  let c := (b.setMem (b.mem.write32 (addr (cell m a h)) num)).advancePC
  have fit := he.cellFit h
  have perm : b.mem.canWrite (get b 7 + (get b 5 <<< 2)) 4 = true := by
    rw [loc]
    exact canWrite4_of_canWrite1 _ _ (fun j hj => J.write _ (he.indexByte (h := h)
      (by rw [← BitVec.ofNat_add];exact inRange fit hj)))
  have g : Fragment e b c (indexLog e (cell m a h)) := by
    apply one (op := .str .W32 (r 6) (.RegOffset (r 7) (r 5) .UXTX 2))
      ha.1 (op _ ⟨33,by decide⟩) J.code J.run J.pc rfl rfl
    · rw [writeCell _ _ perm,loc,val]
    · exact Event.mk.injEq .. |>.mpr ⟨J.pc,J.sp,congrArg (fun t => [DataAccess.mk true t 4]) loc,rfl⟩
  have loaded := codeAfterIndex ha.1 fit num (fun q hq => ha.2.dataApart q (he.indexByte hq)) J.code
  have post : Post .add m a 0 c.mem.read8 :=
    finishInsert he p prog w (indexWrite b.mem _ _ fit bound)
  obtain ⟨z,walk,ret,ok⟩ := finish (c := c) (k := 34) ha J.run (advancePcAt (s := b.setMem _) J.pc)
    loaded J.sp J.fp J.saved 0 (op _ ⟨34,by decide⟩) (op _ ⟨35,by decide⟩) post
  exact ⟨z,f _ _ (g _ _ walk),ret,ok⟩

end Lantern.ARM64.SeenAddKey
