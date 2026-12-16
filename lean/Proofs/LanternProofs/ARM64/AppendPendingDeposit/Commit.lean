import LanternProofs.ARM64.AppendPendingDeposit.Arithmetic

namespace Lantern.ARM64.AppendPendingDeposit

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000




variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def failLog (e : Env) (a : Args) := [quiet e (cut (shape a)+14),quiet e (cut (shape a)+15)]

def publishLog (e : Env) (a : Args) :=
  quiet e (cut (shape a)+5) :: wr e (cut (shape a)+6) (header a+8) ::
    quiet e (cut (shape a)+7) :: copyLog e a 0 24

theorem reject (ha : admitted e m a) (bad : ¬sufficient a)
    (h : Ready e a (cut (shape a)+14) s) (mem : s.mem = e.state.mem) :
    Runs e m a s (failLog e a) := by
  exact h.endStatus ha 1 (by omega) (by cases shape a <;> rfl) (by cases shape a <;> rfl) (failed bad (by rw [mem];exact ha.2.memory))

theorem commitRow (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (h : Ready e a (cut (shape a)+5) s) (mem : s.mem = e.state.mem)
    (ptr : get s 0 = addr a.state) (src : get s 1 = addr a.deposit)
    (head : get s 9 = addr (header a)) (cur : get s 10 = addr (a.start+a.count*192))
    (count : get s 11 = addr a.count) (len : get s 14 = addr 192) :
    Runs e m a s (publishLog e a) := by
  let b := (put s 11 (addr (a.count+1))).advancePC
  have hb : Ready e a (cut (shape a)+6) b := (h.put 11 (by decide) _).next
  have inc : e.prog.evalInst (immOp .ADD 11 11 1) s = b := by
    rw [incStep,count];unfold b addr;rw [BitVec.ofNat_add];rfl
  have loc : get b 9 + 8 = addr (header a+8) := by
    unfold b;rw [getNext,getPutOther _ _ _ _ (by decide),head]
    exact (BitVec.ofNat_add ..).symm
  have value : get b 11 = addr (a.count+1) := by unfold b;rw [getNext,getPutSame _ _ _ (by decide)]
  have fit := he.headerFit (by decide : 8+8 ≤ 24)
  have write : b.mem.canWrite (get b 9 + 8) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => hb.write _ ⟨ok,.inl (addr_within_sub fit (by decide : 0+8 ≤ 8) hj)⟩)
  let post := b.mem.write64 (addr (header a+8)) (addr (a.count+1))
  let c := (b.setMem post).advancePC
  have hc : Ready e a (cut (shape a)+7) c :=
    (hb.store ha fit (fun _ hw => ⟨ok,.inl hw⟩) _).next
  have store : e.prog.evalInst publish b = c := by rw [storeStep _ _ write,loc,value]
  have filled : Filled m a 0 post.read8 := by
    refine ⟨?_,⟨he.bounds.2.2.2.2.2.2,?_⟩,fun _ hj => by omega⟩
    · intro q nq
      have bm : b.mem = e.state.mem := mem
      exact (read8_write64_outside _ _ fit _ q (fun hw => nq ⟨ok,.inl hw⟩)).trans
        (by rw [bm];exact ha.2.memory _)
    · exact (readLE_write64 b.mem _ (addr (a.count+1)) fit).trans (Nat.mod_eq_of_lt he.bounds.2.2.2.2.2.2)
  let t := (put c 10 (addr (dst a))).advancePC
  have ht : Ready e a (cut (shape a)+8) t := (hc.put 10 (by decide) _).next
  have target : e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) c = t := by
    rw [addRegStep]
    change (put c 10 (get b 0 + get b 10)).advancePC = _
    have bc : get b 0 + get b 10 = addr (dst a) := by
      unfold b;rw [getNext,getNext,getPutOther _ _ _ _ (by decide),getPutOther _ _ _ _ (by decide),
        ptr,cur,← BitVec.ofNat_add];rfl
    rw [bc]
  refine h.emit ha (immOp .ADD 11 11 1) (by omega) (by cases shape a <;> rfl) rfl rfl inc (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) ?_
  refine hb.emit ha publish (by omega) (by cases shape a <;> rfl) rfl rfl store ?_ ?_
  · exact Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  refine hc.emit ha (regOp .ADD (r 10) (r 0) (r 10)) (by omega) (by cases shape a <;> rfl) rfl rfl target (Event.mk.injEq .. |>.mpr ⟨hc.pc,hc.sp,rfl,rfl⟩) ?_
  apply copy ha he ok 23 0 rfl t ht filled
  · unfold t;rw [getNext,getPutOther _ _ _ _ (by decide)]
    change get b 1 = _
    unfold b;rw [getNext,getPutOther _ _ _ _ (by decide)];exact src
  · unfold t;rw [getNext,getPutSame _ _ _ (by decide)];rfl
  · unfold t;rw [getNext,getPutOther _ _ _ _ (by decide)]
    change get b 14 = _
    unfold b;rw [getNext,getPutOther _ _ _ _ (by decide)];exact len

end Lantern.ARM64.AppendPendingDeposit
