import LanternProofs.ARM64.AppendPendingDeposit.Commit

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




open Lantern.Proofs.ARM64.lantern_app_store_slot (conditionLo)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def roomLog (e : Env) (a : Args) :=
  quiet e (cut (shape a)) :: quiet e (cut (shape a)+1) :: quiet e (cut (shape a)+2) ::
    quiet e (cut (shape a)+3) :: quiet e (cut (shape a)+4) ::
    if 192 ≤ room a then publishLog e a else failLog e a

theorem checkCapacity (ha : admitted e m a) (he : Entry m a) (valid : allowed a = true)
    (h : Ready e a (cut (shape a)) s) (mem : s.mem = e.state.mem)
    (ptr : get s 0 = addr a.state) (src : get s 1 = addr a.deposit)
    (head : get s 9 = addr (header a)) (start : get s 10 = addr a.start)
    (count : get s 11 = addr a.count) (next : get s 12 = addr a.next) :
    Runs e m a s (roomLog e a) := by
  let b := (put s 14 (addr 192)).advancePC
  have hb : Ready e a (cut (shape a)+1) b := (h.put 14 (by decide) _).next
  let c := (put b 10 (addr (a.start+a.count*192))).advancePC
  have hc : Ready e a (cut (shape a)+2) c := (hb.put 10 (by decide) _).next
  have prod : e.prog.evalInst scale b = c := by
    rw [scaleStep]
    unfold c b
    simp (config := {decide := true}) only [getNext,getPutOther,getPutSame,start,count,addr,BitVec.ofNat_add,BitVec.ofNat_mul]
  let d := (put c 12 (addr (room a))).advancePC
  have hd : Ready e a (cut (shape a)+3) d := (hc.put 12 (by decide) _).next
  have left : e.prog.evalInst (regOp .SUB (r 12) (r 12) (r 10)) c = d := by
    rw [subRegStep]
    unfold d c b
    simp (config := {decide := true}) only [getNext,getPutOther,getPutSame,next,he.roomEq]
  let q := (d.setPState (AddWithCarry64 (get d 12) (~~~192) true).2).advancePC
  have hq : Ready e a (cut (shape a)+4) q := (hd.flags _).next
  have carry : q.pstate.c = decide (192 ≤ room a) := by
    change (AddWithCarry64 (get d 12) (~~~192) true).2.c = _
    unfold d;rw [subC,getNext,getPutSame _ _ _ (by decide),he.roomNat];rfl
  refine h.emit ha (movZ 14 192) (by omega) (by cases shape a <;> rfl) rfl rfl (t := b) (movZStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) ?_
  refine hb.emit ha scale (by omega) (by cases shape a <;> rfl) rfl rfl prod (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩) ?_
  refine hc.emit ha (regOp .SUB (r 12) (r 12) (r 10)) (by omega) (by cases shape a <;> rfl) rfl rfl left (Event.mk.injEq .. |>.mpr ⟨hc.pc,hc.sp,rfl,rfl⟩) ?_
  refine hd.emit ha checkRoom (by omega) (by cases shape a <;> rfl) rfl rfl (t := q) (roomStep _ _) (Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩) ?_
  refine hq.emit ha (.bCond .CC 40) (by omega) (by cases shape a <;> rfl) rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨hq.pc,hq.sp,rfl,rfl⟩) ?_
  rw [conditionLo,carry]
  by_cases ok : 192 ≤ room a
  · rw [ite_eq_right (by simp [ok]),ite_eq_left ok]
    apply commitRow ha he ⟨valid,ok⟩ hq.next mem
    all_goals unfold q d c b
    all_goals simp (config := {decide := true}) only [getNext,getPS,getPutOther,getPutSame,ptr,src,head,count]
  · have target : q.pc+40 = pcAt e (cut (shape a)+14) := by
      rw [hq.pc,pcAt,pcAt,BitVec.add_assoc]
      cases shape a <;> rfl
    rw [ite_eq_left (by simp [ok]),ite_eq_right ok,target]
    exact reject ha (fun hs => ok hs.2) (hq.jump _) mem

end Lantern.ARM64.AppendPendingDeposit
