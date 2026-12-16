import LanternProofs.ARM64.AppendPendingDeposit.Capacity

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

def guardLog (e : Env) (a : Args) :=
  if (shape a).capped then
    quiet e 6 :: quiet e 7 :: quiet e 8 ::
      if a.count < 134217728 then roomLog e a else failLog e a
  else roomLog e a

theorem guard (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a 6 s) (mem : s.mem = e.state.mem)
    (ptr : get s 0 = addr a.state) (src : get s 1 = addr a.deposit)
    (head : get s 9 = addr (header a)) (start : get s 10 = addr a.start)
    (count : get s 11 = addr a.count) (next : get s 12 = addr a.next) :
    Runs e m a s (guardLog e a) := by
  by_cases cap : (shape a).capped = true
  · have cutEq : cut (shape a) = 9 := by simp [cut,cap]
    let b := (put s 13 134217728).advancePC
    have hb : Ready e a 7 b := (h.put 13 (by decide) _).next
    let q := (b.setPState (AddWithCarry64 (get b 11) (~~~get b 13) true).2).advancePC
    have hq : Ready e a 8 q := (hb.flags _).next
    have flag : q.pstate.c = decide (134217728 ≤ a.count) := by
      change (AddWithCarry64 (get b 11) (~~~get b 13) true).2.c = _
      unfold b;rw [subC,getNext,getNext,getPutSame _ _ _ (by decide),getPutOther _ _ _ _ (by decide),count,he.countNat];rfl
    rw [guardLog,ite_eq_left cap]
    refine h.emit ha limitValue (by omega) (by generalize shape a = k at cap ⊢;cases k <;> first | rfl | contradiction) rfl rfl (t := b) (limitStep _ _) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) ?_
    refine hb.emit ha (regOp .SUBS .xzr (r 11) (r 13)) (by omega) (by generalize shape a = k at cap ⊢;cases k <;> first | rfl | contradiction) rfl rfl (t := q) (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩) ?_
    refine hq.emit ha (.bCond .CS 60) (by omega) (by generalize shape a = k at cap ⊢;cases k <;> first | rfl | contradiction) rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨hq.pc,hq.sp,rfl,rfl⟩) ?_
    rw [conditionHs,flag]
    by_cases good : a.count < 134217728
    · rw [ite_eq_right (by simp [Nat.not_le.mpr good]),ite_eq_left good]
      apply checkCapacity ha he ((shape_allowed a).mpr (.inr good)) (s := q.advancePC)
        (by rw [cutEq];exact hq.next) mem
      all_goals unfold q b
      all_goals simp (config := {decide := true}) only [getNext,getPS,getPutOther,ptr,src,head,count,start,next]
    · have jump : q.pc + 60 = pcAt e (cut (shape a)+14) := by
        rw [cutEq,hq.pc,pcAt,pcAt,BitVec.add_assoc];rfl
      rw [ite_eq_left (by simp [Nat.le_of_not_gt good]),ite_eq_right good,jump]
      exact reject ha (fun ok => by have := (shape_allowed a).mp ok.1;simp [cap,good] at this) (hq.jump _) mem
  · rw [guardLog,ite_eq_right cap]
    exact checkCapacity ha he ((shape_allowed a).mpr (.inl (by simp [cap])))
      (by simp only [cut,ite_eq_right cap];exact h) mem ptr src head start count next

def footprint (e : Env) (a : Args) :=
  quiet e 0 :: quiet e 1 :: quiet e 2 :: rd e 3 (header a) 8 ::
    rd e 4 (header a+8) 8 :: rd e 5 (header a+16) 8 :: guardLog e a

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,h.readPerm,fun q hq => (h.writePerm q hq).2⟩
  have ptr : get s0 0 = addr a.state := h.argRegs 0 (by simp [argsList])
  have src : get s0 1 = addr a.deposit := h.argRegs 1 (by simp [argsList])
  let s1 := (put s0 9 ((BitVec.ofNat 16 (shape a).offset).zeroExtend 64)).advancePC
  have h1 : Ready e a 1 s1 := (h0.put 9 (by decide) _).next
  let s2 := (put s1 9 (addr (shape a).offset)).advancePC
  have h2 : Ready e a 2 s2 := (h1.put 9 (by decide) _).next
  let s3 := (put s2 9 (addr (header a))).advancePC
  have h3 : Ready e a 3 s3 := (h2.put 9 (by decide) _).next
  have add : e.prog.evalInst (regOp .ADD (r 9) (r 0) (r 9)) s2 = s3 := by
    rw [addRegStep]
    unfold s3 s2 s1
    simp (config := {decide := true}) only [getNext,getPutOther,getPutSame,ptr,shape_offset,header,addr,BitVec.ofNat_add]
  refine h0.emit ha (lo (shape a)) (by omega) (by cases shape a <;> rfl) rfl rfl (t := s1) (movZStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩) ?_
  refine h1.emit ha (hi (shape a)) (by omega) (by cases shape a <;> rfl) rfl rfl (t := s2) (highStep _ _ _ (by unfold s1;rw [getNext,getPutSame _ _ _ (by decide)])) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) ?_
  refine h2.emit ha (regOp .ADD (r 9) (r 0) (r 9)) (by omega) (by cases shape a <;> rfl) rfl rfl add (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) ?_
  let s4 := (put s3 10 (addr a.start)).advancePC
  have h4 : Ready e a 4 s4 := (h3.put 10 (by decide) _).next
  have load3 := h3.load ha he 10 0 a.start (by decide) (by
    simp (config := {decide := true}) only [s3,getNext,getPutSame,getPutOther]) rfl he.startEq
  refine h3.emit ha (readField 10 0) (by omega) (by cases shape a <;> rfl) rfl rfl (t := s4) load3.1 load3.2 ?_
  let s5 := (put s4 11 (addr a.count)).advancePC
  have h5 : Ready e a 5 s5 := (h4.put 11 (by decide) _).next
  have load4 := h4.load ha he 11 8 a.count (by decide) (by
    simp (config := {decide := true}) only [s4,s3,getNext,getPutSame,getPutOther]) rfl he.countEq
  refine h4.emit ha (readField 11 8) (by omega) (by cases shape a <;> rfl) rfl rfl (t := s5) load4.1 load4.2 ?_
  let s6 := (put s5 12 (addr a.next)).advancePC
  have h6 : Ready e a 6 s6 := (h5.put 12 (by decide) _).next
  have load5 := h5.load ha he 12 16 a.next (by decide) (by
    simp (config := {decide := true}) only [s5,s4,s3,getNext,getPutSame,getPutOther]) rfl he.nextEq
  refine h5.emit ha (readField 12 16) (by omega) (by cases shape a <;> rfl) rfl rfl (t := s6) load5.1 load5.2 ?_

  apply guard ha he h6 rfl
  all_goals simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getPutSame,getPutOther,ptr,src]

end Lantern.ARM64.AppendPendingDeposit
