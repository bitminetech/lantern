import LanternProofs.ARM64.AppendPendingDeposit.Ready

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




open Lantern.Proofs.ARM64.lantern_app_store_slot (conditionNe)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}

def copyLog (e : Env) (a : Args) (j : Nat) : Nat → List Event
  | 0 => [quiet e (cut (shape a)+12),quiet e (cut (shape a)+13)]
  | n+1 => rd e (cut (shape a)+8) (a.deposit+j) 8 :: wr e (cut (shape a)+9) (dst a+j) ::
      quiet e (cut (shape a)+10) :: quiet e (cut (shape a)+11) :: copyLog e a (j+8) n

theorem copy (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (n j : Nat) (total : j+8*(n+1)=192) (s : State)
    (h : Ready e a (cut (shape a)+8) s) (filled : Filled m a j s.mem.read8)
    (src : get s 1 = addr (a.deposit+j)) (dest : get s 10 = addr (dst a+j))
    (count : get s 14 = addr (8*(n+1))) :
    Runs e m a s (copyLog e a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s with
  | ind n ih =>
    have bound : j+8 ≤ 192 := by omega
    let v := s.mem.read64 (addr (a.deposit+j))
    let b := (put (put s 1 (addr (a.deposit+j+8))) 13 v).advancePC
    have hb : Ready e a (cut (shape a)+9) b :=
      ((h.put 1 (by decide) _).put 13 (by decide) _).next
    have read : s.mem.canRead (get s 1) 8 = true := by
      rw [src]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (.inr (addr_within_sub he.depositFit bound hj)))
    have readEq : e.prog.evalInst copyLoad s = b := by
      rw [loadPost _ _ read,src,← show addr 8 = (8 : BitVec 64) from rfl,← BitVec.ofNat_add]
    have bdst : get b 10 = addr (dst a+j) := by
      unfold b;rw [getNext,getPutOther _ _ _ _ (by decide),getPutOther _ _ _ _ (by decide),dest]
    have bval : get b 13 = v := by unfold b;rw [getNext,getPutSame _ _ _ (by decide)]
    have write : b.mem.canWrite (get b 10) 8 = true := by
      rw [bdst]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => hb.write _ (offsetWrite ok bound
        (addr_within_sub (he.storeFits ok bound) (by decide : 0+8 ≤ 8) hj)))
    let post := b.mem.write64 (addr (dst a+j)) v
    let c := (put (b.setMem post) 10 (addr (dst a+j+8))).advancePC
    have hc : Ready e a (cut (shape a)+10) c :=
      ((hb.store ha (he.storeFits ok bound) (fun _ => offsetWrite ok bound) v).put 10 (by decide) _).next
    have writeEq : e.prog.evalInst copyStore b = c := by
      rw [storePost _ _ write,bdst,bval,← show addr 8 = (8 : BitVec 64) from rfl,← BitVec.ofNat_add]
    have data : Filled m a (j+8) post.read8 := by
      apply filled.word he ok bound
      · exact (readLE_write64 b.mem _ v (he.storeFits ok bound)).trans
          ((read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl) _).trans (filled.sourceWord he bound))
      · exact read8_write64_outside b.mem _ (he.storeFits ok bound) v
    have c14 : get c 14 = addr (8*(n+1)) := by
      unfold c;rw [getNext,getPutOther _ _ _ _ (by decide)]
      change get b 14 = _
      unfold b;rw [getNext,getPutOther _ _ _ _ (by decide),getPutOther _ _ _ _ (by decide),count]
    let flags := (AddWithCarry64 (get c 14) (~~~8) true).2
    let t := ((put c 14 (addr (8*n))).setPState flags).advancePC
    have ht : Ready e a (cut (shape a)+11) t := ((hc.put 14 (by decide) _).flags flags).next
    have sub : get c 14 - 8 = addr (8*n) := by
      rw [c14,Nat.mul_succ];unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
    have subEq : e.prog.evalInst (immOp .SUBS 14 14 8) c = t := by rw [decr,sub]
    rw [copyLog]
    refine h.emit ha copyLoad (by omega) (by cases shape a <;> rfl) rfl rfl readEq ?_ ?_
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) src,rfl⟩
    refine hb.emit ha copyStore (by omega) (by cases shape a <;> rfl) rfl rfl writeEq ?_ ?_
    · exact Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,congrArg (fun p => [DataAccess.mk true p 8]) bdst,rfl⟩
    refine hc.emit ha (immOp .SUBS 14 14 8) (by omega) (by cases shape a <;> rfl) rfl rfl subEq
      (Event.mk.injEq .. |>.mpr ⟨hc.pc,hc.sp,rfl,rfl⟩) ?_
    refine ht.emit ha (.bCond .NE (-12)) (by omega) (by cases shape a <;> rfl) rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩) ?_
    have z : t.pstate.z = (addr (8*n) == 0) := (subZ _ _).trans (by rw [sub])
    rw [conditionNe,z]
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)]
      have jend : j+8 = 192 := by omega
      rw [jend] at data
      exact ht.next.endStatus ha 0 (by omega) (by cases shape a <;> rfl)
        (by cases shape a <;> rfl) (data.finish ok)
    | succ r =>
      have nz : (addr (8*(r+1)) == 0) = false := by
        apply beq_false_of_ne
        intro eq
        have hn := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hn
        simp at hn
      have jump : t.pc + (-12) = pcAt e (cut (shape a)+8) := by
        rw [ht.pc,pcAt,pcAt,BitVec.add_assoc]
        cases shape a <;> rfl
      rw [ite_eq_left nz,jump]
      apply ih r (by omega) (j+8) (by omega) _ (ht.jump _) data
      · rw [getPc]
        change get (put c 14 _) 1 = _
        rw [getPutOther _ _ _ _ (by decide)]
        unfold c;rw [getNext,getPutOther _ _ _ _ (by decide)]
        change get b 1 = _
        unfold b;rw [getNext,getPutOther _ _ _ _ (by decide),getPutSame _ _ _ (by decide),Nat.add_assoc]
      · rw [getPc]
        change get (put c 14 _) 10 = _
        rw [getPutOther _ _ _ _ (by decide)]
        unfold c;rw [getNext,getPutSame _ _ _ (by decide),Nat.add_assoc]
      · rw [getPc]
        change get (put c 14 _) 14 = _
        rw [getPutSame _ _ _ (by decide)]

end Lantern.ARM64.AppendPendingDeposit
