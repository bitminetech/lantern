import LanternProofs.ARM64.DbDiffer.Ready

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

theorem readStep (ha : admitted e m a) {i : Nat} (h : Ready e a i s)
    (d b : Nat) (off : BitVec 64) (p : Nat) (ptr : get s b + off = addr p)
    (hf : Fits p 8) (inside : ∀ q, Within p 8 q → Readable a q) :
    e.prog.evalInst (field d b off) s = (put s d (addr (u64At m p))).advancePC := by
  have can : s.mem.canRead (get s b+off) 8 = true := by
    rw [ptr,h.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (inside _
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  rw [loadField _ _ _ _ _ can,ptr,h.mem,uintRead e ha]

theorem cmpBranch (ha : admitted e m a) {i : Nat} (h : Ready e a i s)
    (x y : Nat) (lim : i+1 < 32) (dec : instrs[i]! = cmp x y)
    (op : Instr) (off : BitVec 64) (dst j : Nat) (dec' : instrs[i+1]! = op)
    (choice : (op = .bCond .CC off ∧ j = if (get s x).toNat < (get s y).toNat then dst else i+2) ∨
      (op = .bCond .CS off ∧ j = if (get s y).toNat ≤ (get s x).toNat then dst else i+2))
    (target : addr (4*(i+1)) + off = addr (4*dst)) (log : List Event)
    (next : ∀ t, Ready e a j t → (∀ k, get t k = get s k) → Runs e m a t (ref m a) log) :
    Runs e m a s (ref m a) (quiet e i :: quiet e (i+1) :: log) := by
  let p := (AddWithCarry64 (get s x) (~~~get s y) true).2
  let t := (s.setPState p).advancePC
  have w : Fragment e s t (quiet e i) := by
    apply one (i := ⟨i,by omega⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals rw [dec]
    · rfl
    · rfl
    · exact cmpStep _ _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have ht : Ready e a (i+1) t :=
    ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩
  have c : t.pstate.c = decide ((get s y).toNat ≤ (get s x).toNat) := subC _ _
  apply extend w
  have taken := ht.jump dst off target
  have fall : Ready e a (i+2) t.advancePC :=
    ⟨advancePcAt ht.pc,ht.running,ht.mem,ht.sp,ht.fp,ht.out,ht.saved⟩
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    by_cases le : (get s y).toNat ≤ (get s x).toNat
    all_goals
      simp only [le, show ((get s x).toNat < (get s y).toNat) ↔ ¬ (get s y).toNat ≤ (get s x).toNat from by omega, not_true_eq_false, not_false_eq_true, ite_true,ite_false] at next
      first | refine extend ?_ (next _ taken (fun _ => rfl)) | refine extend ?_ (next _ fall (fun _ => rfl))
      apply one (s := t) (i := ⟨i+1,lim⟩) ha.1 (ht.mem.symm ▸ ha.2.loaded) ht.running ht.pc
      all_goals rw [dec']
      · rfl
      · rfl
      · simp [conditionLo,conditionHs,c,le]
      · exact Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩

end Lantern.ARM64.DbDiffer
