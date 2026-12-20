import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Lap

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subC subZ subOneStep)
open Lantern.ARM64

def cmpCap (pr : Preset) : Instr :=
  if pr = .mainnet then .addSubImm .W64 .SUBS .xzr (r 9) 64 true
  else .addSubImm .W64 .SUBS .xzr (r 9) 128 false

theorem cmpCapStep (pg : Program) (s : State) (pr : Preset) :
    pg.evalInst (cmpCap pr) s =
      (s.setPState (cmpState (get s 9) (addr (cutoff pr)))).advancePC := by
  cases pr <;> rfl

theorem testCap (ha : Admitted e m a) (h : Ready e (pos e 5) s)
    (sp : s.sp = addr (frame e)) (n : Nat) (hn : n < 2^64)
    (val : get s 9 = addr n) :
    ∃ t, Ready e (if cutoff a.preset ≤ n then pos e 10 else pos e 7) t ∧
      Segment e s t [ev e (pos e 5),ev e (pos e 6)] ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ d, get t d = get s d := by
  let u := (s.setPState (cmpState (get s 9) (addr (cutoff e.pr)))).advancePC
  have cmp : inst e (pos e 5) = cmpCap e.pr := by unfold inst pos;cases e.pr <;> rfl
  have p : Segment e s u [ev e (pos e 5)] :=
    one ha h (by unfold pos;cases e.pr <;> decide) cmp (by cases e.pr <;> rfl) (by cases e.pr <;> rfl) (cmpCapStep ..)
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,by cases e.pr <;> rfl,by cases e.pr <;> rfl⟩)
  have h1 : Ready e (pos e 6) u :=
    ⟨forward (s := s.setPState _) h.pc,h.running,h.stable⟩
  have test : ConditionHolds .CS u.pstate = true ↔ cutoff a.preset ≤ n := by
    change (cmpState (get s 9) (addr (cutoff e.pr))).c = true ↔ _
    have bound : cutoff e.pr < 2^64 := by cases e.pr <;> decide
    rw [cmpState,subC,val,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt hn,decide_eq_true_eq,ha.preset]
  obtain ⟨t,ht,w,mem,sp',rest⟩ := takeBranch ha h1 (by unfold pos;cases e.pr <;> decide)
    sp .CS 16 (j := pos e 10) (by unfold atPC pos;rw [BitVec.add_assoc];cases e.pr <;> rfl)
    (by unfold inst pos;cases e.pr <;> rfl) _ test
  exact ⟨t,ht,p.join w,mem,sp',rest⟩

theorem incPtr (pg : Program) (s : State) :
    pg.evalInst (immOp .ADD 4 4 128) s = (put s 4 (get s 4+128)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res]

theorem advance (ha : Admitted e m a) (he : Entry m a) (sc : Scanning m a i)
    (h : Ready e (pos e 7) s) (sp : s.sp = addr (frame e))
    (ptr : get s 4 = addr (cursor m a i)) (left : get s 5 = addr (total m a - i)) :
    ∃ t, Ready e (if i+1 < total m a then pos e 0 else pos e 10) t ∧
      Segment e s t [ev e (pos e 7),ev e (pos e 8),ev e (pos e 9)] ∧
      get t 4 = addr (cursor m a (i+1)) ∧ get t 5 = addr (total m a-(i+1)) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ d, d < 31 → d ≠ 4 → d ≠ 5 → get t d = get s d := by
  have c1 : inst e (pos e 7) = immOp .ADD 4 4 128 := by unfold inst pos;cases e.pr <;> rfl
  obtain ⟨t,h1,p1,x,rest,mem,sp'⟩ := register ha h (by unfold pos;cases e.pr <;> decide)
    c1 rfl rfl 4 (by decide) _ (incPtr ..) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  let v := put t 5 (get t 5 - 1)
  let u := (v.setPState (cmpState (get t 5) 1)).advancePC
  have c2 : inst e (pos e 8) = immOp .SUBS 5 5 1 := by unfold inst pos;cases e.pr <;> rfl
  have h2 : Ready e (pos e 9) u :=
    ⟨forward (s := v.setPState _) h1.pc,h1.running,h1.stable⟩
  have p2 : Segment e t u [ev e (pos e 8)] :=
    one ha h1 (by unfold pos;cases e.pr <;> decide) c2 rfl rfl (subOneStep ..)
      (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp'.trans sp,rfl,rfl⟩)
  have lt := sc.index
  have upper := countLt he
  have sub : get t 5 - 1 = addr (total m a-(i+1)) := by
    rw [rest 5 (by decide) (by decide),left]
    have dec : total m a - i = total m a-(i+1)+1 := by omega
    rw [dec,addr,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1 from rfl,BitVec.add_sub_cancel]
  have test : ConditionHolds .NE u.pstate = true ↔ i+1 < total m a := by
    change (!(cmpState (get t 5) 1).z) = true ↔ _
    rw [cmpState,subZ,sub,Bool.not_eq_true',beq_eq_false_iff_ne]
    have val : (addr (total m a-(i+1))).toNat = total m a-(i+1) := Nat.mod_eq_of_lt (by omega)
    bv_omega
  obtain ⟨f,hf,p3,mf,sf,rf⟩ := takeBranch ha h2 (by unfold pos;cases e.pr <;> decide)
    (sp'.trans sp) .NE (-36) (j := pos e 0)
    (by unfold atPC pos;rw [BitVec.add_assoc];cases e.pr <;> rfl)
    (by unfold inst pos;cases e.pr <;> rfl) _ test
  refine ⟨f,hf,p1.join (p2.join p3),?_,?_,mf.trans mem,sf.trans sp',?_⟩
  · rw [rf,show get u 4 = get t 4 from rfl,x,ptr,cursorNext,addr,addr,BitVec.ofNat_add];rfl
  · rw [rf,show get u 5 = get t 5 - 1 from rfl,sub]
  · intro d hd n4 n5
    rw [rf]
    change get (put t 5 (get t 5-1)) d = _
    rw [getPutOther _ _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega),rest d hd n4]

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
