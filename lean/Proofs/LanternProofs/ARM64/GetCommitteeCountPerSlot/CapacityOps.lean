import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Calculate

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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev shortPC (e : Setup) := if e.pr = .mainnet then 115 else 109

theorem needEq (m : Lantern.Reference.Memory) (a : Args) :
    required m a = 1048576+24+total m a*8 := by unfold required total;rfl

theorem needBound (he : Entry m a) : (addr (required m a)).toNat = required m a := by
  have := countLt he
  rw [needEq,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem roomBound (he : Entry m a) : (addr a.room).toNat = a.room :=
  Nat.mod_eq_of_lt (he.size ▸ GetRandaoMix.u64At_lt m a.scratch)

theorem needScale (m : Lantern.Reference.Memory) (a : Args) :
    addr (total m a) * 8 + 24 + 1048576 = addr (required m a) := by
  rw [needEq]
  rw [show 1048576+24+total m a*8 = total m a*8+24+1048576 by omega,
    addr,addr,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl

theorem needShift (m : Lantern.Reference.Memory) (a : Args) :
    (addr (total m a) <<< (3 : Nat)) + 24 + 1048576 = addr (required m a) := by
  rw [prod8,Nat.mul_comm 8,addr,BitVec.ofNat_mul]
  exact needScale m a


open Lantern.Proofs.ARM64.lantern_app_store_slot (movZStep cmpStep subC addRegStep)
abbrev startHeader (_e : Setup) := 12
abbrev checkedHeader (e : Setup) := beforeCopy e 0
def loadSizeLog (e : Setup) (a : Args) :=
  if e.pr = .mainnet then [ev e (startHeader e),ev e (startHeader e+1),ev e (startHeader e+2) (rd (countAddr a) 8)]
  else [ev e (startHeader e) (rd (countAddr a) 8)]

theorem loadSize (ha : Admitted e m a) (he : Entry m a) (h : Ready e (startHeader e) s)
    (sp : s.sp = addr (frame e)) (before : Before (stack e.env) m s.mem.read8)
    (state : get s 19 = addr a.state) :
    ∃ t, Ready e (checkedHeader e) t ∧ Segment e s t (loadSizeLog e a) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      get t 9 = addr (total m a) ∧ ∀ k, k < 31 → k ≠ 16 → k ≠ 9 → get t k = get s k := by
  have input := countInput he
  cases hp : e.pr
  · have c0 : inst e (startHeader e) = movZ 16 304 := by unfold inst startHeader;rw [hp];rfl
    obtain ⟨s1,h1,p0,x0,r0,m0,sp0⟩ := register ha h (by unfold startHeader;rw [hp];decide) c0 rfl rfl
      16 (by decide) 304 (by rw [movZStep];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
    have c1 : inst e (startHeader e+1) = extendHigh := by unfold inst startHeader;rw [hp];rfl
    obtain ⟨s2,h2,p1,x1,r1,m1,sp1⟩ := register ha h1 (by unfold startHeader;rw [hp];decide) c1 rfl rfl
      16 (by decide) _ (extendEval _ _ _ x0 (by decide)) []
      (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp0.trans sp,rfl,rfl⟩)
    have loc : get s2 19 + get s2 16 = addr (countAddr a) := by
      rw [r1 _ (by decide) (by decide),r0 _ (by decide) (by decide),state,x1]
      unfold countAddr countOffset
      rw [← ha.preset,hp,addr,addr,BitVec.ofNat_add];rfl
    obtain ⟨t,ht,path,x,r,m',sp'⟩ := regRead ha h2 (by unfold startHeader;rw [hp];decide)
      (sp1.trans (sp0.trans sp)) (by rw [m1,m0];exact before) _ 9 input (by decide)
      (by unfold inst startHeader;rw [hp];rfl) loc
    refine ⟨t,?_,?_,m'.trans (m1.trans m0),sp'.trans (sp1.trans sp0),x,fun k hk n16 nd =>
      (r k hk nd).trans ((r1 k hk n16).trans (r0 k hk n16))⟩
    · rw [show checkedHeader e = startHeader e+3 by unfold checkedHeader beforeCopy startHeader;rw [hp];rfl]
      exact ht
    · rw [loadSizeLog,ite_eq_left hp];exact p0.join (p1.join path)
  · have loc : get s 19 + addr 4400 = addr (countAddr a) := by
      unfold countAddr countOffset
      rw [state,← ha.preset,hp,addr,addr,addr,BitVec.ofNat_add]
      rfl
    obtain ⟨t,ht,path,x,r,m',sp'⟩ := readAt ha h (by unfold startHeader;rw [hp];decide)
      9 19 4400 (by decide) (by unfold inst startHeader;rw [hp];rfl) sp
      (inRead ha h input.fit input.readable) loc _ (input.agree (space ha) before)
    refine ⟨t,?_,?_,m',sp',x,fun k hk _ nd => r k hk nd⟩
    · rw [show checkedHeader e = startHeader e+1 by unfold checkedHeader beforeCopy startHeader;rw [hp];rfl]
      exact ht
    · rw [loadSizeLog,hp];exact path


abbrev multiply : Instr := .dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr
abbrev highRoom : Instr := .moveWide .W64 .MOVK (r 10) 16 16
theorem multiplyStep (pg : Program) (s : State) (one : get s 10 = 1) :
    pg.evalInst multiply s = (put s 9 (get s 9)).advancePC := by
  simp [multiply,Program.evalInst,execInstWithSvc,State.writeReg,State.readReg,lantern_app_store_slot.get] at one ⊢
  rw [one];simp

theorem highStep (pg : Program) (s : State) (zero : get s 10 = 0) :
    pg.evalInst highRoom s = (put s 10 1048576).advancePC := by
  simp [Program.evalInst,execInstWithSvc,highRoom,State.readReg,lantern_app_store_slot.get] at zero ⊢
  rw [zero];rfl


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
