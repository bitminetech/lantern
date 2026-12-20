import LanternProofs.GetCommitteeCountPerSlot.Header
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Result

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

attribute [local irreducible] baseOffset

open Lantern.Proofs.ARM64.lantern_app_store_slot (subC movZStep addRegStep getNext getPutSame getPutOther)
open Lantern.ARM64

abbrev startCheck (e : Setup) := if e.pr = .mainnet then 78 else 76
abbrev checkLimit (e : Setup) := if e.pr = .mainnet then 81 else 77
abbrev startIndex (e : Setup) := if e.pr = .mainnet then 84 else 80
abbrev afterIndex (e : Setup) := if e.pr = .mainnet then 87 else 81

def regLoad (d : Nat) : Instr := .ldr .W64 .X64 false (r d) (.RegOffset (r 19) (r 16) .UXTX 0)
def extendHigh : Instr := .moveWide .W64 .MOVK (r 16) 8 16

theorem regLoadEval (pg : Program) (s : State) (d : Nat)
    (ok : s.mem.canRead (get s 19 + get s 16) 8 = true) :
    pg.evalInst (regLoad d) s =
      (put s d (s.mem.read64 (get s 19 + get s 16))).advancePC := by
  simp [lantern_app_store_slot.get,argReg] at ok
  simp [regLoad,Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,ok,lantern_app_store_slot.get,argReg,extendVal]
  rfl

theorem extendEval (pg : Program) (s : State) (v : BitVec 64)
    (h : get s 16 = v) (small : v = 304 ∨ v = 296) :
    pg.evalInst extendHigh s = (put s 16 (524288+v)).advancePC := by
  rcases small with rfl|rfl <;>
    simp [Program.evalInst,execInstWithSvc,extendHigh,State.readReg,lantern_app_store_slot.get] at h ⊢ <;>
    rw [h] <;> rfl

abbrev limit (p : Preset) : Instr :=
  if p = .mainnet then .addSubImm .W64 .SUBS .xzr (r 5) 2 true
  else .addSubImm .W64 .SUBS .xzr (r 5) 64 false

theorem testLimit (pg : Program) (s : State) (p : Preset) :
    pg.evalInst (limit p) s = (s.setPState (cmpState (get s 5) (addr (low p)))).advancePC := by
  cases p <;> rfl

theorem regRead (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (before : Before (stack e.env) m s.mem.read8)
    (v d : Nat) (input : Input a m p v) (hd : d < 31) (c : inst e i = regLoad d)
    (loc : get s 19 + get s 16 = addr p) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have perm := inRead ha h input.fit input.readable
  have val := input.agree (space ha) before
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi c rfl rfl d hd _ ?_ _ ?_
  · rw [regLoadEval _ _ _ (loc.symm ▸ perm),loc,data]
  · apply Event.mk.injEq .. |>.mpr
    refine ⟨h.pc,sp,?_,rfl⟩
    apply congrArg (fun x => [DataAccess.mk false x 8])
    simp only [evalAddrMode,extendVal,BitVec.shiftLeft_zero]
    exact loc

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
