import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.SelectOps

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

open Lantern.Proofs.ARM64.lantern_app_store_slot (subC addRegStep movZStep)
open Lantern.ARM64



attribute [local irreducible] selected stride Lantern.Reference.GetCommitteeCountPerSlot.row

abbrev pair (x y b : Nat) (off : BitVec 64) : Instr :=
  .ldp .W64 false (r x) (r y) (.Offset (r b) off)
theorem pairStep (p : Program) (s : State) (x y b : Nat) (off : BitVec 64)
    (ha : s.mem.canRead (get s b + off) 8 = true)
    (hb : s.mem.canRead (get s b + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (r x) (r y) (.Offset (r b) off)) s =
      (put (put s x (s.mem.read64 (get s b + off)))
        y (s.mem.read64 (get s b + off + 8#64))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 b)) + off) 8 = true at ha
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 b)) + off + 8#64) 8 = true at hb
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, argReg, put, ha, hb];rfl



theorem stackRead (ha : Admitted e m a) (h : Ready e i s)
    (lo : frame e ≤ p) (hi : p + 8 ≤ frame e + 336) :
    s.mem.canRead (addr p) 8 = true := by
  have ft := frameFit ha
  have f : Fits p 8 := by unfold Fits at *;omega
  apply canRead8_of_canRead1 _ _
  intro k hk
  have w := ForkDataRoot.byteIn f hk
  exact h.stable.read (ha.entry.stackPerm _ (inFrame ha (by unfold Within addr at *;omega))).1

theorem wordRead (s : State) (p : Nat) :
    s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]

theorem readPair (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (x y b off : Nat) (xs : x < 31) (ys : y < 31) (ne : x ≠ y)
    (ins : inst e i = pair x y b (addr off)) (loc : get s b + addr off = addr p)
    (lo : frame e ≤ p) (up : p + 16 ≤ frame e + 336) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8 ++ rd (p+8) 8)] ∧
      get t x = addr (u64At s.mem.read8 p) ∧ get t y = addr (u64At s.mem.read8 (p+8)) ∧
      (∀ k, k < 31 → k ≠ x → k ≠ y → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have more : get s b + addr off + 8#64 = addr (p+8) := by rw [loc];exact (BitVec.ofNat_add ..).symm
  have act := pairStep e.env.prog s x y b (addr off) (by rw [loc];exact stackRead ha h lo (by omega))
    (by rw [more];exact stackRead ha h (by omega) (by omega))
  rw [more,loc,wordRead,wordRead] at act
  have distinct (k l : Nat) (hk : k < 31) (hl : l < 31) (hne : k ≠ l) :
      BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l := by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  refine ⟨_,⟨forward (s := put (put s x _) y _) h.pc,h.running,h.stable⟩,
    one ha h hi ins rfl rfl act ?_,?_,?_,?_,rfl,rfl⟩
  · change Event.mk s.pc s.sp [⟨false,get s b+addr off,8⟩,⟨false,get s b+addr off+8#64,8⟩] none = _
    rw [h.pc,sp,more,loc];rfl
  · rw [getNext,getPutOther _ _ _ _ (distinct x y xs ys ne),getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · rw [getNext,getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · intro k hk dx dy
    rw [getNext,getPutOther _ _ _ _ (distinct k y hk ys dy),getPutOther _ _ _ _ (distinct k x hk xs dx)]

theorem zeroIndex (x : BitVec 64) :
    (AddWithCarry64 x 1 false).2.z = true ↔ x = -1 := by
  change ((AddWithCarry64 x 1 false).1 == 0) = true ↔ _
  rw [addWithCarry64_false_res,beq_iff_eq]
  bv_omega

theorem toScan (ha : Admitted e m a) (h : Ready e (pickPC e 6) s)
    (sp : s.sp = addr (frame e)) (flag : Prop) [Decidable flag] (test : get s 0 = 0 ↔ flag) :
    Jumped e s (pickPC e 6) (if flag then startCheck e else pickPC e 7) := by
  let t := s.setPC (atPC e (if flag then startCheck e else pickPC e 7))
  have code : inst e (pickPC e 6) = .cbz .W64 false (r 0) 12 := by
    unfold inst pickPC;cases e.pr <;> rfl
  have step : e.env.prog.evalInst (.cbz .W64 false (r 0) 12) s =
      if get s 0 = 0 then s.setPC (s.pc+12) else s.advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq]
  have cpu : e.env.prog.evalInst (.cbz .W64 false (r 0) 12) s = t := by
    rw [step]
    have dest : s.pc + 12 = atPC e (startCheck e) := by
      rw [h.pc];unfold atPC pickPC startCheck;rw [BitVec.add_assoc];cases e.pr <;> rfl
    have next : s.pc + 4 = atPC e (pickPC e 7) := forward h.pc
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),dest,ite_eq_left yes]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes,← next];rfl
  exact ⟨t,⟨rfl,h.running,h.stable⟩,one ha h (by unfold pickPC;cases e.pr <;> decide) code rfl rfl cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩),rfl,rfl,fun _ => rfl⟩

theorem toCount (ha : Admitted e m a) (h : Ready e (pickPC e 8) s)
    (sp : s.sp = addr (frame e)) : Jumped e s (pickPC e 8) (pos e 10) := by
  let d : BitVec 64 := if e.pr = .mainnet then 92 else 76
  have code : inst e (pickPC e 8) = .b d := by unfold inst pickPC d;cases e.pr <;> rfl
  have cpu : e.env.prog.evalInst (.b d) s = s.setPC (atPC e (pos e 10)) := by
    change s.setPC (s.pc+d) = _
    rw [h.pc];unfold atPC pickPC pos d;rw [BitVec.add_assoc];cases e.pr <;> rfl
  exact ⟨s.setPC (atPC e (pos e 10)),⟨rfl,h.running,h.stable⟩,one ha h (by unfold pickPC;cases e.pr <;> decide) code rfl rfl cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩),rfl,rfl,fun _ => rfl⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
