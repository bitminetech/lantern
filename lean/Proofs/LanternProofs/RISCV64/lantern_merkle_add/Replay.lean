import LanternProofs.RISCV64.lantern_merkle_add.Even
import LanternProofs.RISCV64.lantern_merkle_add.Odd

/-! Whole RISC-V execution, including the selected slot update and ABI return. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

def returnEvents (e : Env) : List Event :=
  ⟨caller e + 0xf4#64, localSP e, [], none⟩ :: restoreEvents (caller e) (e.cpu.reg 2#5)

def oddEvents (e : Env) (a : Args) (lvl : Nat) : List Event :=
  loopHeaderEvents (caller e) (e.cpu.reg 2#5) ++
    [⟨caller e + 0xc8#64, localSP e, [], none⟩, ⟨caller e + 0xcc#64, localSP e, [], none⟩,
      ⟨caller e + 0xce#64, localSP e, [], none⟩, ⟨caller e + 0xd0#64, localSP e, [], none⟩] ++
    copy32Events (caller e) (localSP e) (localSP e + 32#64) (addr (a.tree + 8 + 32 * lvl)) 0xd4

inductive LoopTrace (e : Env) (a : Args) : Nat → Nat → List Event → Prop where
  | out {lvl size : Nat} : MERKLE_DEPTH ≤ lvl → LoopTrace e a lvl size (returnEvents e)
  | odd {lvl size : Nat} : lvl < MERKLE_DEPTH → size % 2 = 1 →
      LoopTrace e a lvl size (oddEvents e a lvl ++ returnEvents e)
  | even {lvl size : Nat} {hash rest : List Event} : lvl < MERKLE_DEPTH → size % 2 = 0 →
      HashExecution e hash → LoopTrace e a (lvl + 1) (size / 2) rest →
      LoopTrace e a lvl size (evenEvents e a lvl hash ++ rest)

theorem SailWalk.unique {span : Nat} {cryptoBase shaBase : Addr} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk span cryptoBase shaBase m s mf1 sf1 evs1)
    (w2 : SailWalk span cryptoBase shaBase m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hne1 hs1 hr1 _ =>
    cases w2 with
    | last _ hs2 _ _ => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl, rfl⟩
    | step _ hs2 hr2 _ _ => rw [hs1] at hs2; cases hs2; exact absurd hr1 (by rw [hr2]; decide)
    | callSha eq _ _ => exact absurd eq hne1
  | step hne1 hs1 hr1 _ _ ih =>
    cases w2 with
    | last _ hs2 hr2 _ => rw [hs1] at hs2; cases hs2; exact absurd hr2 (by rw [hr1]; decide)
    | step _ hs2 _ _ rest2 =>
      rw [hs1] at hs2; cases hs2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callSha eq _ _ => exact absurd eq hne1
  | callSha eq wsha1 _ ih =>
    cases w2 with
    | last ne _ _ _ => exact absurd eq ne
    | step ne _ _ _ _ => exact absurd eq ne
    | callSha _ wsha2 rest2 =>
      obtain ⟨hm, hs, he⟩ := Lantern.RISCV64.lantern_sha256_short.SailWalk.unique wsha1 wsha2
      subst hm; subst hs; subst he
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

private theorem finishReturn {e : Env} {m a} (hr : RunEnv e m a)
    {ms s} (board : ScalarBoard ms) (agree : StateAgrees ramWindowPred ms s)
    (pc : s.pc = caller e + 0xf4#64) (sp : s.reg 2#5 = localSP e)
    (gp : s.reg 3#5 = e.cpu.reg 3#5) (tp : s.reg 4#5 = e.cpu.reg 4#5)
    (s0 : s.reg 8#5 = e.cpu.reg 8#5) (s11 : s.reg 27#5 = e.cpu.reg 27#5)
    (load : CallerLoaded (caller e) e.base s.mem)
    (r112 : read64Mem s.mem (s.reg 2#5 + 112#64) = e.cpu.reg 1#5)
    (r120 : read64Mem s.mem (s.reg 2#5 + 120#64) = e.cpu.reg 9#5)
    (r128 : read64Mem s.mem (s.reg 2#5 + 128#64) = e.cpu.reg 18#5)
    (r136 : read64Mem s.mem (s.reg 2#5 + 136#64) = e.cpu.reg 19#5)
    (r144 : read64Mem s.mem (s.reg 2#5 + 144#64) = e.cpu.reg 20#5)
    (r152 : read64Mem s.mem (s.reg 2#5 + 152#64) = e.cpu.reg 21#5)
    (r160 : read64Mem s.mem (s.reg 2#5 + 160#64) = e.cpu.reg 22#5)
    (r168 : read64Mem s.mem (s.reg 2#5 + 168#64) = e.cpu.reg 23#5)
    (r176 : read64Mem s.mem (s.reg 2#5 + 176#64) = e.cpu.reg 24#5)
    (r184 : read64Mem s.mem (s.reg 2#5 + 184#64) = e.cpu.reg 25#5)
    (r192 : read64Mem s.mem (s.reg 2#5 + 192#64) = e.cpu.reg 26#5) :
    ∃ f : Final, SailWalk e.textBytes (SHA e) e.base ms s f.sail f.cpu (returnEvents e) ∧
      Returned e f ∧ f.cpu.reg 10#5 = 0#64 ∧ f.cpu.mem = s.mem := by
  obtain ⟨fs, fc, walk, ret, regs, mem, _, _, status⟩ :=
    runEpilogue (caller e) hr.callerPlaced hr.callerEven (fun off h => stack_sp1_win hr off 8 h (by decide)) (stack_sp1_aligned hr)
      hr.hadm.raEven hr.notShort board agree pc sp gp tp s0 s11 load
      r112 r120 r128 r136 r144 r152 r160 r168 r176 r184 r192
  exact ⟨⟨fs, fc⟩, walk, ⟨ret, regs⟩, status, mem⟩

private theorem slotApart {a : Args} {lvl i j : Nat} (tree : Fits a.tree TREE_BYTES)
    (il : i < MERKLE_DEPTH) (hl : i ≠ lvl) (jl : j < 32) :
    ¬Within (a.tree + 8 + 32 * lvl) 32 (addr (a.tree + 8 + 32 * i + j)) := by
  unfold Fits TREE_BYTES MERKLE_DEPTH at tree
  unfold MERKLE_DEPTH at il
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
theorem replayLoop {e : Env} {m a} (hr : RunEnv e m a)
    (lvl size : Nat) (node : Root) (ms : SailMachine) (s : CPU)
    (board : ScalarBoard ms) (agree : StateAgrees ramWindowPred ms s)
    (loop : LoopState e m a lvl size node s (if lvl < MERKLE_DEPTH then 0x50 else 0xf4))
    (sz : size < 2 ^ 64) :
    ∃ (f : Final) (events : List Event), SailWalk e.textBytes (SHA e) e.base ms s f.sail f.cpu events ∧
      LoopTrace e a lvl size events ∧ Returned e f ∧ f.cpu.reg 10#5 = 0#64 ∧
      HoldsU64 f.cpu.mem a.tree (expectedSize m a.tree) ∧
      (∀ i : Fin MERKLE_DEPTH, HoldsRoot f.cpu.mem (a.tree + 8 + 32 * i.val)
        (climbLoop (readBranch m a.tree) lvl (MERKLE_DEPTH - lvl) size node)[i]) ∧
      (∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → f.cpu.mem p = m p) := by
  by_cases level : lvl < MERKLE_DEPTH
  · have header : LoopState e m a lvl size node s := by simpa only [ite_eq_left level] using loop
    have rem : MERKLE_DEPTH - lvl = (MERKLE_DEPTH - (lvl + 1)) + 1 := by omega
    by_cases odd : size % 2 = 1
    · obtain ⟨ms', u, bu, au, pc, sp, gp, tp, s0, s11, load, r112, r120, r128, r136, r144, r152,
        r160, r168, r176, r184, r192, held, changed, prepend⟩ :=
        stepOddToReturn hr board agree header level odd sz
      obtain ⟨f, walk, ret, status, mem⟩ :=
        finishReturn hr bu au pc sp gp tp s0 s11 load r112 r120 r128 r136 r144 r152 r160 r168 r176 r184 r192
      have fits : a.tree + 1288 ≤ 2 ^ 64 := hr.hentry.2.1
      refine ⟨f, oddEvents e a lvl ++ returnEvents e, prepend _ _ _ walk, .odd level odd, ret, status, ?_, ?_, ?_⟩
      · rw [mem]
        apply u64Frame (m₁ := s.mem) (by omega) _ loop.holdsSize
        intro p hp; apply changed; unfold Within at *; omega
      · rw [rem, climbLoop_step_odd _ _ _ _ _ level odd, mem]
        intro i
        by_cases pos : i.val = lvl
        · have fi : i = ⟨lvl, level⟩ := Fin.ext pos
          subst i
          change HoldsRoot u.mem (a.tree + 8 + 32 * lvl) ((readBranch m a.tree).set lvl node level)[lvl]
          rwa [Vector.getElem_set_self]
        · have ne : lvl ≠ i.val := Ne.symm pos
          change HoldsRoot u.mem (a.tree + 8 + 32 * i.val) ((readBranch m a.tree).set lvl node level)[i.val]
          rw [Vector.getElem_set_ne (hi := level) (hj := i.isLt) ne]
          apply holdsRoot_congr (m₁ := s.mem) _ (loop.holdsBranch i)
          exact fun j hj => (changed _ (slotApart hr.hentry.2.1 i.isLt pos hj)).symm
      · intro p noTree noStack
        have noSlot : ¬Within (a.tree + 8 + 32 * lvl) 32 p := fun hp => noTree (by
          unfold Within TREE_BYTES MERKLE_DEPTH at *; omega)
        rw [mem, changed p noSlot, loop.outside p noTree noStack]
    · have even : size % 2 = 0 := by omega
      obtain ⟨ms', u, hash, bu, au, next, transcript, prepend⟩ :=
        runEven hr board agree header level even sz
      obtain ⟨f, events, walked, trace, ret, status, count, branches, untouched⟩ :=
        replayLoop hr (lvl + 1) (size / 2) _ ms' u bu au next (by omega)
      refine ⟨f, evenEvents e a lvl hash ++ events, prepend _ _ _ walked, .even level even transcript trace,
        ret, status, count, ?_, untouched⟩
      rw [rem, climbLoop_step_even _ _ _ _ _ level even]
      have atLvl : (readBranch m a.tree)[lvl] = rootAt m (a.tree + 8 + 32 * lvl) :=
        readBranch_get m a.tree ⟨lvl, level⟩
      rw [atLvl]; exact branches
  · have pc : s.pc = caller e + 0xf4#64 := by simpa only [ite_eq_right level] using loop.pc
    obtain ⟨f, walked, ret, status, mem⟩ :=
      finishReturn hr board agree pc loop.sp loop.gp_eq loop.tp_eq loop.s0_eq loop.s11_eq loop.loaded
        loop.savedRa loop.savedS1 loop.savedS2 loop.savedS3 loop.savedS4 loop.savedS5 loop.savedS6
        loop.savedS7 loop.savedS8 loop.savedS9 loop.savedS10
    have z : MERKLE_DEPTH - lvl = 0 := by omega
    refine ⟨f, returnEvents e, walked, .out (by omega), ret, status, mem ▸ loop.holdsSize, ?_, ?_⟩
    · rw [mem, z, climbLoop_zero]; exact loop.holdsBranch
    · rw [mem]; exact loop.outside
termination_by MERKLE_DEPTH - lvl
decreasing_by omega

theorem replay {e : Env} {m a} (hr : RunEnv e m a) :
    ∃ (f : Final) (events : List Event), SailWalk e.textBytes (SHA e) e.base e.sail e.cpu f.sail f.cpu
      (prologueEvents (caller e) (e.cpu.reg 2#5) a ++ events) ∧
      LoopTrace e a 0 (expectedSize m a.tree) events ∧ Returned e f ∧
      result m a (f.cpu.reg 10#5).toNat f.cpu.mem ∧
      (∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → f.cpu.mem p = m p) := by
  obtain ⟨ms, s, board, agree, loop, prepend⟩ := eval_prologue hr
  have sz : expectedSize m a.tree < 2 ^ 64 := Nat.mod_lt _ (by decide)
  obtain ⟨f, events, walked, trace, ret, status, count, branch, untouched⟩ :=
    replayLoop hr 0 _ _ ms s board agree loop sz
  refine ⟨f, events, prepend _ _ _ walked, trace, ret, ⟨?_, count, branch⟩, untouched⟩
  rw [status]; rfl

end Lantern.Proofs.RISCV64.lantern_merkle_add
