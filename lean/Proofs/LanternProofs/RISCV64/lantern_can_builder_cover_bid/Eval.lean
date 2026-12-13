import LanternProofs.RISCV64.lantern_can_builder_cover_bid.BalanceFlow

/-! Whole-call execution and an architectural trace determined by the public
memory, argument addresses and entry stack pointer. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr HoldsU64)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def expectedData (mem : Memory) (a : Args) (frame : Addr) : List DataAccess :=
  frameAccesses true frame 0 11 ++ [⟨true, addr a.out, 8⟩] ++ lookupAccesses a ++
    (if buildersCount mem a ≤ builderIndexVal mem a then []
      else CalleeTrace.expectedAccesses mem (toCalleeArgs a frame.toNat) ++
        match pendingOutcome mem (toCalleeArgs a 0) with
        | none => []
        | some pending => lookupAccesses a ++ tailAccesses mem a frame pending) ++
    frameAccesses false frame 0 11

def expectedLength (mem : Memory) (a : Args) : Nat :=
  if buildersCount mem a ≤ builderIndexVal mem a then 43
  else
    let n := CalleeTrace.expectedSteps mem (toCalleeArgs a 0)
    match pendingOutcome mem (toCalleeArgs a 0) with
    | none => 51 + n
    | some pending => 53 + n + tailSteps mem a pending

def expectedTargets (l : Placement) (mem : Memory) (a : Args) : List Addr :=
  if buildersCount mem a ≤ builderIndexVal mem a then [] else [l.callee]

def initialPCs (l : Placement) (p : Preset) : List Addr :=
  prefixPCs l p ++ sitePCs l p (lookupSites false)

def initialCallPCs (l : Placement) (p : Preset) (leafPCs : List Addr) : List Addr :=
  initialPCs l p ++ sitePCs l p (selectSites false) ++ sitePCs l p callArgsSites ++
    callPCs l p ++ leafPCs ++ sitePCs l p [.callStatus]

def expectedPCs (l : Placement) (mem : Memory) (a : Args) (leafPCs : List Addr) : List Addr :=
  if buildersCount mem a ≤ builderIndexVal mem a then
    initialPCs l a.preset ++ statusPCs l a.preset .invalidIndex
  else
    initialCallPCs l a.preset leafPCs ++
      match pendingOutcome mem (toCalleeArgs a 0) with
      | none => epiloguePCs l a.preset .returned
      | some pending =>
        sitePCs l a.preset (lookupSites true) ++ sitePCs l a.preset (selectSites true) ++ tailPCs l mem a pending

structure Evaluates (l : Placement) (a : Args) (mem : Memory) (s f : CPU) (trace : List Event) : Prop where
  retPC : f.pc = s.reg 1#5
  regs : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)
  result : spec.result mem a (f.reg 10#5).toNat f.mem
  stable : ∀ q, ¬Within (frameBase s).toNat 112 q → ¬spec.writable mem a q → f.mem q = mem q
  accesses : trace.flatMap Event.accesses = expectedData mem a (frameBase s)
  targets : trace.filterMap Event.target = expectedTargets l mem a
  stack : ∀ ev ∈ trace, ev.sp = s.reg 2#5 ∨ ev.sp = frameBase s
  steps : trace.length = expectedLength mem a
  control : ∃ pcs, (builderIndexVal mem a < buildersCount mem a → LeafControl l a mem s pcs) ∧
    trace.map Event.pc = expectedPCs l mem a pcs

private theorem resultInvalid {mem : Memory} {a : Args} {f : CPU}
    (hbad : buildersCount mem a ≤ builderIndexVal mem a)
    (hs : (f.reg 10#5).toNat = 31) (ho : HoldsU64 f.mem a.out 0) :
    spec.result mem a (f.reg 10#5).toNat f.mem := by
  rw [spec_result_eq_expectedOutcome]
  simpa [expectedOutcome, hbad, Lantern.Reference.Status.INVALID_VALIDATOR_INDEX] using And.intro hs ho

private theorem resultPendingOverflow {mem : Memory} {a : Args} {f : CPU}
    (hbad : ¬buildersCount mem a ≤ builderIndexVal mem a)
    (hpend : pendingOutcome mem (toCalleeArgs a 0) = none)
    (hs : (f.reg 10#5).toNat = 4) (ho : HoldsU64 f.mem a.out 0) :
    spec.result mem a (f.reg 10#5).toNat f.mem := by
  rw [spec_result_eq_expectedOutcome]
  simpa [expectedOutcome, hbad, hpend, Lantern.Reference.Status.INVALID_OVERFLOW] using And.intro hs ho

private theorem resultPendingSome {mem : Memory} {a : Args} {f : CPU} {pending : Nat}
    (hbad : ¬buildersCount mem a ≤ builderIndexVal mem a)
    (hpend : pendingOutcome mem (toCalleeArgs a 0) = some pending)
    (hs : (f.reg 10#5).toNat = finalStatus pending) (ho : HoldsU64 f.mem a.out (finalOutput mem a pending)) :
    spec.result mem a (f.reg 10#5).toNat f.mem := by
  rw [spec_result_eq_expectedOutcome]
  have hp : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome mem (toCalleeArgs a 0) =
      some pending := hpend
  by_cases hov : 2 ^ 64 ≤ minDepositAmount + pending
  · simpa only [expectedOutcome, hbad, hp, finalStatus, finalOutput, hov, ite_true, ite_false,
      Lantern.Reference.Status.INVALID_OVERFLOW] using And.intro hs ho
  · by_cases hlow : selectedBalance mem a < minDepositAmount + pending
    · have hh : builderBalance mem a (builderIndexVal mem a) < minDepositAmount + pending := hlow
      simpa only [expectedOutcome, hbad, hp, finalStatus, finalOutput, hov, hlow, hh, ite_false, ite_true,
        Lantern.Reference.Status.OK, Bool.false_eq_true] using And.intro hs ho
    · have hn : ¬builderBalance mem a (builderIndexVal mem a) < minDepositAmount + pending := hlow
      have hz : (f.reg 10#5).toNat = 0 := by simpa only [finalStatus, hov, ite_false] using hs
      unfold finalOutput at ho
      simp only [hov, hn, ite_false, selectedBalance] at ho
      simp only [expectedOutcome, hbad, hp, hov, hn, ite_false, Lantern.Reference.Status.OK]
      refine ⟨hz, ?_⟩
      by_cases hcover : bidAmountVal mem a ≤ builderBalance mem a (builderIndexVal mem a) -
          (minDepositAmount + pending)
      · simp only [hcover, ite_true] at ho
        rwa [decide_eq_true hcover, ite_eq_left rfl]
      · simp only [hcover, ite_false] at ho
        rwa [decide_eq_false hcover, ite_eq_right (by decide)]

theorem evaluate {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) :
    ∃ fm f trace, Walk m s fm f trace ∧ SystemRegistersAgree m fm ∧ Evaluates l a mem s f trace := by
  obtain ⟨mp, p, trP, pb, pa, pf, pl, ppc, po, pacc, plen, ptarget, psp, ppcs, pargs⟩ := runPrefix entry h
  obtain ⟨mi, i, trI, ib, ia, iflow, il, imem, ipc, itable, iindex, iacc, ilen, itarget, isp, ipcs, iargs, ir17⟩ :=
    lookupRun entry h pl false mp pb pa ppc
  have io : HoldsU64 i.mem a.out 0 := imem.symm ▸ po
  by_cases hbad : buildersCount mem a ≤ builderIndexVal mem a
  · have ipc' : i.pc = l.caller + addr ((statusSite .invalidIndex).offset a.preset) := by
      simpa [lookupExit, hbad, statusSite] using ipc
    obtain ⟨fm, f, trF, fw, fsys, ft⟩ := statusRun h il mi ib ia .invalidIndex ipc' 0 io
    refine ⟨fm, f, _, pf.walk fm f _ (iflow.walk fm f trF fw), pf.system.trans (iflow.system.trans fsys), ft.retPC, ft.regs,
      resultInvalid hbad ft.status ft.output, ft.stable, ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.flatMap_append, pacc, iacc, ft.accesses, expectedData, hbad, List.append_assoc]
    · simp [List.filterMap_append, ptarget, itarget, ft.targets, expectedTargets, hbad]
    · intro ev he
      simp only [List.mem_append] at he
      rcases he with he | he | he
      · exact psp ev he
      · exact Or.inr (isp ev he)
      · exact ft.stack ev he
    · simp [List.length_append, plen, ilen, ft.steps, expectedLength, hbad]
    · refine ⟨[], fun h => False.elim ((Nat.not_lt_of_ge hbad) h), ?_⟩
      simp [List.map_append, ppcs, ipcs, ft.control, expectedPCs, hbad, initialPCs, List.append_assoc]
  · have ipc' : i.pc = l.caller + addr (Site.offset a.preset (.stride false)) := by
      simpa [lookupExit, hbad] using ipc
    obtain ⟨mj, j, trJ, jb, ja, jf, jl, jm, jpc, _, jacc, jlen, jtarget, jsp, jpcs, jargs, jr17⟩ :=
      selectRun h il false mi ib ia ipc' itable iindex
    obtain ⟨mk, k, trK, kb, ka, kf, kl, km, kpc, kr10, kr11, kr12, kacc, klen, ktarget, ksp, kpcs, kargs, kr17⟩ :=
      setupCall h jl mj jb ja jpc
    obtain ⟨mc, c, trC, cb, ca, cf, lc⟩ := leafRun entry h kl mk kb ka kpc kr10 kr11 kr12
      (pargs.trans (iargs.trans (jargs.trans kargs))) (kr17.trans (jr17.trans ir17))
    have co : HoldsU64 c.mem a.out 0 := by rw [HoldsU64, lc.out, km, jm]; exact io
    obtain ⟨md, d, trD, db, da, df, dl, dm, ds, dpc, dacc, dlen, dtarget, dsp, dpcs⟩ :=
      postcallRun h lc.localState mc cb ca lc.pc
    have dOut : HoldsU64 d.mem a.out 0 := dm.symm ▸ co
    let first := trP ++ (trI ++ (trJ ++ (trK ++ (trC ++ trD))))
    obtain ⟨leafPCs, leafControl, leafExact⟩ := lc.control
    have firstPCs : first.map Event.pc = initialCallPCs l a.preset leafPCs := by
      simp [first, List.map_append, ppcs, ipcs, jpcs, kpcs, leafExact, dpcs, initialCallPCs, initialPCs,
        List.append_assoc]
    have firstAcc : first.flatMap Event.accesses = frameAccesses true (frameBase s) 0 11 ++
        [⟨true, addr a.out, 8⟩] ++ lookupAccesses a ++ CalleeTrace.expectedAccesses mem (toCalleeArgs a (frameBase s).toNat) := by
      simp [first, List.flatMap_append, pacc, iacc, jacc, kacc, lc.accesses, dacc, List.append_assoc]
    have firstLen : first.length = 38 + CalleeTrace.expectedSteps mem (toCalleeArgs a 0) := by
      simp only [first, List.length_append, plen, ilen, jlen, klen, lc.len, dlen]
      omega
    have firstTargets : first.filterMap Event.target = [l.callee] := by
      simp [first, List.filterMap_append, ptarget, itarget, jtarget, ktarget, lc.targets, dtarget]
    have firstSp : ∀ ev ∈ first, ev.sp = s.reg 2#5 ∨ ev.sp = frameBase s := by
      intro ev he
      simp only [first, List.mem_append] at he
      rcases he with he | he | he | he | he | he
      · exact psp ev he
      · exact Or.inr (isp ev he)
      · exact Or.inr (jsp ev he)
      · exact Or.inr (ksp ev he)
      · exact Or.inr (lc.stack ev he)
      · exact Or.inr (dsp ev he)
    have firstWalk : Continues m s md d first := by
      refine ⟨pf.system.trans (iflow.system.trans (jf.system.trans (kf.system.trans
        (cf.system.trans df.system)))), ?_⟩
      intro fm f tail fw
      simp only [first, List.append_assoc]
      exact pf.walk fm f _ (iflow.walk fm f _ (jf.walk fm f _ (kf.walk fm f _ (cf.walk fm f _ (df.walk fm f tail fw)))))
    cases hp : pendingOutcome mem (toCalleeArgs a 0) with
    | none =>
      have dc : d.reg 10#5 = 4#64 := ds.trans (lc.overflow hp)
      have hdp : d.pc = l.caller + addr (epilogueOffset a.preset .returned) := by
        rw [lc.overflow hp, ite_eq_right (by decide)] at dpc
        exact dpc
      obtain ⟨fm, f, trF, fw, fsys, ft⟩ := epilogueRun h dl md db da .returned hdp 4 0 (by rw [dc]; rfl) dOut
      refine ⟨fm, f, _, firstWalk.walk fm f trF fw, firstWalk.system.trans fsys, ft.retPC, ft.regs,
        resultPendingOverflow hbad hp ft.status ft.output, ft.stable, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatMap_append, firstAcc, ft.accesses, expectedData, hbad, hp, List.append_assoc]
      · simp [List.filterMap_append, firstTargets, ft.targets, expectedTargets, hbad]
      · intro ev he
        exact (List.mem_append.mp he).elim (firstSp ev) (ft.stack ev)
      · simp only [List.length_append, firstLen, ft.steps, expectedLength, hbad, ite_false, hp]
        omega
      · refine ⟨leafPCs, fun _ => leafControl, ?_⟩
        simp only [List.map_append, firstPCs, ft.control, expectedPCs, hbad, ite_false, hp]
    | some pending =>
      obtain ⟨hpBound, hcstat, hcword⟩ := lc.amount pending hp
      have hdp : d.pc = l.caller + addr (lookupStart a.preset true) := by rw [hcstat, ite_eq_left rfl] at dpc; exact dpc
      obtain ⟨mq, q, trQ, qb, qa, qf, ql, qm, qpc, qtable, qindex, qacc, qlen, qtarget, qsp, qpcs, _, _⟩ :=
        lookupRun entry h dl true md db da hdp
      have hqp : q.pc = l.caller + addr (Site.offset a.preset (.stride true)) := by
        simpa [lookupExit, hbad] using qpc
      obtain ⟨mr, r, trR, rb, ra, rf, rl, rm, rpc, rbaddr, racc, rlen, rtarget, rsp, rpcs, _, _⟩ :=
        selectRun h ql true mq qb qa hqp qtable qindex
      have hrword : read64Mem r.mem (frameBase s) = addr pending := by rw [rm, qm, dm]; exact hcword
      have hrout : HoldsU64 r.mem a.out 0 := by rw [rm, qm]; exact dOut
      obtain ⟨fm, f, trF, fw, fsys, ft⟩ :=
        balanceTail entry h rl mr rb ra rpc (Nat.lt_of_not_ge hbad) rbaddr pending hpBound hrword hrout
      refine ⟨fm, f, _, firstWalk.walk fm f _ (qf.walk fm f _ (rf.walk fm f trF fw)),
        firstWalk.system.trans (qf.system.trans (rf.system.trans fsys)), ft.retPC, ft.regs,
        resultPendingSome hbad hp ft.status ft.output, ft.stable, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatMap_append, firstAcc, qacc, racc, ft.accesses, expectedData, hbad, hp, List.append_assoc]
      · simp [List.filterMap_append, firstTargets, qtarget, rtarget, ft.targets, expectedTargets, hbad]
      · intro ev he
        simp only [List.mem_append] at he
        rcases he with he | he | he | he
        · exact firstSp ev he
        · exact Or.inr (qsp ev he)
        · exact Or.inr (rsp ev he)
        · exact ft.stack ev he
      · simp only [List.length_append, firstLen, qlen, rlen, ft.steps, expectedLength, hbad, ite_false, hp]
        omega
      · refine ⟨leafPCs, fun _ => leafControl, ?_⟩
        simp only [List.map_append, firstPCs, qpcs, rpcs, ft.control, expectedPCs, hbad, ite_false, hp, List.append_assoc]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
