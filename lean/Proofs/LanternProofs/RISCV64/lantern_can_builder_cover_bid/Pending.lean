import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Call
import LanternReference.CanBuilderCoverBid

/-! Connect the decoded cover-bid call site to the proved pending-balance leaf. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Within addr)
open Lantern.Reference.CanBuilderCoverBid (Args toCalleeArgs)

abbrev Pending := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args
abbrev pendingSpec := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec
abbrev pendingOutcome := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome

def pendingEnv (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) : Env where
  sail := m
  cpu := s
  base := l.callee
  textBytes := CalleeTrace.fetchTextBytes p
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees ramWindowPred m s
  board := ScalarBoard m ∧ ∀ q, ramWindowPred q 1 = true → RAMWindow q 1
  placed := CalleeTrace.CodePlaced p l.callee s.mem
  imageRead := ∀ q, Within l.callee.toNat (CalleeTrace.fetchTextBytes p) q → ramWindowPred q 1 = true
  canRead := ramWindowPred
  canWrite := ramWindowPred
  execRun := CalleeTrace.CalleeWalk ramWindowPred

private theorem pendingPlacement (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) :
    CalleeTrace.VariantMatch (pendingEnv l p m s) p := by
  cases p
  · exact ⟨⟨none, .mainnet, some .gloas, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨none, .minimal, some .gloas, 1⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ramByte {base q : Addr} {n : Nat} (hram : RAMWindow base n)
    (hwithin : Within base.toNat n q) : RAMWindow q 1 := by
  obtain ⟨hbase, hend⟩ := hram
  obtain ⟨hstart, hstop⟩ := hwithin
  exact ⟨Nat.le_trans hbase hstart, by omega⟩

/-- The stack argument supplied by the cover-bid caller is the leaf's output.
The leaf takes no additional stack and requires the linked readable bytes. -/
theorem pending_admissible (l : Placement) (a : Pending) (mem : Memory) (mc : SailMachine) (sc : CPU)
    (hp : l.Valid a.preset) (hb : ScalarBoard mc) (ha : StateAgrees ramWindowPred mc sc)
    (hpc : sc.pc = l.callee) (hret : sc.reg 1#5 = l.caller + BitVec.ofNat 64 (callOffset a.preset + 8))
    (hmem : sc.mem = mem) (hcode : CalleeTrace.CodePlaced a.preset l.callee mem)
    (hstate : sc.reg 10#5 = addr a.state) (hidx : sc.reg 11#5 = addr a.builderIndex)
    (htmp : sc.reg 12#5 = addr a.out) (hsp : (sc.reg 2#5).toNat % 16 = 0)
    (hwin : RAMWindow (sc.reg 2#5) 0) (hentry : pendingSpec.entry mem a)
    (hread : ∀ q, pendingSpec.readable mem a q → RAMWindow q 1)
    (hwrite : ∀ q, pendingSpec.writable mem a q → RAMWindow q 1 ∧
      ¬Within l.callee.toNat (CalleeTrace.fetchTextBytes a.preset) q) :
    Admissible (CalleeTrace.argsList a) 0 (pendingSpec.readable mem a) (pendingSpec.writable mem a)
      (pendingEnv l a.preset mc sc) mem := by
  refine
    { board := ⟨hb, fun q hq => of_decide_eq_true hq⟩
      view := ha
      placed := by change CalleeTrace.CodePlaced a.preset l.callee sc.mem; rw [hmem]; exact hcode
      imageRead := fun q hq => decide_eq_true (ramByte hp.2.1 hq)
      memory := fun q => congrFun hmem q
      pc := by simp [pendingEnv, hpc]
      argCount := by change 3 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := hsp
      stackBound := rfl
      stackRAM := by simpa [pendingEnv, RAMWindow] using hwin
      raEven := ?_
      stackApart := fun q hq => False.elim (by
        change (sc.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (sc.reg 2#5).toNat at hq
        omega)
      dataApart := fun q hq => (hwrite q hq).2
      stackPerm := fun q hq => False.elim (by
        change (sc.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (sc.reg 2#5).toNat at hq
        omega)
      readPerm := fun q hq => decide_eq_true (hread q hq)
      writePerm := fun q hq => ⟨decide_eq_true (hwrite q hq).1, decide_eq_true (hwrite q hq).1⟩ }
  · intro i hi
    have hi3 : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hstate
    · exact hidx
    · exact htmp
  · intro x hx
    change x ∈ [a.state, a.builderIndex, a.out] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hstate := hentry.2.1
    have hindex := hentry.2.2.2.2.2.2.1
    have hout := hentry.2.2.2.2.2.2.2.2.1
    have hfixed : 0 < Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    unfold Lantern.Reference.Fits at hstate hindex hout
    rcases hx with rfl | rfl | rfl <;> omega
  · have hbase := hp.2.2.1
    have hfit := hp.1.2
    have heven : (callOffset a.preset + 8) % 2 = 0 := by cases a.preset <;> decide
    have hsmall : callOffset a.preset + 8 < 128 := by cases a.preset <;> decide
    have hmod : (callOffset a.preset + 8) % 2 ^ 64 = callOffset a.preset + 8 :=
      Nat.mod_eq_of_lt (Nat.lt_trans hsmall (by decide))
    have hsum : l.caller.toNat + (callOffset a.preset + 8) < 2 ^ 64 := by omega
    change (sc.reg 1#5).toNat % 2 = 0
    rw [hret, BitVec.toNat_add, BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt hsum]
    omega

/-- The real linked leaf returns to the caller's next instruction with the proved
pending-balance result. The continuation composes directly with the Sail caller walk. -/
theorem pending_call {l : Placement} {m : SailMachine} {s : CPU} {a : Args}
    (hp : l.Valid a.preset) (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l a.preset s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (callOffset a.preset))
    (hentry : pendingSpec.entry s.mem (toCalleeArgs a (s.reg 2#5).toNat))
    (hprepared : ∀ (mc : SailMachine) (sc : CPU), ScalarBoard mc → StateAgrees ramWindowPred mc sc →
      sc.pc = l.callee → sc.reg 1#5 = l.caller + BitVec.ofNat 64 (callOffset a.preset + 8) →
      sc.mem = s.mem → (∀ r ≠ 1#5, sc.reg r = s.reg r) →
      let ca := toCalleeArgs a (s.reg 2#5).toNat
      Admissible (CalleeTrace.argsList ca) 0 (pendingSpec.readable s.mem ca) (pendingSpec.writable s.mem ca)
        (pendingEnv l a.preset mc sc) s.mem) :
    ∃ fm f evs,
      f.pc = l.caller + BitVec.ofNat 64 (callOffset a.preset + 8) ∧
      evs.flatMap Event.accesses = CalleeTrace.expectedAccesses s.mem (toCalleeArgs a (s.reg 2#5).toNat) ∧
      evs.length = 2 + CalleeTrace.expectedSteps s.mem (toCalleeArgs a (s.reg 2#5).toNat) ∧
      (∀ gm g tail, CalleeTrace.SailDWalk ramWindowPred 0 fm f gm g tail →
        CalleeTrace.SailDWalk ramWindowPred 0 m s gm g (evs ++ tail)) ∧
      (pendingOutcome s.mem (toCalleeArgs a (s.reg 2#5).toNat) = none →
        (f.reg 10#5).toNat = Lantern.Reference.Status.INVALID_OVERFLOW ∧ f.mem = s.mem) ∧
      (∀ total, pendingOutcome s.mem (toCalleeArgs a (s.reg 2#5).toNat) = some total →
        total < 2 ^ 64 ∧ (f.reg 10#5).toNat = Lantern.Reference.Status.OK ∧
        f.mem = store64Mem s.mem (s.reg 2#5) (BitVec.ofNat 64 total)) ∧
      ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 1 → f.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ evs, ev.sp = s.reg 2#5) ∧
      (evs.filterMap Event.target = [l.callee]) := by
  obtain ⟨m₂, s₂, hb, ha, hpc₂, hra, hmem₂, hregs₂, hwalk₂⟩ := linked_call_walk hp board agree hload hpc
  let ca := toCalleeArgs a (s.reg 2#5).toNat
  let env := pendingEnv l a.preset m₂ s₂
  have hv : CalleeTrace.VariantMatch env ca.preset := pendingPlacement l a.preset m₂ s₂
  have hadm : Admissible (CalleeTrace.argsList ca) 0 (pendingSpec.readable s.mem ca) (pendingSpec.writable s.mem ca)
      env s.mem := hprepared m₂ s₂ hb ha hpc₂ hra hmem₂ hregs₂
  obtain ⟨fm, f, trace, hsplice, hw, hacc, hlen, htrace, hreturned, hnone, hsome⟩ :=
    CalleeTrace.callee_trace_run env s.mem ca hentry hv hadm
  let trace₀ : List Event := [⟨s.pc, s.reg 2#5, [], none⟩,
    ⟨s.pc + 4#64, s.reg 2#5, [], some l.callee⟩]
  have hret : f.pc = l.caller + BitVec.ofNat 64 (callOffset a.preset + 8) := hreturned.1.trans hra
  have hstate := hw.finalState
  refine ⟨fm, f, trace₀ ++ trace, hret, ?_, ?_, ?_, ?_, ?_, hstate.1, hstate.2, ?_, ?_, ?_⟩
  · simp only [trace₀, List.cons_append, List.nil_append, List.flatMap_cons, List.nil_append]
    exact hacc
  · rw [List.length_append, hlen]; rfl
  · intro gm g tail hw
    rw [List.append_assoc]
    exact hwalk₂ gm g _ (hsplice gm g tail hw)
  · intro h
    obtain ⟨hs, hm⟩ := hnone h
    exact ⟨hs, hm.trans hmem₂⟩
  · intro total h
    obtain ⟨hlt, hs, hm⟩ := hsome total h
    have haddr : addr ca.out = s.reg 2#5 := by
      change BitVec.ofNat 64 (s.reg 2#5).toNat = s.reg 2#5
      simp
    change f.mem = store64Mem s₂.mem (addr ca.out) (BitVec.ofNat 64 total) at hm
    rw [hmem₂, haddr] at hm
    exact ⟨hlt, hs, hm⟩

  · intro r hm hr
    exact (hreturned.2 r hm).trans (hregs₂ _ (fun h => hr (by
      have hn : r < 32 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht
      exact ht)))
  · intro ev he
    rcases List.mem_append.mp he with he | he
    · simp only [trace₀, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
    · exact (htrace ev he).2.trans (hregs₂ 2#5 (by decide))
  · have hnoneTrace : trace.filterMap Event.target = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      exact fun ev he => (htrace ev he).1
    rw [List.filterMap_append, hnoneTrace]
    rfl

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
