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
private def actualPendingEnv (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) : Env :=
  { pendingEnv l p m s with execRun := Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.SailWalk ramWindowPred }

private theorem actualPendingVariant (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) :
    Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.VariantMatch (actualPendingEnv l p m s) p := by
  cases p
  · exact ⟨⟨none, .mainnet, some .gloas, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨none, .minimal, some .gloas, 1⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem actualPendingAdmissible (l : Placement) (a : Pending) (mem : Memory)
    (m : SailMachine) (s : CPU)
    (h : Admissible (CalleeTrace.argsList a) 0 (pendingSpec.readable mem a) (pendingSpec.writable mem a)
      (pendingEnv l a.preset m s) mem) :
    Admissible (Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.argsList a) 0 (pendingSpec.readable mem a) (pendingSpec.writable mem a)
      (actualPendingEnv l a.preset m s) mem := by
  exact ⟨h.board, h.view, h.placed, h.imageRead, h.memory, h.pc, h.argCount, h.argRegs, h.argFit,
    h.spAligned, h.stackBound, h.stackRAM, h.raEven, h.stackApart, h.dataApart, h.stackPerm,
    h.readPerm, h.writePerm⟩

/-- The actual call reaches the registered leaf with this public entry state. -/
def LeafControlAt (l : Placement) (a : Pending) (mem : Memory) (caller : CPU) (pcs : List Addr) : Prop :=
  ∃ mc sc fm fc evs,
    let e := actualPendingEnv l a.preset mc sc
    pendingSpec.entry mem a ∧ Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.machine.admissible e mem a ∧
    sc.pc = l.callee ∧ sc.reg 1#5 = l.caller + BitVec.ofNat 64 (callOffset a.preset + 8) ∧
    sc.reg 2#5 = caller.reg 2#5 ∧
    (∀ r : Nat, 13 ≤ r → r ≤ 17 → sc.reg (BitVec.ofNat 5 r) = caller.reg (BitVec.ofNat 5 r)) ∧
    Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.SailWalk ramWindowPred mc sc fm fc evs ∧
    evs.map Event.pc = pcs

theorem LeafControlAt.public {l : Placement} {a : Pending} {m₁ m₂ : Memory}
    {s₁ s₂ : CPU} {pcs₁ pcs₂ : List Addr}
    (left : LeafControlAt l a m₁ s₁ pcs₁) (right : LeafControlAt l a m₂ s₂ pcs₂)
    (inputs : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ a)
    (sp : s₁.reg 2#5 = s₂.reg 2#5)
    (args : ∀ r : Nat, 13 ≤ r → r ≤ 17 → s₁.reg (BitVec.ofNat 5 r) = s₂.reg (BitVec.ofNat 5 r)) :
    pcs₁ = pcs₂ := by
  obtain ⟨mc, sc, fm, fc, evs, entry₁, admitted₁, pc₁, ra₁, sp₁, args₁, walk₁, rfl⟩ := left
  obtain ⟨md, sd, fn, fd, trace, entry₂, admitted₂, pc₂, ra₂, sp₂, args₂, walk₂, rfl⟩ := right
  let e₁ := actualPendingEnv l a.preset mc sc
  let e₂ := actualPendingEnv l a.preset md sd
  have samePublic : SamePublic e₁ e₂ := by
    refine ⟨rfl, rfl, rfl, rfl, pc₁.trans pc₂.symm, ra₁.trans ra₂.symm, sp₁.trans (sp.trans sp₂.symm), ?_⟩
    intro r hr
    have bounds : 10 ≤ r ∧ r ≤ 17 := by
      simp only [lp64dArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases (by omega : r = 10 ∨ r = 11 ∨ r = 12 ∨ 13 ≤ r) with rfl | rfl | rfl | rge
    · exact ((admitted₁.1.2).argRegs 0 (by change 0 < 3; decide)).trans ((admitted₂.1.2).argRegs 0 (by change 0 < 3; decide)).symm
    · exact ((admitted₁.1.2).argRegs 1 (by change 1 < 3; decide)).trans ((admitted₂.1.2).argRegs 1 (by change 1 < 3; decide)).symm
    · exact ((admitted₁.1.2).argRegs 2 (by change 2 < 3; decide)).trans ((admitted₂.1.2).argRegs 2 (by change 2 < 3; decide)).symm
    · exact (args₁ r rge bounds.2).trans ((args r rge bounds.2).trans (args₂ r rge bounds.2).symm)
  exact Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.pcTrace_eq
    e₁ e₂ m₁ m₂ a entry₁ entry₂ admitted₁ admitted₂ samePublic inputs
    (f₁ := ⟨fm, fc⟩) (f₂ := ⟨fn, fd⟩) walk₁ walk₂

open Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder in
/-- The full leaf contract for one concrete segment of the caller trace. -/
def FullLeafCall (mem : Memory) (a : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args)
    (callee ra sp : Addr) (pcs : List Addr) : Prop :=
  ∃ (e : Env) (f : Final) (trace : List Event),
    let run := project e f.cpu trace
    e.cpu.pc = callee ∧ e.cpu.reg 1#5 = ra ∧ e.cpu.reg 2#5 = sp ∧ trace.map Event.pc = pcs ∧
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.spec.entry mem a ∧
    ABI.machine.admissible e mem a ∧ e.execRun e.sail e.cpu f.sail f.cpu trace ∧
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.spec.Guarantees
      .riscv64 ABI.stepBound (ABI.machine.stack e) mem a run ∧ ABI.machine.returned e f

theorem LeafControlAt.full {l : Placement} {a : Pending} {mem : Memory} {t : CPU} {pcs : List Addr}
    (h : LeafControlAt l a mem t pcs)
    (extent : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args)
    (args : extent.toArgs = a)
    (entry : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry mem extent)
    (grant : ∀ q, Within extent.state extent.stateBytes q → ramWindowPred q 1 = true) :
    FullLeafCall mem extent l.callee (l.caller + BitVec.ofNat 64 (callOffset a.preset + 8))
      (t.reg 2#5) pcs := by
  subst a
  obtain ⟨mc, sc, fm, fc, evs, _, admitted, pc, ra, sp, _, execution, hpcs⟩ := h
  let e := actualPendingEnv l extent.preset mc sc
  let f : Final := ⟨fm, fc⟩
  let run := project e f.cpu evs
  have actual : e.execRun e.sail e.cpu f.sail f.cpu evs := execution
  have admission : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible e mem extent := by
    refine ⟨admitted, fun q hq => ⟨grant q hq, ?_⟩⟩
    change ¬stack e q
    unfold stack
    have hz : e.bound = 0 := rfl
    omega
  have executed : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.exec e f run :=
    ⟨evs, actual, rfl⟩
  have checked := (Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal
    e mem extent entry admission).2 f run executed
  exact ⟨e, f, evs, pc, ra, sp, hpcs, entry, admission, actual, checked⟩

def callPCs (l : Placement) (p : Preset) : List Addr :=
  [l.caller + BitVec.ofNat 64 (callOffset p), l.caller + BitVec.ofNat 64 (callOffset p) + 4#64]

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
      (evs.filterMap Event.target = [l.callee]) ∧ SystemRegistersAgree m fm ∧
      (∃ pcs, LeafControlAt l (toCalleeArgs a (s.reg 2#5).toNat) s.mem s pcs ∧
        evs.map Event.pc = callPCs l a.preset ++ pcs) := by
  obtain ⟨m₂, s₂, hb, ha, hpc₂, hra, hmem₂, hregs₂, callSystem, hwalk₂⟩ := linked_call_walk hp board agree hload hpc
  let ca := toCalleeArgs a (s.reg 2#5).toNat
  let env := pendingEnv l a.preset m₂ s₂
  have hv : CalleeTrace.VariantMatch env ca.preset := pendingPlacement l a.preset m₂ s₂
  have hadm : Admissible (CalleeTrace.argsList ca) 0 (pendingSpec.readable s.mem ca) (pendingSpec.writable s.mem ca)
      env s.mem := hprepared m₂ s₂ hb ha hpc₂ hra hmem₂ hregs₂
  obtain ⟨fm, f, trace, hsplice, hw, hacc, hlen, htrace, hreturned, hnone, hsome⟩ :=
    CalleeTrace.callee_trace_run env s.mem ca hentry hv hadm
  let leaf := actualPendingEnv l a.preset m₂ s₂
  have variant : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.VariantMatch leaf ca.preset := actualPendingVariant l a.preset m₂ s₂
  have admitted := actualPendingAdmissible l ca s.mem m₂ s₂ hadm
  have image : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.fixEnv leaf := by
    obtain ⟨v, hv, _, himage⟩ := variant
    exact ⟨v, hv, himage⟩
  have leafAdmitted : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.machine.admissible leaf s.mem ca :=
    ⟨⟨image, admitted⟩, variant⟩
  obtain ⟨⟨actual, _, evs, leafWalk, _⟩, _⟩ :=
    Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.equal leaf s.mem ca hentry leafAdmitted
  have hactual : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.SailWalk ramWindowPred m₂ s₂ actual.sail actual.cpu evs := leafWalk
  have preserve := Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.sailWalk_preserves_system leaf s.mem ca hentry variant admitted hactual
  have same := CalleeTrace.dwalk_final_eq_of_generic hactual hw
  have fullSystem : SystemRegistersAgree m fm := callSystem.trans (same.1 ▸ preserve)
  let trace₀ : List Event := [⟨s.pc, s.reg 2#5, [], none⟩,
    ⟨s.pc + 4#64, s.reg 2#5, [], some l.callee⟩]
  have hret : f.pc = l.caller + BitVec.ofNat 64 (callOffset a.preset + 8) := hreturned.1.trans hra
  have hstate := hw.finalState
  refine ⟨fm, f, trace₀ ++ trace, hret, ?_, ?_, ?_, ?_, ?_, hstate.1, hstate.2, ?_, ?_, ?_, fullSystem, ?_⟩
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

  · refine ⟨evs.map Event.pc, ⟨m₂, s₂, actual.sail, actual.cpu, evs, hentry, leafAdmitted,
      hpc₂, hra, hregs₂ 2#5 (by decide), ?_, hactual, rfl⟩, ?_⟩
    · intro r hr hmax
      apply hregs₂
      intro he
      have ht := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 5)] at ht
      change r = 1 at ht
      omega
    · simp only [List.map_append, same.2.2.symm, trace₀, List.map_cons, List.map_nil, callPCs, hpc]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
