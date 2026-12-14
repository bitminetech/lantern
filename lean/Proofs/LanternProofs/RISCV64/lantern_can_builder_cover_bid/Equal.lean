import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Eval

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def Observed (e : Env) (write : Bool) (data : List DataAccess) : List Address :=
  ((data.filter fun access => access.write == write).flatMap DataAccess.addresses).filter
    fun q => !decide (stack e q) && !decide (image e q)

def Permitted (frame : Addr) (mem : Memory) (a : Args) (data : List DataAccess) : Prop :=
  ∀ d ∈ data, ∀ q ∈ d.addresses,
    Within frame.toNat 112 q ∨ if d.write then spec.writable mem a q else spec.readable mem a q

private theorem permittedAppend {frame : Addr} {mem : Memory} {a : Args} {x y : List DataAccess}
    (hx : Permitted frame mem a x) (hy : Permitted frame mem a y) : Permitted frame mem a (x ++ y) := by
  intro d hd q hq
  exact (List.mem_append.mp hd).elim (fun hd => hx d hd q hq) (fun hd => hy d hd q hq)

private theorem permittedNil {frame : Addr} {mem : Memory} {a : Args} : Permitted frame mem a [] := by
  intro _ hd; cases hd

private theorem addressWord {base : Nat} (hf : Fits base 8) (write : Bool) {q : Addr}
    (hq : q ∈ (⟨write, addr base, 8⟩ : DataAccess).addresses) : Within base 8 q := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [← BitVec.ofNat_add]
  exact wordByte hf hj

private theorem frameFit {base : Addr} (h : RAMWindow base 112) {j : Nat} (hj : j < 11) :
    Fits (slotAddr base j).toNat 8 := by
  have := h.2
  unfold Fits
  rw [slotToNat base h j hj]
  omega

private theorem allowedFrame {frame : Addr} {mem : Memory} {a : Args} (h : RAMWindow frame 112)
    (w : Bool) : Permitted frame mem a (frameAccesses w frame 0 11) := by
  intro d hd q hq
  simp only [frameAccesses, List.mem_map, List.mem_range'] at hd
  obtain ⟨j, hj, rfl⟩ := hd
  have hj' : j < 11 := by
    obtain ⟨k, hk, hh⟩ := hj
    omega
  have hb : addr (slotAddr frame j).toNat = slotAddr frame j := by simp [addr]
  exact Or.inl (slotInside h hj' (addressWord (frameFit h hj') w (hb.symm ▸ hq)))

private theorem allowedOutput {frame : Addr} {mem : Memory} {a : Args} (h : spec.entry mem a) :
    Permitted frame mem a [⟨true, addr a.out, 8⟩] := by
  intro d hd q hq
  simp only [List.mem_singleton] at hd
  subst d
  exact Or.inr (addressWord (outputWord h).1 true hq)

private theorem allowedLookup {frame : Addr} {mem : Memory} {a : Args} (h : spec.entry mem a) :
    Permitted frame mem a (lookupAccesses a) := by
  intro d hd q hq
  simp only [lookupAccesses, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · obtain ⟨hf, _, hr⟩ := stateIndexWord h
    exact Or.inr (hr _ (addressWord hf false hq))
  · obtain ⟨hf, _, hr⟩ := countWord h
    exact Or.inr (hr _ (addressWord hf false hq))
  · obtain ⟨hf, _, hr⟩ := partWord h
    exact Or.inr (hr _ (addressWord hf false hq))

theorem leafEntryAt {l : Placement} {mem : Memory} {a : Args} {m : SailMachine} {s : CPU}
    (he : spec.entry mem a) (h : Context l a mem m s) :
    pendingSpec.entry mem (toCalleeArgs a (frameBase s).toNat) :=
  leafEntry he _ (tempFit h.frame) (by have := h.align; omega)
    (fun q hq => (h.frameSeparate q (tempInside hq)).2.2.1)

private theorem allowedLeaf {l : Placement} {mem : Memory} {a : Args} {m : SailMachine} {s : CPU}
    (he : spec.entry mem a) (h : Context l a mem m s) :
    Permitted (frameBase s) mem a (CalleeTrace.expectedAccesses mem (toCalleeArgs a (frameBase s).toNat)) := by
  intro d hd q hq
  obtain ⟨hr, hw⟩ := CalleeTrace.expectedAccesses_perms _ _ (leafEntryAt he h) d hd
  cases hw' : d.write
  · exact Or.inr (by simp only [Bool.false_eq_true, ite_false]; exact leafReadable mem a _ (hr hw' q hq))
  · exact Or.inl (tempInside (hw hw' q hq))

private theorem allowedTail {l : Placement} {mem : Memory} {a : Args} {m : SailMachine} {s : CPU}
    (he : spec.entry mem a) (h : Context l a mem m s) (hi : builderIndexVal mem a < buildersCount mem a)
    (pending : Nat) :
    Permitted (frameBase s) mem a (tailAccesses mem a (frameBase s) pending) := by
  unfold tailAccesses
  apply permittedAppend
  · intro d hd q hq
    simp only [balanceAccesses, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · obtain ⟨hf, _, hr⟩ := balanceWord he hi
      exact Or.inr (hr _ (addressWord hf false hq))
    · have hb : addr (frameBase s).toNat = frameBase s := by simp [addr]
      exact Or.inl (tempInside (addressWord (tempFit h.frame) false (hb.symm ▸ hq)))
  · split
    · exact permittedNil
    · intro d hd q hq
      simp only [bidAccesses, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · obtain ⟨hf, _, hr⟩ := bidWord he
        exact Or.inr (hr _ (addressWord hf false hq))
      · exact Or.inr (addressWord (outputWord he).1 true hq)

private theorem allowedData {l : Placement} {mem : Memory} {a : Args} {m : SailMachine} {s : CPU}
    (he : spec.entry mem a) (h : Context l a mem m s) :
    Permitted (frameBase s) mem a (expectedData mem a (frameBase s)) := by
  unfold expectedData
  apply permittedAppend _ (allowedFrame h.frame false)
  apply permittedAppend (permittedAppend (permittedAppend (allowedFrame h.frame true) (allowedOutput he)) (allowedLookup he))
  split
  · exact permittedNil
  · rename_i hno
    apply permittedAppend (allowedLeaf he h)
    split
    · exact permittedNil
    · rename_i pending _
      exact permittedAppend (allowedLookup he) (allowedTail he h (Nat.lt_of_not_ge hno) pending)

private theorem observedAllowed {e : Env} {frame : Addr} {mem : Memory} {a : Args} {ds : List DataAccess}
    {write : Bool} {q : Addr}
    (ha : Permitted frame mem a ds) (hframe : ∀ q, Within frame.toNat 112 q → stack e q)
    (hq : q ∈ Observed e write ds) :
    if write then spec.writable mem a q else spec.readable mem a q := by
  unfold Observed at hq
  obtain ⟨hqa, hqf⟩ := List.mem_filter.mp hq
  obtain ⟨d, hd, hqd⟩ := List.mem_flatMap.mp hqa
  obtain ⟨hd, hwrite⟩ := List.mem_filter.mp hd
  have hw : d.write = write := beq_iff_eq.mp hwrite
  rcases ha d hd q hqd with hf | hp
  · have := hframe q hf
    simp [this] at hqf
  · simpa only [hw] using hp

private theorem boundExpected (mem : Memory) (a : Args) : expectedLength mem a ≤ stepBound mem a := by
  have hn := CalleeTrace.expectedSteps_bound mem (toCalleeArgs a 0)
  unfold expectedLength stepBound
  split
  · omega
  · dsimp only
    split
    · omega
    · rename_i pending _
      have hp : tailSteps mem a pending ≤ 26 := by
        unfold tailSteps
        split
        · omega
        · split <;> omega
      omega

private theorem foldMaxBound {b : Nat} : ∀ (xs : List Nat) (n : Nat),
    n ≤ b → (∀ j ∈ xs, j ≤ b) → xs.foldl max n ≤ b
  | [], _, hn, _ => hn
  | x :: xs, n, hn, hx => foldMaxBound xs (max n x) (Nat.max_le.mpr ⟨hn, hx _ (List.mem_cons_self)⟩)
      (fun j hj => hx j (List.mem_cons_of_mem _ hj))

private theorem frameDepth (s : CPU) : (s.reg 2#5 - frameBase s).toNat = 112 := by
  unfold frameBase
  bv_omega

private theorem observedStack {e : Env} {trace : List Event}
    (hs : ∀ ev ∈ trace, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = frameBase e.cpu) : stackUse e trace ≤ 112 := by
  unfold stackUse
  apply foldMaxBound _ 0 (by decide)
  intro j hj
  obtain ⟨ev, he, rfl⟩ := List.mem_map.mp hj
  change (e.cpu.reg 2#5 - ev.sp).toNat ≤ 112
  rcases hs ev he with hl | hl
  · rw [hl, BitVec.sub_self]
    exact by decide
  · rw [hl, frameDepth]

private theorem configContext {e : Env} {mem : Memory} {a : Args} {l : Placement}
    (h : LinkedEntry e mem a l) : Context l a mem e.sail e.cpu := by
  apply entryContext
  rw [← h.config]
  exact h

private theorem configStack {e : Env} {mem : Memory} {a : Args} {l : Placement}
    (h : LinkedEntry e mem a l) (q : Addr) : stack e q ↔ Within (frameBase e.cpu).toNat 112 q := by
  have ha : LinkedEntry (callerEnv a.preset l e.sail e.cpu) mem a l := by rw [← h.config]; exact h
  have hf := stackFrame ha.abi q
  rwa [← h.config] at hf

private theorem envWalk {e : Env} {mem : Memory} {a : Args} {l : Placement}
    (h : LinkedEntry e mem a l) : e.execRun = Walk :=
  (congrArg Env.execRun h.config).trans rfl

private theorem callsOf {e : Env} {mem : Memory} {a : Args} {l : Placement} {trace : List Event}
    (h : LinkedEntry e mem a l) (ht : trace.filterMap Event.target = expectedTargets l mem a) :
    calls e trace = if buildersCount mem a ≤ builderIndexVal mem a then [] else [calleeSymbol] := by
  have hn : e.calleeName l.callee = calleeSymbol := by
    rw [congrArg Env.calleeName h.config]
    simp [callerEnv]
  unfold calls
  rw [← List.map_filterMap, ht]
  unfold expectedTargets
  split
  · rfl
  · simp only [List.map_cons, hn, List.map_nil]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e mem a he ⟨l, h⟩
  have hc := configContext h
  obtain ⟨fm, f, trace, walk, _, run⟩ := evaluate he hc
  have ex : Exec e ⟨fm, f⟩ (project e f trace) := ⟨trace, (envWalk h).symm ▸ walk, rfl⟩
  refine ⟨⟨_, _, ex⟩, ?_⟩
  intro f' r ⟨trace', walk', hr⟩
  have wa : Walk e.sail e.cpu f'.sail f'.cpu trace' := envWalk h ▸ walk'
  obtain ⟨hm, hf, ht⟩ := CalleeTrace.SailDWalk.unique walk wa
  have heq : f' = ⟨fm, f⟩ := by cases f'; cases hm; cases hf; rfl
  subst heq
  subst trace'
  rw [hr]
  have hd := allowedData he hc
  refine ⟨?_, run.retPC, run.regs⟩
  refine ⟨run.result, ?_, ?_, ?_, (fun _ _ hh => False.elim hh), (fun _ => rfl),
    ?_, observedStack run.stack, ?_, rfl⟩
  · intro q hq
    apply Or.inl
    change q ∈ Observed e true (trace.flatMap Event.accesses) at hq
    rw [run.accesses] at hq
    exact observedAllowed hd (fun q => (configStack h q).mpr) hq
  · intro q hq
    apply Or.inl
    change q ∈ Observed e false (trace.flatMap Event.accesses) at hq
    rw [run.accesses] at hq
    exact observedAllowed hd (fun q => (configStack h q).mpr) hq
  · intro q hw _ hs
    exact run.stable q (fun hf => hs ((configStack h q).mpr hf)) hw
  · intro c hmem
    change c ∈ calls e trace at hmem
    rw [callsOf h run.targets] at hmem
    split at hmem
    · cases hmem
    · have hname := List.mem_singleton.mp hmem
      subst c
      exact by decide
  · change trace.length ≤ stepBound mem a
    rw [run.steps]
    exact boundExpected mem a

/-- The actual caller execution preserves the modeled LP64D floating-point state,
FCSR, and the other modeled non-GPR system register files. -/
theorem exec_preserves_system (e : Env) (m : Memory) (a : Args)
    (entry : spec.entry m a) (admitted : machine.admissible e m a)
    {f : Final} {run : Lantern.Contract.Run} (executed : machine.exec e f run) :
    SystemRegistersAgree e.sail f.sail := by
  obtain ⟨l, loaded⟩ := admitted
  obtain ⟨_, _, _, walked, system, _⟩ := evaluate entry (configContext loaded)
  obtain ⟨_, actual, _⟩ := executed
  obtain ⟨same, _, _⟩ := CalleeTrace.SailDWalk.unique walked (envWalk loaded ▸ actual)
  exact same ▸ system

private theorem pubData {m₁ m₂ : Memory} {a : Args} (s : CPU)
    (inputs : PublicInputsAgree m₁ m₂ a) :
    buildersCount m₁ a = buildersCount m₂ a ∧ builderIndexVal m₁ a = builderIndexVal m₂ a ∧
    expectedData m₁ a (frameBase s) = expectedData m₂ a (frameBase s) ∧
    expectedLength m₁ a = expectedLength m₂ a := by
  have hc := inputs.count.symm
  have hidx : builderIndexVal m₂ a = builderIndexVal m₁ a := (inputs.leaf 0).index.symm
  have hpart := inputs.offset.symm
  have hbAddr : balanceAddr m₂ a = balanceAddr m₁ a := by simp [balanceAddr, builderAddr, hidx, hpart]
  have hbalance (hi : builderIndexVal m₁ a < buildersCount m₁ a) : selectedBalance m₂ a = selectedBalance m₁ a :=
    (inputs.balance hi).symm
  obtain ⟨hleaf, hsteps, hpend⟩ := CalleeTrace.full_publicInputs_eq (inputs.leaf (frameBase s).toNat)
  have hp : pendingOutcome m₁ (toCalleeArgs a 0) = pendingOutcome m₂ (toCalleeArgs a 0) :=
    (twoPhaseOutcome_out_irrel m₁ a 0 (frameBase s).toNat).trans
      (hpend.trans (twoPhaseOutcome_out_irrel m₂ a (frameBase s).toNat 0))
  have hstep : CalleeTrace.expectedSteps m₁ (toCalleeArgs a 0) = CalleeTrace.expectedSteps m₂ (toCalleeArgs a 0) := by
    rw [CalleeTrace.expectedSteps_out_irrel m₁ (toCalleeArgs a 0) (toCalleeArgs a (frameBase s).toNat) rfl rfl rfl,
      CalleeTrace.expectedSteps_out_irrel m₂ (toCalleeArgs a 0) (toCalleeArgs a (frameBase s).toNat) rfl rfl rfl]
    exact hsteps
  refine ⟨hc.symm, hidx.symm, ?_, ?_⟩
  · unfold expectedData
    rw [hc, hidx, hleaf]
    by_cases hh : buildersCount m₁ a ≤ builderIndexVal m₁ a
    · simp [hh]
    · simp only [hh, ite_false, hp]
      cases pendingOutcome m₂ (toCalleeArgs a 0)
      · rfl
      · simp only [tailAccesses, balanceAccesses, hbAddr, hbalance (Nat.lt_of_not_ge hh)]
  · unfold expectedLength
    rw [hc, hidx, hp, hstep]
    by_cases hh : buildersCount m₁ a ≤ builderIndexVal m₁ a
    · simp [hh]
    · simp only [hh, ite_false]
      cases pendingOutcome m₂ (toCalleeArgs a 0)
      · rfl
      · simp only [tailSteps, hbalance (Nat.lt_of_not_ge hh)]

/-- The concrete signed call segment satisfies the full pending-balance ABI. -/
theorem exec_checked_leaf (e : Env) (m : Memory) (a : AbiArgs)
    (entry : abiEntry m a) (admitted : machine.admissible e m a.toArgs)
    (grant : ∀ q, Within a.state a.stateBytes q → e.canRead q 1 = true ∧ ¬stack e q)
    (valid : builderIndexVal m a.toArgs < buildersCount m a.toArgs)
    {f : Final} {trace : List Event} (run : e.execRun e.sail e.cpu f.sail f.cpu trace) :
    ∃ (l : Placement) (leafMem : Memory) (pcs : List Addr),
      trace.map Event.pc = expectedPCs l m a.toArgs pcs ∧
      FullLeafCall leafMem (leafAbiArgs a (frameBase e.cpu).toNat) l.callee
        (l.caller + addr (callOffset a.preset + 8)) (frameBase e.cpu) pcs := by
  obtain ⟨l, h⟩ := admitted
  obtain ⟨_, _, chosen, walked, _, evaluated⟩ := evaluate (abiEntry_footprint entry) (configContext h)
  obtain ⟨_, _, rfl⟩ := CalleeTrace.SailDWalk.unique walked (envWalk h ▸ run)
  obtain ⟨pcs, leaf, hpcs⟩ := evaluated.control
  obtain ⟨leafMem, _, _, _, _, _, _, checked⟩ := leaf valid
  refine ⟨l, leafMem, pcs, hpcs, checked a rfl entry ?_⟩
  intro q hq
  obtain ⟨readable, disjoint⟩ := grant q hq
  have fixed : e.canRead = ramWindowPred := (congrArg Env.canRead h.config).trans rfl
  exact ⟨fixed ▸ readable, fun hs => disjoint ((configStack h q).mpr hs)⟩

private theorem controlPlacement {l₁ l₂ : Placement} (caller : l₁.caller = l₂.caller)
    (callee : l₁.callee = l₂.callee) (m : Memory) (a : Args) (s : CPU) (pcs : List Addr) :
    (LeafControl l₁ a m s pcs ↔ LeafControl l₂ a m s pcs) ∧
      expectedPCs l₁ m a pcs = expectedPCs l₂ m a pcs := by
  cases l₁
  cases l₂
  simp only at caller callee
  cases caller
  cases callee
  exact ⟨Iff.rfl, rfl⟩

/-- Exact executed PCs of the linked caller and of the registered leaf. -/
theorem pcTrace_eq (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args)
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (admitted₁ : machine.admissible e₁ m₁ a) (admitted₂ : machine.admissible e₂ m₂ a)
    (same : SamePublic e₁ e₂) (calleeLayout : e₁.calleeName = e₂.calleeName)
    (inputs : PublicInputsAgree m₁ m₂ a) {f₁ f₂ : Final} {tr₁ tr₂ : List Event}
    (walked₁ : e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu tr₁)
    (walked₂ : e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu tr₂) :
    tr₁.map Event.pc = tr₂.map Event.pc := by
  obtain ⟨l₁, h₁⟩ := admitted₁
  obtain ⟨l₂, h₂⟩ := admitted₂
  have hcaller : l₁.caller = l₂.caller := by
    have hb := same.1
    rw [h₁.config, h₂.config] at hb
    exact hb
  have hcallee : l₁.callee = l₂.callee := by
    have hs := congrFun calleeLayout l₁.callee
    rw [h₁.config, h₂.config] at hs
    by_contra heq
    simp [callerEnv, heq, calleeSymbol] at hs
  obtain ⟨fm₁, s₁, t₁, w₁, _, g₁⟩ := evaluate entry₁ (configContext h₁)
  obtain ⟨fm₂, s₂, t₂, w₂, _, g₂⟩ := evaluate entry₂ (configContext h₂)
  obtain ⟨_, _, rfl⟩ := CalleeTrace.SailDWalk.unique w₁ (envWalk h₁ ▸ walked₁)
  obtain ⟨_, _, rfl⟩ := CalleeTrace.SailDWalk.unique w₂ (envWalk h₂ ▸ walked₂)
  obtain ⟨p₁, leaf₁, hpcs₁⟩ := g₁.control
  obtain ⟨p₂, leaf₂, hpcs₂⟩ := g₂.control
  have count := inputs.count
  have index : builderIndexVal m₁ a = builderIndexVal m₂ a := (inputs.leaf 0).index
  have pending : pendingOutcome m₁ (toCalleeArgs a 0) = pendingOutcome m₂ (toCalleeArgs a 0) :=
    pendingOutcome_public (inputs.leaf 0)
  rw [hpcs₁, hpcs₂, ← (controlPlacement hcaller hcallee m₂ a e₂.cpu p₂).2]
  by_cases hbad : buildersCount m₁ a ≤ builderIndexVal m₁ a
  · simp only [expectedPCs, ← count, ← index, hbad, ite_true]
  · have hi := Nat.lt_of_not_ge hbad
    have hi₂ : builderIndexVal m₂ a < buildersCount m₂ a := by rwa [← index, ← count]
    have sp : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := same.2.2.2.2.2.2.1
    have frame : frameBase e₁.cpu = frameBase e₂.cpu := by unfold frameBase; rw [sp]
    have regs : ExtraArgsAgree e₁.cpu e₂.cpu := by
      intro r lo hu
      symm
      apply same.2.2.2.2.2.2.2
      simp only [lp64dArgRegs, List.mem_cons, List.not_mem_nil, or_false]
      omega
    have lp : p₁ = p₂ := LeafControl.public (leaf₁ hi)
      ((controlPlacement hcaller hcallee m₂ a e₂.cpu p₂).1.mpr (leaf₂ hi₂)) frame regs
      (inputs.leaf (frameBase e₁.cpu).toNat)
    simp only [expectedPCs, ← count, ← index, hbad, ite_false, lp, pending]
    cases pendingOutcome m₂ (toCalleeArgs a 0) with
    | none => rfl
    | some n => simp only [tailPCs, selectedBalance, inputs.balance hi]; rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ hpub ha ⟨tr₁, w₁, hr₁⟩ ⟨tr₂, w₂, hr₂⟩
  have c₁ := configContext h₁
  have c₂ := configContext h₂
  obtain ⟨fm₁, s₁, t₁, walk₁, _, g₁⟩ := evaluate he₁ c₁
  obtain ⟨fm₂, s₂, t₂, walk₂, _, g₂⟩ := evaluate he₂ c₂
  obtain ⟨_, _, ht₁⟩ := CalleeTrace.SailDWalk.unique walk₁ (envWalk h₁ ▸ w₁)
  obtain ⟨_, _, ht₂⟩ := CalleeTrace.SailDWalk.unique walk₂ (envWalk h₂ ▸ w₂)
  obtain ⟨hc, hi, hdata, hlen⟩ := pubData e₁.cpu (publicInputsAgree he₁ (fun q hp => ha q hp.inFootprint (fun h => h hp)))
  have himage (q : Addr) : image e₁ q = image e₂ q := by
    unfold image
    rw [hpub.1, hpub.2.1]
  have hstack (q : Addr) : stack e₁ q = stack e₂ q := by
    unfold stack
    rw [hpub.2.2.2.1, hpub.2.2.2.2.2.2.1]
  have hsp : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hframe : frameBase e₁.cpu = frameBase e₂.cpu := by
    unfold frameBase
    rw [hsp]
  have hobserved (write : Bool) (data : List DataAccess) :
      Observed e₁ write data = Observed e₂ write data := by
    unfold Observed
    apply List.filter_congr
    intro q _
    rw [decide_eq_decide.mpr (Iff.of_eq (hstack q)), decide_eq_decide.mpr (Iff.of_eq (himage q))]
  subst tr₁
  subst tr₂
  subst r₁
  subst r₂
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change Observed e₁ false (t₁.flatMap Event.accesses) = Observed e₂ false (t₂.flatMap Event.accesses)
    rw [g₁.accesses, g₂.accesses, hdata, hframe]
    exact hobserved _ _
  · change Observed e₁ true (t₁.flatMap Event.accesses) = Observed e₂ true (t₂.flatMap Event.accesses)
    rw [g₁.accesses, g₂.accesses, hdata, hframe]
    exact hobserved _ _
  · change calls e₁ t₁ = calls e₂ t₂
    rw [callsOf h₁ g₁.targets, callsOf h₂ g₂.targets, hc, hi]
  · change t₁.length = t₂.length
    rw [g₁.steps, g₂.steps, hlen]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
