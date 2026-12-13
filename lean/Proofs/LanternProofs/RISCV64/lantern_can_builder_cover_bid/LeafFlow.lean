import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Flow

/-! Calling the pending-balance proof with the caller's stack word and
preserving the surrounding saved registers, output and input memory. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder
  (builderPendingWithdrawalsOffset builderPendingWithdrawalsCountOffset)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem twoPhaseOutcome_out_irrel
    (m : Lantern.Reference.Memory) (a : Args) (o1 o2 : Nat) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a o1) =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a o2) := by
  have hw : ∀ rem idx acc,
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o1) acc idx rem =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o2) acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc; rfl
    | succ rem ih =>
      intro idx acc
      simp only [Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome]
      have hbi : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o1) =
          Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o2) := rfl
      have hwi : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m (toCalleeArgs a o1) idx =
          Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m (toCalleeArgs a o2) idx := rfl
      have hwa : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m (toCalleeArgs a o1) idx =
          Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m (toCalleeArgs a o2) idx := rfl
      rw [hbi, hwi, hwa]
      split
      · split
        · exact ih _ _
        · rfl
      · exact ih _ _
  have hp : ∀ rem idx acc,
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m (toCalleeArgs a o1) acc idx rem =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m (toCalleeArgs a o2) acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc; rfl
    | succ rem ih =>
      intro idx acc
      simp only [Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome]
      have hbi : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o1) =
          Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o2) := rfl
      have hpi : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m (toCalleeArgs a o1) idx =
          Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m (toCalleeArgs a o2) idx := rfl
      have hpa : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentAmount m (toCalleeArgs a o1) idx =
          Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentAmount m (toCalleeArgs a o2) idx := rfl
      rw [hbi, hpi, hpa]
      split
      · split
        · exact ih _ _
        · rfl
      · exact ih _ _
  simp only [Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
  have hpc : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o1) =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o2) := rfl
  rw [hpc, hw]
  cases Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o2) 0 0
      (Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o2)) with
  | none => rfl
  | some acc => exact hp _ _ _

private theorem partMetadata {old new : Memory} {a : Args}
    (entry : spec.entry old a) (same : ∀ q, spec.readable old a q → new q = old q) (out : Nat) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset new (toCalleeArgs a out) =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset old (toCalleeArgs a out) ∧
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount new (toCalleeArgs a out) =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount old (toCalleeArgs a out) := by
  obtain ⟨hf, _, hr⟩ := stateWord entry (off := builderPendingWithdrawalsOffset a.preset)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  obtain ⟨hfc, _, hrc⟩ := stateWord entry (off := builderPendingWithdrawalsCountOffset a.preset)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  exact ⟨readWordAgree hf (fun q hq => same q (hr q hq)), readWordAgree hfc (fun q hq => same q (hrc q hq))⟩

theorem tempInside {base q : Addr} (h : Within base.toNat 8 q) : Within base.toNat 112 q := by
  unfold Within at h ⊢
  omega

theorem tempFit {base : Addr} (h : RAMWindow base 112) : Fits base.toNat 8 := by
  have := h.2
  unfold Fits
  omega

theorem tempByteRAM {base q : Addr} (h : RAMWindow base 112) (hq : Within base.toNat 8 q) :
    RAMWindow q 1 := by
  rcases h with ⟨hl, hu⟩
  unfold Within at hq
  exact ⟨by omega, by omega⟩

theorem savedNotTemp {base q : Addr} (h : RAMWindow base 112) {j : Nat} (hj : j < 11)
    (hq : Within (slotAddr base j).toNat 8 q) : ¬Within base.toNat 8 q := by
  rw [slotToNat base h j hj] at hq
  unfold Within at hq ⊢
  omega

theorem setupCall {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset .argState)) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LocalState l a mem s f ∧ f.mem = t.mem ∧ f.pc = l.caller + addr (callOffset a.preset) ∧
      f.reg 10#5 = addr a.state ∧ f.reg 11#5 = addr a.builderIndex ∧ f.reg 12#5 = frameBase s ∧
      trace.flatMap Event.accesses = [] ∧ trace.length = 3 ∧ trace.filterMap Event.target = [] ∧
      (∀ ev ∈ trace, ev.sp = frameBase s) := by
  obtain ⟨fm, fb, fa, flow⟩ := runBlock _ mt t h.valid tb ta (callArgsReady a.preset t pc hl.code.1)
  obtain ⟨fpc, fmem, fst, fi, ftemp, fr, facc, fsp⟩ := callArgsEffect a.preset t pc
  have fl := afterReadOnly hl fmem (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
  exact ⟨fm, _, _, fb, fa, flow, fl, fmem, fpc, fst.trans hl.state, fi.trans hl.index, ftemp.trans hl.sp,
    facc, blockTrace_length _ _ _, blockTrace_targets _ _ _, fun ev he => (traceRegister fsp ev he).trans hl.sp⟩

theorem selectRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (later : Bool) (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset (.stride later)))
    (htable : t.reg 5#5 = addr (a.state + buildersPartOffset mem a))
    (hi : t.reg 11#5 = addr (builderIndexVal mem a)) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LocalState l a mem s f ∧ f.mem = t.mem ∧ f.pc = l.caller + addr (selectedExit a.preset later) ∧
      f.reg 5#5 = addr (builderAddr mem a (builderIndexVal mem a)) ∧
      trace.flatMap Event.accesses = [] ∧ trace.length = 3 ∧ trace.filterMap Event.target = [] ∧
      (∀ ev ∈ trace, ev.sp = frameBase s) := by
  obtain ⟨fm, fb, fa, flow⟩ := runBlock _ mt t h.valid tb ta (selectReady a.preset later t pc hl.code.1)
  obtain ⟨fpc, fmem, fbaddr, fr, facc, fsp⟩ := selectEffect a.preset later t a.state
    (buildersPartOffset mem a) (builderIndexVal mem a) (Lantern.Reference.CanBuilderCoverBid.u64At_lt _ _) pc htable hi
  have fl := afterReadOnly hl fmem (fr _ (by decide) (by decide)) (fr _ (by decide) (by decide))
    (fr _ (by decide) (by decide)) (fr _ (by decide) (by decide)) (fr _ (by decide) (by decide))
    (fr _ (by decide) (by decide)) (fr _ (by decide) (by decide))
    (fr _ (by decide) (by decide)) (fr _ (by decide) (by decide))
  exact ⟨fm, _, _, fb, fa, flow, fl, fmem, fpc, fbaddr, facc, blockTrace_length _ _ _,
    blockTrace_targets _ _ _, fun ev he => (traceRegister fsp ev he).trans hl.sp⟩

structure LeafResult (l : Placement) (a : Args) (mem : Memory) (s t f : CPU) (trace : List Event) : Prop where
  localState : LocalState l a mem s f
  pc : f.pc = l.caller + addr (Site.offset a.preset .callStatus)
  accesses : trace.flatMap Event.accesses = CalleeTrace.expectedAccesses mem (toCalleeArgs a (frameBase s).toNat)
  len : trace.length = 2 + CalleeTrace.expectedSteps mem (toCalleeArgs a 0)
  targets : trace.filterMap Event.target = [l.callee]
  stack : ∀ ev ∈ trace, ev.sp = frameBase s
  out : Lantern.Reference.u64At f.mem a.out = Lantern.Reference.u64At t.mem a.out
  overflow : pendingOutcome mem (toCalleeArgs a 0) = none → f.reg 10#5 = 4#64
  amount : ∀ v, pendingOutcome mem (toCalleeArgs a 0) = some v →
    v < 2 ^ 64 ∧ f.reg 10#5 = 0#64 ∧ read64Mem f.mem (frameBase s) = addr v

theorem leafRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (callOffset a.preset))
    (hs : t.reg 10#5 = addr a.state) (hi : t.reg 11#5 = addr a.builderIndex) (hout : t.reg 12#5 = frameBase s) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LeafResult l a mem s t f trace := by
  let base := frameBase s
  let args := toCalleeArgs a base.toNat
  have hfit := tempFit h.frame
  have hib : base.toNat % 8 = 0 := by change (frameBase s).toNat % 8 = 0; have := h.align; omega
  have he : pendingSpec.entry mem args :=
    leafEntry entry base.toNat hfit hib (fun q hq => (h.frameSeparate q (tempInside hq)).2.2.1)
  obtain ⟨hoff, hcount⟩ := partMetadata entry hl.inputs base.toNat
  have hen : pendingSpec.entry t.mem args := by
    change Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.entry t.mem args
    unfold Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.entry at he ⊢
    rw [hoff, hcount]
    exact he
  have hleafread : ∀ q, pendingSpec.readable t.mem args q → pendingSpec.readable mem args q := by
    intro q hq
    unfold pendingSpec Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec at hq ⊢
    change Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.readable t.mem args q at hq
    change Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.readable mem args q
    unfold Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.readable at hq ⊢
    rwa [hoff, hcount] at hq
  have hspan : RAMWindow base 0 := ⟨h.frame.1, by change (frameBase s).toNat + 0 ≤ 0x100000000; have := h.frame.2; omega⟩
  have hen' : pendingSpec.entry t.mem (toCalleeArgs a (t.reg 2#5).toNat) := by rwa [hl.sp]
  have hprepared : ∀ (mc : SailMachine) (sc : CPU), ScalarBoard mc → StateAgrees ramWindowPred mc sc →
      sc.pc = l.callee → sc.reg 1#5 = l.caller + addr (callOffset a.preset + 8) →
      sc.mem = t.mem → (∀ r ≠ 1#5, sc.reg r = t.reg r) →
      Admissible (CalleeTrace.argsList (toCalleeArgs a (t.reg 2#5).toNat)) 0
        (pendingSpec.readable t.mem (toCalleeArgs a (t.reg 2#5).toNat))
        (pendingSpec.writable t.mem (toCalleeArgs a (t.reg 2#5).toNat))
        (pendingEnv l a.preset mc sc) t.mem := by
    intro mc sc cb ca cpc cra cm cr
    have csp := (cr 2#5 (by decide)).trans hl.sp
    rw [hl.sp]
    have htemp : sc.reg 12#5 = addr args.out := by
      rw [cr 12#5 (by decide), hout]
      simp [args, base, toCalleeArgs, addr]
    exact pending_admissible l args t.mem mc sc h.valid cb ca cpc cra cm hl.code.2
      ((cr _ (by decide)).trans hs) ((cr _ (by decide)).trans hi) htemp
      (csp.symm ▸ h.align) (csp.symm ▸ hspan) hen
      (fun q hq => h.read q (leafReadable mem a _ (hleafread q hq)))
      (fun q hq => ⟨tempByteRAM h.frame hq, (h.frameSeparate q (tempInside hq)).2.1⟩)
  obtain ⟨fm, f, trace, fpc, facc, flen, flow, hnone, hsome, fb, fa, freg, fsp, ftarg⟩ :=
    pending_call h.valid tb ta hl.code.1 pc hen' hprepared
  have hpub := CalleeTrace.full_pub_eq he (fun q hq => (hl.inputs q (leafReadable mem a _ hq)).symm)
  have hacc : trace.flatMap Event.accesses = CalleeTrace.expectedAccesses mem args := by
    rw [hl.sp] at facc
    exact facc.trans hpub.1.symm
  have hlen : trace.length = 2 + CalleeTrace.expectedSteps mem (toCalleeArgs a 0) := by
    rw [hl.sp] at flen
    rw [flen, ← hpub.2.1, CalleeTrace.expectedSteps_out_irrel mem args (toCalleeArgs a 0) rfl rfl rfl]
  have houtcome : pendingOutcome t.mem (toCalleeArgs a (t.reg 2#5).toNat) =
      pendingOutcome mem (toCalleeArgs a 0) := by
    rw [hl.sp]
    exact hpub.2.2.symm.trans (twoPhaseOutcome_out_irrel mem a base.toNat 0)
  have fstable q (hq : ¬Within base.toNat 8 q) : f.mem q = t.mem q := by
    cases hopt : pendingOutcome t.mem (toCalleeArgs a (t.reg 2#5).toNat) with
    | none => rw [(hnone hopt).2]
    | some v =>
      rw [(hsome v hopt).2.2, hl.sp]
      simpa only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] using store64Mem_outside t.mem base.toNat (addr v) hfit q hq
  have fcode := keepCode h.valid hl.code (fun q hq => fstable q (fun hv => by
    obtain ⟨hc, hcl, _, _⟩ := h.frameSeparate q (tempInside hv)
    exact hq.elim hc hcl))
  have flocal : LocalState l a mem s f := by
    refine ⟨fcode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (freg 2 (by decide) (by decide)).trans hl.sp
    · exact (freg 9 (by decide) (by decide)).trans hl.state
    · exact (freg 18 (by decide) (by decide)).trans hl.index
    · exact (freg 19 (by decide) (by decide)).trans hl.bid
    · exact (freg 20 (by decide) (by decide)).trans hl.out
    · exact (freg 3 (by decide) (by decide)).trans hl.gp
    · exact (freg 4 (by decide) (by decide)).trans hl.tp
    · exact (freg 8 (by decide) (by decide)).trans hl.s0
    · exact (freg 27 (by decide) (by decide)).trans hl.s11
    · intro j hj
      rw [readSlotOnSpan h.frame j hj (fun q hq => fstable q (savedNotTemp h.frame hj hq))]
      exact hl.saved j hj
    · intro q hq hp
      rw [fstable q (fun hf => hq (tempInside hf)), hl.unchanged q hq hp]
    · intro q hq
      rw [fstable q (fun hf => (h.frameSeparate q (tempInside hf)).2.2.1 hq), hl.inputs q hq]
  refine ⟨fm, f, trace, fb, fa, flow, flocal, ?_, hacc, hlen, ftarg, ?_, ?_, ?_, ?_⟩
  · exact fpc.trans (congrArg (fun n : Nat => l.caller + addr n) (by cases a.preset <;> decide))
  · exact fun ev he => (fsp ev he).trans hl.sp
  · exact readWordAgree (outputWord entry).1 (fun q hq => fstable q (fun hf =>
      (h.frameSeparate q (tempInside hf)).2.2.2 hq))
  · intro ho
    apply BitVec.eq_of_toNat_eq
    exact (hnone (houtcome.trans ho)).1
  · intro v hv
    obtain ⟨hvlt, hvstat, hvmem⟩ := hsome v (houtcome.trans hv)
    refine ⟨hvlt, BitVec.eq_of_toNat_eq hvstat, ?_⟩
    rw [hvmem, hl.sp]
    have hb : addr (frameBase s).toNat = frameBase s := by simp [addr, BitVec.ofNat_toNat]
    rw [← hb, read64Mem_eq_ofNat_u64At _ _ hfit, u64At_store64Mem _ _ _ hfit]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
