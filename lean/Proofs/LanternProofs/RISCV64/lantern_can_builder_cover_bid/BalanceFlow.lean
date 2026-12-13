import LanternProofs.RISCV64.lantern_can_builder_cover_bid.ReturnFlow

/-! Execution of the balance reads and deposit check, and the conditional
bid read and output store. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr HoldsU64)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def balanceAddr (mem : Memory) (a : Args) : Nat :=
  builderAddr mem a (builderIndexVal mem a) + builderBalanceOffset

def selectedBalance (mem : Memory) (a : Args) : Nat :=
  builderBalance mem a (builderIndexVal mem a)

def balanceAccesses (mem : Memory) (a : Args) (base : Addr) : List DataAccess :=
  [⟨false, addr (balanceAddr mem a), 8⟩, ⟨false, base, 8⟩]

def bidAccesses (a : Args) : List DataAccess :=
  [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩]

def finalStatus (pending : Nat) : Nat :=
  if 2 ^ 64 ≤ minDepositAmount + pending then 4 else 0

def finalOutput (mem : Memory) (a : Args) (pending : Nat) : Nat :=
  let minimum := minDepositAmount + pending
  if 2 ^ 64 ≤ minimum then 0
  else if selectedBalance mem a < minimum then 0
  else if bidAmountVal mem a ≤ selectedBalance mem a - minimum then 1 else 0

def tailAccesses (mem : Memory) (a : Args) (base : Addr) (pending : Nat) : List DataAccess :=
  balanceAccesses mem a base ++
    (if 2 ^ 64 ≤ minDepositAmount + pending ∨ selectedBalance mem a < minDepositAmount + pending
      then [] else bidAccesses a)

def tailSteps (mem : Memory) (a : Args) (pending : Nat) : Nat :=
  if 2 ^ 64 ≤ minDepositAmount + pending then 20
  else if selectedBalance mem a < minDepositAmount + pending then 21 else 26

theorem depositRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset .builderBalance))
    (hi : builderIndexVal mem a < buildersCount mem a)
    (hbuilder : t.reg 5#5 = addr (builderAddr mem a (builderIndexVal mem a)))
    (pending : Nat) (hp : pending < 2 ^ 64) (hpend : read64Mem t.mem (frameBase s) = addr pending) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LocalState l a mem s f ∧ f.mem = t.mem ∧ f.reg 6#5 = addr (selectedBalance mem a) ∧
      f.reg 28#5 = addr (minDepositAmount + pending) ∧ f.pc = l.caller + addr (depositExit a.preset pending) ∧
      trace.flatMap Event.accesses = balanceAccesses mem a (frameBase s) ∧ trace.length = 6 ∧
      trace.filterMap Event.target = [] ∧ (∀ ev ∈ trace, ev.sp = frameBase s) ∧ trace.map Event.pc = sitePCs l a.preset depositSites := by
  obtain ⟨hf, ha, hr⟩ := balanceWord entry hi
  have hbAddr : t.reg 5#5 + BitVec.ofNat 64 builderBalanceOffset = addr (balanceAddr mem a) := by
    rw [hbuilder, ← BitVec.ofNat_add]
    rfl
  have hbal : alignRAM (t.reg 5#5 + BitVec.ofNat 64 builderBalanceOffset) := hbAddr.symm ▸
    alignedRAM hf ha (fun q hq => h.read q (hr q hq))
  have htmp : alignRAM (t.reg 2#5) := by
    rw [hl.sp]
    exact ⟨⟨h.frame.1, by have := h.frame.2; omega⟩, by have := h.align; omega⟩
  have ready := depositReady a.preset t pc hl.code.1 hbal htmp
  obtain ⟨fm, fb, fa, fsys, flow⟩ := runBlock _ mt t h.valid tb ta ready
  obtain ⟨fpc, fmem, fbal, fsum, fr, facc, fsp⟩ := depositEffect a.preset t pending hp pc (hl.sp.symm ▸ hpend)
  rw [hbAddr, balanceAddr, readAgrees hf (fun q hq => hl.inputs q (hr q hq))] at fbal
  rw [hbAddr, hl.sp] at facc
  have fl := afterReadOnly hl fmem (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide)) (fr _ (by decide) (by decide) (by decide))
  exact ⟨fm, _, _, fb, fa, ⟨fsys, flow⟩, fl, fmem, fbal, fsum, fpc, facc, blockTrace_length _ _ _,
    blockTrace_targets _ _ _, fun ev he => (traceRegister fsp ev he).trans hl.sp, blockTrace_pcs _ _ ready⟩

theorem bidRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset .remaining))
    (total : Nat) (ht : total < 2 ^ 64) (hle : total ≤ selectedBalance mem a)
    (hbal : t.reg 6#5 = addr (selectedBalance mem a)) (htot : t.reg 28#5 = addr total) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LocalState l a mem s f ∧ f.pc = l.caller + addr (Site.offset a.preset .statusOk) ∧
      HoldsU64 f.mem a.out (if bidAmountVal mem a ≤ selectedBalance mem a - total then 1 else 0) ∧
      trace.flatMap Event.accesses = bidAccesses a ∧ trace.length = 5 ∧
      trace.filterMap Event.target = [] ∧ (∀ ev ∈ trace, ev.sp = frameBase s) ∧ trace.map Event.pc = sitePCs l a.preset coverSites := by
  obtain ⟨hb, hab, rb⟩ := bidWord entry
  obtain ⟨ho, hao⟩ := outputWord entry
  have hbid : alignRAM (t.reg 19#5) := hl.bid.symm ▸ alignedRAM hb hab (fun q hq => h.read q (rb q hq))
  have hout : alignRAM (t.reg 20#5) := hl.out.symm ▸ alignedRAM ho hao h.write
  have ready := coverReady a.preset t pc hl.code.1 hbid hout
  obtain ⟨fm, fb, fa, fsys, flow⟩ := runBlock _ mt t h.valid tb ta ready
  let f := afterBlock a.preset t coverSites
  obtain ⟨fpc, fmem, fr, facc, fsp⟩ := coverEffect a.preset t pc
  have hread : read64Mem t.mem (t.reg 19#5) = addr (bidAmountVal mem a) := by
    rw [hl.bid]
    exact readAgrees hb (fun q hq => hl.inputs q (rb q hq))
  have hbalNat : (t.reg 6#5).toNat = selectedBalance mem a := by
    rw [hbal]
    exact addrToNat _ (Lantern.Reference.CanBuilderCoverBid.u64At_lt _ _)
  have htotNat : (t.reg 28#5).toNat = total := by
    rw [htot]
    exact addrToNat _ ht
  have hsub : (t.reg 6#5 - t.reg 28#5).toNat = selectedBalance mem a - total := by
    rw [BitVec.toNat_sub_of_le (by change (t.reg 28#5).toNat ≤ (t.reg 6#5).toNat; rwa [hbalNat, htotNat]),
      hbalNat, htotNat]
  have hword : coversWord t = addr (if bidAmountVal mem a ≤ selectedBalance mem a - total then 1 else 0) := by
    unfold coversWord
    rw [hread, hsub, addrToNat _ (show bidAmountVal mem a < 2 ^ 64 from Lantern.Reference.CanBuilderCoverBid.u64At_lt _ _)]
    split <;> rfl
  have fmem' : f.mem = store64Mem t.mem (addr a.out) (coversWord t) := by rw [fmem, hl.out]
  have fsame q (hq : ¬spec.writable mem a q) : f.mem q = t.mem q := by
    rw [fmem']
    exact store64Mem_outside _ _ _ ho _ hq
  have fcode := keepCode h.valid hl.code (fun q hq => fsame q (fun hw => by
    obtain ⟨hc, hcl⟩ := h.outputSeparate q hw
    exact hq.elim hc hcl))
  have fl : LocalState l a mem s f := by
    refine ⟨fcode, (fr _ (by decide) (by decide)).trans hl.sp, (fr _ (by decide) (by decide)).trans hl.state,
      (fr _ (by decide) (by decide)).trans hl.index, (fr _ (by decide) (by decide)).trans hl.bid,
      (fr _ (by decide) (by decide)).trans hl.out, (fr _ (by decide) (by decide)).trans hl.gp,
      (fr _ (by decide) (by decide)).trans hl.tp, (fr _ (by decide) (by decide)).trans hl.s0,
      (fr _ (by decide) (by decide)).trans hl.s11, ?_, ?_, ?_⟩
    · intro j hj
      rw [readSlotOnSpan h.frame j hj (fun q hq => fsame q (h.frameSeparate q (slotInside h.frame hj hq)).2.2.2)]
      exact hl.saved j hj
    · intro q hq hw
      rw [fsame q hw, hl.unchanged q hq hw]
    · intro q hq
      rw [fmem', storeReads entry t.mem (coversWord t) q hq, hl.inputs q hq]
  rw [hl.bid, hl.out] at facc
  refine ⟨fm, f, _, fb, fa, ⟨fsys, flow⟩, fl, fpc, ?_, facc, blockTrace_length _ _ _,
    blockTrace_targets _ _ _, fun ev he => (traceRegister fsp ev he).trans hl.sp, blockTrace_pcs _ _ ready⟩
  refine ⟨by split <;> decide, ?_⟩
  rw [fmem', u64At_store64Mem _ _ _ ho, hword]
  split <;> rfl

def tailPCs (l : Placement) (mem : Memory) (a : Args) (pending : Nat) : List Addr :=
  sitePCs l a.preset depositSites ++
    if 2 ^ 64 ≤ minDepositAmount + pending then statusPCs l a.preset .overflow
    else sitePCs l a.preset [.tooLow] ++
      if selectedBalance mem a < minDepositAmount + pending then statusPCs l a.preset .returned
      else sitePCs l a.preset coverSites ++ statusPCs l a.preset .returned

theorem balanceTail {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset .builderBalance))
    (hi : builderIndexVal mem a < buildersCount mem a)
    (hbuilder : t.reg 5#5 = addr (builderAddr mem a (builderIndexVal mem a)))
    (pending : Nat) (hp : pending < 2 ^ 64) (hpend : read64Mem t.mem (frameBase s) = addr pending)
    (hzero : HoldsU64 t.mem a.out 0) :
    ∃ fm f trace, Walk mt t fm f trace ∧ SystemRegistersAgree mt fm ∧ Finish a mem s f trace
      (finalStatus pending) (finalOutput mem a pending) (tailAccesses mem a (frameBase s) pending) (tailSteps mem a pending) (tailPCs l mem a pending) := by
  obtain ⟨md, d, trD, db, da, dflow, dl, dmem, dbal, dsum, dpc, dacc, dlen, dtarg, dsp, dpcs⟩ :=
    depositRun entry h hl mt tb ta pc hi hbuilder pending hp hpend
  by_cases hover : 2 ^ 64 ≤ minDepositAmount + pending
  · have hpc : d.pc = l.caller + addr ((statusSite .overflow).offset a.preset) := by
      simpa only [depositExit, hover, ite_true, statusSite] using dpc
    obtain ⟨fm, f, trace, fwalk, fsys, finish⟩ := statusRun h dl md db da .overflow hpc 0 (dmem.symm ▸ hzero)
    have hf := prependFinish finish dacc dtarg dsp dlen dpcs
    refine ⟨fm, f, _, dflow.walk fm f trace fwalk, dflow.system.trans fsys, ?_⟩
    simpa only [finalStatus, finalOutput, tailAccesses, tailSteps, tailPCs, hover, ite_true, true_or, List.append_nil, exitCode, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reduceAdd, Nat.reduceMod] using hf
  · have hpc : d.pc = l.caller + addr (Site.offset a.preset .tooLow) := by
      simpa only [depositExit, hover, ite_false] using dpc
    obtain ⟨mc, c, trC, cb, ca, cflow, cl, cmem, cbal, csum, cpc, cacc, clen, ctarg, csp, cpcs⟩ :=
      spentRun h dl md db da hpc
    have dbn : (d.reg 6#5).toNat = selectedBalance mem a := by
      rw [dbal]
      exact addrToNat _ (Lantern.Reference.CanBuilderCoverBid.u64At_lt _ _)
    have dsn : (d.reg 28#5).toNat = minDepositAmount + pending := by
      rw [dsum]
      exact addrToNat _ (Nat.lt_of_not_ge hover)
    by_cases hlow : selectedBalance mem a < minDepositAmount + pending
    · have hcpc : c.pc = l.caller + addr ((statusSite .returned).offset a.preset) := by
        simpa only [dbn, dsn, hlow, ite_true, statusSite] using cpc
      obtain ⟨fm, f, trace, fwalk, fsys, finish⟩ :=
        statusRun h cl mc cb ca .returned hcpc 0 (cmem.symm ▸ (dmem.symm ▸ hzero))
      have hf := prependFinish (prependFinish finish cacc ctarg csp clen cpcs) dacc dtarg dsp dlen dpcs
      refine ⟨fm, f, _, dflow.walk fm f _ (cflow.walk fm f trace fwalk), dflow.system.trans (cflow.system.trans fsys), ?_⟩
      simpa only [finalStatus, finalOutput, tailAccesses, tailSteps, tailPCs, hover, hlow, ite_true, ite_false,
        false_or, List.nil_append, List.append_nil, exitCode, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reduceAdd, Nat.reduceMod] using hf
    · have hcpc : c.pc = l.caller + addr (Site.offset a.preset .remaining) := by
        simpa only [dbn, dsn, hlow, ite_false] using cpc
      obtain ⟨mw, w, trW, wb, wa, wflow, wl, wpc, wout, wacc, wlen, wtarg, wsp, wpcs⟩ :=
        bidRun entry h cl mc cb ca hcpc (minDepositAmount + pending) (Nat.lt_of_not_ge hover)
          (Nat.le_of_not_lt hlow) (cbal.trans dbal) (csum.trans dsum)
      obtain ⟨fm, f, trace, fwalk, fsys, finish⟩ := statusRun h wl mw wb wa .returned wpc _ wout
      have hf := prependFinish (prependFinish (prependFinish finish wacc wtarg wsp wlen wpcs) cacc ctarg csp clen cpcs)
        dacc dtarg dsp dlen dpcs
      refine ⟨fm, f, _, dflow.walk fm f _ (cflow.walk fm f _ (wflow.walk fm f trace fwalk)),
        dflow.system.trans (cflow.system.trans (wflow.system.trans fsys)), ?_⟩
      simpa only [finalStatus, finalOutput, tailAccesses, tailSteps, tailPCs, hover, hlow, ite_true, ite_false,
        false_or, List.nil_append, List.append_nil, exitCode, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reduceAdd, Nat.reduceMod] using hf

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
