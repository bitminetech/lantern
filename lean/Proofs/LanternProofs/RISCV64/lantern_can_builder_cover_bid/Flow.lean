import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Environment
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Arguments
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Lookup
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Decision

/-! Invariants at the entry, stack frame, and builder lookup boundaries. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

abbrev Walk := CalleeTrace.SailDWalk ramWindowPred 0

structure Continues (m : SailMachine) (s : CPU) (m' : SailMachine) (s' : CPU)
    (trace : List Event) : Prop where
  system : SystemRegistersAgree m m'
  walk : ∀ fm f tail, Walk m' s' fm f tail → Walk m s fm f (trace ++ tail)

theorem composeFlow {m n k : SailMachine} {s t u : CPU} {ta tb : List Event}
    (a : Continues m s n t ta) (b : Continues n t k u tb) : Continues m s k u (ta ++ tb) := by
  refine ⟨a.system.trans b.system, ?_⟩
  intro f x tail hw
  rw [List.append_assoc]
  exact a.walk f x _ (b.walk f x tail hw)

structure Context (l : Placement) (a : Args) (mem : Memory) (m : SailMachine) (s : CPU) : Prop where
  valid : l.Valid a.preset
  board : ScalarBoard m
  agrees : StateAgrees ramWindowPred m s
  code : codeMem l a.preset s
  memory : s.mem = mem
  pc : s.pc = l.caller
  state : s.reg 10#5 = addr a.state
  index : s.reg 11#5 = addr a.builderIndex
  bid : s.reg 12#5 = addr a.bidAmount
  out : s.reg 13#5 = addr a.out
  frame : RAMWindow (frameBase s) 112
  align : (frameBase s).toNat % 16 = 0
  retEven : (s.reg 1#5).toNat % 2 = 0
  frameSeparate : ∀ q, Within (frameBase s).toNat 112 q →
    ¬Within l.caller.toNat (fetchBytes a.preset) q ∧ ¬CalleeImage l a.preset q ∧
      ¬spec.readable mem a q ∧ ¬spec.writable mem a q
  outputSeparate : ∀ q, spec.writable mem a q →
    ¬Within l.caller.toNat (fetchBytes a.preset) q ∧ ¬CalleeImage l a.preset q
  read : ∀ q, spec.readable mem a q → RAMWindow q 1
  write : ∀ q, spec.writable mem a q → RAMWindow q 1

theorem entryContext {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s : CPU}
    (h : LinkedEntry (callerEnv a.preset l m s) mem a l) : Context l a mem m s := by
  have hframe := frameWindow h.abi
  refine ⟨h.placement, h.abi.board, h.abi.view, h.abi.placed, funext h.abi.memory, ?_,
    h.abi.argRegs 0 (by simp [coreArgs]), h.abi.argRegs 1 (by simp [coreArgs]), h.abi.argRegs 2 (by simp [coreArgs]),
    h.abi.argRegs 3 (by simp [coreArgs]), hframe.1, hframe.2, h.abi.raEven, ?_, ?_, ?_, ?_⟩
  · simpa [callerEnv, BitVec.add_zero] using h.abi.pc
  · intro q hq
    have hs := (stackFrame h.abi q).mpr hq
    have hsa := h.abi.stackApart q hs
    exact ⟨hsa.1, h.calleeStack q hs, hsa.2.1, hsa.2.2⟩
  · exact fun q hq => ⟨h.abi.dataApart q hq, h.calleeWritable q hq⟩
  · exact fun q hq => of_decide_eq_true (h.abi.readPerm q hq)
  · exact fun q hq => of_decide_eq_true (h.abi.writePerm q hq).1

structure LocalState (l : Placement) (a : Args) (mem : Memory) (s t : CPU) : Prop where
  code : codeMem l a.preset t
  sp : t.reg 2#5 = frameBase s
  state : t.reg 9#5 = addr a.state
  index : t.reg 18#5 = addr a.builderIndex
  bid : t.reg 19#5 = addr a.bidAmount
  out : t.reg 20#5 = addr a.out
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  s0 : t.reg 8#5 = s.reg 8#5
  s11 : t.reg 27#5 = s.reg 27#5
  saved : ∀ j < 11, read64Mem t.mem (slotAddr (frameBase s) j) = s.reg (slotRegister j)
  unchanged : ∀ q, ¬Within (frameBase s).toNat 112 q → ¬spec.writable mem a q → t.mem q = mem q
  inputs : ∀ q, spec.readable mem a q → t.mem q = mem q

theorem afterReadOnly {l : Placement} {a : Args} {mem : Memory} {s t u : CPU}
    (h : LocalState l a mem s t) (hm : u.mem = t.mem)
    (h2 : u.reg 2#5 = t.reg 2#5) (h3 : u.reg 3#5 = t.reg 3#5) (h4 : u.reg 4#5 = t.reg 4#5)
    (h9 : u.reg 9#5 = t.reg 9#5) (h18 : u.reg 18#5 = t.reg 18#5)
    (h19 : u.reg 19#5 = t.reg 19#5) (h20 : u.reg 20#5 = t.reg 20#5)
    (h8 : u.reg 8#5 = t.reg 8#5) (h27 : u.reg 27#5 = t.reg 27#5) :
    LocalState l a mem s u :=
  ⟨by rw [codeMem, hm]; exact h.code, h2.trans h.sp, h9.trans h.state, h18.trans h.index, h19.trans h.bid, h20.trans h.out,
    h3.trans h.gp, h4.trans h.tp, h8.trans h.s0, h27.trans h.s11, fun j hj => hm.symm ▸ h.saved j hj,
    fun q hq ho => hm.symm ▸ h.unchanged q hq ho, fun q hq => hm.symm ▸ h.inputs q hq⟩

theorem readAgrees {old new : Memory} {b : Nat} (hf : Fits b 8)
    (h : ∀ q, Within b 8 q → new q = old q) :
    read64Mem new (addr b) = addr (Lantern.Reference.u64At old b) := by
  rw [read64Mem_eq_ofNat_u64At new b hf, readWordAgree hf h]

theorem traceRegister {trace : List Event} {sp : Addr} {n : Nat}
    (h : trace.map Event.sp = List.replicate n sp) :
    ∀ e ∈ trace, e.sp = sp := by
  intro e he
  have hm : e.sp ∈ trace.map Event.sp := List.mem_map_of_mem he
  rw [h] at hm
  exact (List.mem_replicate.mp hm).2

/-- The first three ABI arguments are reloaded for the leaf. These other
argument registers remain public through the caller's prologue and call setup. -/
def ExtraArgsAgree (s t : CPU) : Prop :=
  ∀ r : Nat, 13 ≤ r → r < 17 → t.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)

theorem ExtraArgsAgree.trans {s t u : CPU} (h₁ : ExtraArgsAgree s t) (h₂ : ExtraArgsAgree t u) :
    ExtraArgsAgree s u := fun r lo hi => (h₂ r lo hi).trans (h₁ r lo hi)

theorem extraArg_ne {r : Nat} (lo : 13 ≤ r) (hi : r < 17)
    (q : Nat) (qfit : q < 32) (outside : q < 13 ∨ 17 ≤ q) :
    BitVec.ofNat 5 r ≠ BitVec.ofNat 5 q := by
  intro he
  have ht := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 5 by omega),
    Nat.mod_eq_of_lt qfit] at ht
  omega

def prefixPCs (l : Placement) (p : Preset) : List Addr :=
  (l.caller :: framePCs l.caller 2 0 11) ++ sitePCs l p saveArgsSites

theorem runPrefix {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) :
    ∃ mf f trace, ScalarBoard mf ∧ StateAgrees ramWindowPred mf f ∧ Continues m s mf f trace ∧
      LocalState l a mem s f ∧ f.pc = l.caller + addr (lookupStart a.preset false) ∧
      Lantern.Reference.HoldsU64 f.mem a.out 0 ∧
      trace.flatMap Event.accesses = frameAccesses true (frameBase s) 0 11 ++ [⟨true, addr a.out, 8⟩] ∧
      trace.length = 17 ∧ (trace.filterMap Event.target = []) ∧
      (∀ ev ∈ trace, ev.sp = s.reg 2#5 ∨ ev.sp = frameBase s) ∧
      trace.map Event.pc = prefixPCs l a.preset ∧ ExtraArgsAgree s f := by
  obtain ⟨mp, p, pro, pb, pa, ppc, psp, pr, pm, psaved, pflow, pacc, pspTrace, plen, psys, ppcs⟩ :=
    runPrologue m s h.valid h.board h.agrees h.code.1 h.pc h.frame (by change (frameBase s).toNat % 8 = 0; have := h.align; omega)
      (fun i hi hf => (h.frameSeparate _ hf).1 (codeByteIn h.valid.1 (by unfold fetchBytes; omega)))
  have hpcode : codeMem l a.preset p := keepCode h.valid h.code (fun q hq => pm q (fun hf => by
    obtain ⟨hc, hl, _, _⟩ := h.frameSeparate q hf
    exact hq.elim hc hl))
  have hpout := (pr 13#5 (by decide)).trans h.out
  have ho := outputWord entry
  have halign : alignRAM (p.reg 13#5) := hpout.symm ▸ alignedRAM ho.1 ho.2 h.write
  have ready := saveArgsReady a.preset p ppc hpcode.1 halign
  obtain ⟨mf, fb, fa, fsys, fflow⟩ := runBlock saveArgsSites mp p h.valid pb pa ready
  let f := afterBlock a.preset p saveArgsSites
  let tail := blockTrace a.preset p saveArgsSites
  obtain ⟨fpc, fm, fstate, findex, fbid, fout, fr, facc, fsp⟩ := saveArgsEffect a.preset p ppc
  have fm' : f.mem = store64Mem p.mem (addr a.out) 0#64 := by rw [fm, hpout]
  have fsame q (hq : ¬spec.writable mem a q) : f.mem q = p.mem q := by
    rw [fm']
    exact store64Mem_outside _ _ _ ho.1 _ hq
  have fcode := keepCode h.valid hpcode (fun q hq => fsame q (fun hw => by
    obtain ⟨hc, hl⟩ := h.outputSeparate q hw
    exact hq.elim hc hl))
  have fsaved j (hj : j < 11) : read64Mem f.mem (slotAddr (frameBase s) j) = s.reg (slotRegister j) := by
    rw [readSlotOnSpan h.frame j hj (fun q hq => fsame q (h.frameSeparate q (slotInside h.frame hj hq)).2.2.2)]
    have hsp : p.reg 2#5 = frameBase s := psp
    simpa only [hsp] using psaved j hj
  have fspr : f.reg 2#5 = frameBase s := (fr _ (by decide) (by decide) (by decide) (by decide)).trans psp
  refine ⟨mf, f, pro ++ tail, fb, fa, composeFlow ⟨psys, pflow⟩ ⟨fsys, fflow⟩, ?_, fpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fcode, fspr, fstate.trans ((pr _ (by decide)).trans h.state),
      findex.trans ((pr _ (by decide)).trans h.index), fbid.trans ((pr _ (by decide)).trans h.bid),
      fout.trans hpout, (fr _ (by decide) (by decide) (by decide) (by decide)).trans (pr _ (by decide)),
      (fr _ (by decide) (by decide) (by decide) (by decide)).trans (pr _ (by decide)),
      (fr _ (by decide) (by decide) (by decide) (by decide)).trans (pr _ (by decide)),
      (fr _ (by decide) (by decide) (by decide) (by decide)).trans (pr _ (by decide)), fsaved, ?_, ?_⟩
    · intro q hq hw
      rw [fsame q hw, pm q hq, h.memory]
    · intro q hq
      rw [fm', storeReads entry p.mem 0#64 q hq, pm q (fun hf => (h.frameSeparate q hf).2.2.1 hq), h.memory]
  · refine ⟨by decide, ?_⟩
    rw [fm', u64At_store64Mem _ _ _ ho.1]
    rfl
  · rw [List.flatMap_append, pacc, facc, psp, hpout]
    rfl
  · rw [List.length_append, plen, blockTrace_length]
    rfl
  · rw [List.filterMap_append, blockTrace_targets, List.append_nil]
    exact List.filterMap_eq_nil_iff.mpr fun ev he => (pspTrace ev he).2
  · intro ev he
    rcases List.mem_append.mp he with he | he
    · exact (pspTrace ev he).1.imp id (fun hh => hh.trans psp)
    · exact Or.inr ((traceRegister fsp ev he).trans psp)
  · rw [List.map_append, ppcs, blockTrace_pcs _ _ ready]
    rfl
  · intro r lo hi
    exact (fr _ (extraArg_ne lo hi 9 (by decide) (by decide))
      (extraArg_ne lo hi 18 (by decide) (by decide))
      (extraArg_ne lo hi 19 (by decide) (by decide))
      (extraArg_ne lo hi 20 (by decide) (by decide))).trans
      (pr _ (extraArg_ne lo hi 2 (by decide) (by decide)))

def lookupAccesses (a : Args) : List DataAccess :=
  [⟨false, addr a.builderIndex, 8⟩, ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
    ⟨false, addr (a.state + buildersOffset a.preset), 8⟩]

theorem lookupRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (entry : spec.entry mem a) (h : Context l a mem m s) (hlocal : LocalState l a mem s t)
    (later : Bool) (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (lookupStart a.preset later)) :
    ∃ mf f trace, ScalarBoard mf ∧ StateAgrees ramWindowPred mf f ∧ Continues mt t mf f trace ∧
      LocalState l a mem s f ∧ f.mem = t.mem ∧
      f.pc = l.caller + addr (lookupExit a.preset later (decide (buildersCount mem a ≤ builderIndexVal mem a))) ∧
      f.reg 5#5 = addr (a.state + buildersPartOffset mem a) ∧ f.reg 11#5 = addr (builderIndexVal mem a) ∧
      trace.flatMap Event.accesses = lookupAccesses a ∧ trace.length = 12 ∧ trace.filterMap Event.target = [] ∧
      (∀ ev ∈ trace, ev.sp = frameBase s) ∧
      trace.map Event.pc = sitePCs l a.preset (lookupSites later) ∧
      ExtraArgsAgree t f ∧ f.reg 17#5 = addr (a.state + buildersOffset a.preset) := by
  obtain ⟨hi, hai, ri⟩ := stateIndexWord entry
  obtain ⟨hc, hac, rc⟩ := countWord entry
  obtain ⟨hp, hap, rp⟩ := partWord entry
  have ready := lookupReady a.preset later t a.state a.builderIndex pc hlocal.code.1 hlocal.state hlocal.index
    (alignedRAM hi hai (fun q hq => h.read q (ri q hq)))
    (alignedRAM hc hac (fun q hq => h.read q (rc q hq)))
    (alignedRAM hp hap (fun q hq => h.read q (rp q hq)))
  obtain ⟨mf, fb, fa, fsys, fflow⟩ := runBlock _ mt t h.valid tb ta ready
  have hf := lookupEffect a.preset later t a.state a.builderIndex (builderIndexVal mem a)
    (buildersCount mem a) (buildersPartOffset mem a)
    (Lantern.Reference.CanBuilderCoverBid.u64At_lt _ _) (Lantern.Reference.CanBuilderCoverBid.u64At_lt _ _)
    pc hlocal.state hlocal.index
    (readAgrees hi (fun q hq => hlocal.inputs q (ri q hq)))
    (readAgrees hc (fun q hq => hlocal.inputs q (rc q hq)))
    (readAgrees hp (fun q hq => hlocal.inputs q (rp q hq)))
  obtain ⟨fpc, ftable, _, findex, ftrace, fsp⟩ := hf
  have fmem := lookupMem a.preset later t
  have fr := lookupRegs a.preset later t
  have flocal := afterReadOnly hlocal fmem (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (fr _ (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨mf, _, _, fb, fa, ⟨fsys, fflow⟩, flocal, fmem, fpc, ftable, findex, ftrace, blockTrace_length _ _ _,
    blockTrace_targets _ _ _, fun ev he => (traceRegister fsp ev he).trans hlocal.sp,
    blockTrace_pcs _ _ ready, ?_, lookupReg17 a.preset later t a.state hlocal.state⟩
  intro r lo hi
  exact fr _ (extraArg_ne lo hi 5 (by decide) (by decide))
    (extraArg_ne lo hi 6 (by decide) (by decide))
    (extraArg_ne lo hi 10 (by decide) (by decide))
    (extraArg_ne lo hi 11 (by decide) (by decide))
    (extraArg_ne lo hi 17 (by decide) (by decide))

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
