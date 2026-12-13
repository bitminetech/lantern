import LanternProofs.RISCV64.lantern_can_builder_cover_bid.LeafFlow

/-! Restoring the LP64D state and completing the status and output paths. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr HoldsU64)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

structure Finish (a : Args) (mem : Memory) (s f : CPU) (trace : List Event)
    (status out : Nat) (data : List DataAccess) (steps : Nat) (pcs : List Addr) : Prop where
  retPC : f.pc = s.reg 1#5
  regs : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)
  status : (f.reg 10#5).toNat = status
  output : HoldsU64 f.mem a.out out
  stable : ∀ q, ¬Within (frameBase s).toNat 112 q → ¬spec.writable mem a q → f.mem q = mem q
  accesses : trace.flatMap Event.accesses = data ++ frameAccesses false (frameBase s) 0 11
  targets : trace.filterMap Event.target = []
  stack : ∀ ev ∈ trace, ev.sp = s.reg 2#5 ∨ ev.sp = frameBase s
  steps : trace.length = steps
  control : trace.map Event.pc = pcs

theorem epilogueRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t) (exit : Epilogue)
    (pc : t.pc = l.caller + addr (epilogueOffset a.preset exit)) (status output : Nat)
    (hs : (t.reg 10#5).toNat = status) (ho : HoldsU64 t.mem a.out output) :
    ∃ fm f trace, Walk mt t fm f trace ∧ SystemRegistersAgree mt fm ∧ Finish a mem s f trace status output [] 13 (epiloguePCs l a.preset exit) := by
  have hr : RAMWindow (t.reg 2#5) 112 := hl.sp.symm ▸ h.frame
  have ha : (t.reg 2#5).toNat % 8 = 0 := by rw [hl.sp]; have := h.align; omega
  have hra : read64Mem t.mem (slotAddr (t.reg 2#5) 0) = s.reg 1#5 := by
    rw [hl.sp]
    exact hl.saved 0 (by decide)
  obtain ⟨fm, f, trace, flow, fpc, fmem, fsp, fr, fslots, facc, fstack, flen, fsys, fpcs⟩ :=
    runEpilogue exit mt t h.valid tb ta hl.code.1 pc hr ha (hra.symm ▸ h.retEven)
  have slot (j : Nat) (hj : j < 11) : f.reg (slotRegister j) = s.reg (slotRegister j) := by
    rw [fslots j hj, hl.sp, hl.saved j hj]
  have untouched (r : Reg) (hne : r ≠ 2#5) (hn : ∀ j < 11, slotRegister j ≠ r) := fr r hne hn
  have noneSlots (r : Reg) (hr : r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 10#5 ∨ r = 27#5) :
      ∀ j < 11, slotRegister j ≠ r := by
    intro j hj
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      interval_cases j <;> decide
  refine ⟨fm, f, trace, flow, fsys, fpc.trans hra, ?_, ?_, fmem.symm ▸ ho,
    fun q hq hw => by rw [fmem, hl.unchanged q hq hw], ?_, ?_, ?_, flen, fpcs⟩
  · intro r hreg
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fsp, hl.sp, frameBaseRestores]
    · exact (untouched 3#5 (by decide) (noneSlots _ (by decide))).trans hl.gp
    · exact (untouched 4#5 (by decide) (noneSlots _ (by decide))).trans hl.tp
    · exact (untouched 8#5 (by decide) (noneSlots _ (by decide))).trans hl.s0
    · exact slot 1 (by decide)
    · exact slot 2 (by decide)
    · exact slot 3 (by decide)
    · exact slot 4 (by decide)
    · exact slot 5 (by decide)
    · exact slot 6 (by decide)
    · exact slot 7 (by decide)
    · exact slot 8 (by decide)
    · exact slot 9 (by decide)
    · exact slot 10 (by decide)
    · exact (untouched 27#5 (by decide) (noneSlots _ (by decide))).trans hl.s11
  · rw [untouched 10#5 (by decide) (noneSlots _ (by decide)), hs]
  · rw [facc, hl.sp, List.nil_append]
  · exact List.filterMap_eq_nil_iff.mpr (fun e he => (fstack e he).2)
  · intro e he
    rcases (fstack e he).1 with hsp | hsp
    · exact Or.inr (hsp.trans hl.sp)
    · left
      rw [hsp, hl.sp, frameBaseRestores]

theorem prependFinish {a : Args} {mem : Memory} {s f : CPU} {pre post : List Event}
    {status out steps presteps : Nat} {data predata : List DataAccess} {prePCs postPCs : List Addr}
    (h : Finish a mem s f post status out data steps postPCs)
    (ha : pre.flatMap Event.accesses = predata) (ht : pre.filterMap Event.target = [])
    (hs : ∀ ev ∈ pre, ev.sp = frameBase s) (hn : pre.length = presteps) (hp : pre.map Event.pc = prePCs) :
    Finish a mem s f (pre ++ post) status out (predata ++ data) (presteps + steps) (prePCs ++ postPCs) := by
  refine ⟨h.retPC, h.regs, h.status, h.output, h.stable, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, ha, h.accesses, List.append_assoc]
  · rw [List.filterMap_append, ht, h.targets]
    rfl
  · intro ev he
    rcases List.mem_append.mp he with he | he
    · exact Or.inr (hs ev he)
    · exact h.stack ev he
  · rw [List.length_append, hn, h.steps]
  · rw [List.map_append, hp, h.control]

def statusPCs (l : Placement) (p : Preset) (exit : Epilogue) : List Addr :=
  sitePCs l p [statusSite exit] ++ epiloguePCs l p exit

theorem statusRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t) (exit : Epilogue)
    (pc : t.pc = l.caller + addr ((statusSite exit).offset a.preset)) (out : Nat)
    (ho : HoldsU64 t.mem a.out out) :
    ∃ fm f trace, Walk mt t fm f trace ∧ SystemRegistersAgree mt fm ∧ Finish a mem s f trace (exitCode exit).toNat out [] 14
      (statusPCs l a.preset exit) := by
  have ready := statusReady a.preset t exit pc hl.code.1
  obtain ⟨mn, nb, na, nsys, flow⟩ := runBlock _ mt t h.valid tb ta ready
  obtain ⟨npc, nmem, ns, nr, nacc, nsp⟩ := statusEffect a.preset t exit pc
  have nl := afterReadOnly hl nmem (nr _ (by decide)) (nr _ (by decide)) (nr _ (by decide))
    (nr _ (by decide)) (nr _ (by decide)) (nr _ (by decide)) (nr _ (by decide)) (nr _ (by decide)) (nr _ (by decide))
  obtain ⟨fm, f, tail, ft, fsys, hf⟩ :=
    epilogueRun h nl mn nb na exit npc _ out (congrArg BitVec.toNat ns) (nmem.symm ▸ ho)
  exact ⟨fm, f, _, flow fm f tail ft, nsys.trans fsys, prependFinish hf nacc (blockTrace_targets _ _ _)
    (fun ev he => (traceRegister (n := 1) nsp ev he).trans hl.sp) (blockTrace_length _ _ _) (blockTrace_pcs _ _ ready)⟩

theorem postcallRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset .callStatus)) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LocalState l a mem s f ∧ f.mem = t.mem ∧ f.reg 10#5 = t.reg 10#5 ∧
      f.pc = l.caller + addr (if t.reg 10#5 = 0#64 then lookupStart a.preset true
        else epilogueOffset a.preset .returned) ∧
      trace.flatMap Event.accesses = [] ∧ trace.length = 1 ∧ trace.filterMap Event.target = [] ∧
      (∀ ev ∈ trace, ev.sp = frameBase s) ∧ trace.map Event.pc = sitePCs l a.preset [.callStatus] := by
  have ready := postcallReady a.preset t pc hl.code.1
  obtain ⟨fm, fb, fa, fsys, flow⟩ := runBlock _ mt t h.valid tb ta ready
  obtain ⟨fpc, fmem, fr, facc, fsp⟩ := postcallEffect a.preset t pc
  have fl := afterReadOnly hl fmem (fr _) (fr _) (fr _) (fr _) (fr _) (fr _) (fr _) (fr _) (fr _)
  exact ⟨fm, _, _, fb, fa, ⟨fsys, flow⟩, fl, fmem, fr _, fpc, facc, blockTrace_length _ _ _,
    blockTrace_targets _ _ _, fun ev he => (traceRegister (n := 1) fsp ev he).trans hl.sp, blockTrace_pcs _ _ ready⟩

theorem spentRun {l : Placement} {a : Args} {mem : Memory} {m : SailMachine} {s t : CPU}
    (h : Context l a mem m s) (hl : LocalState l a mem s t)
    (mt : SailMachine) (tb : ScalarBoard mt) (ta : StateAgrees ramWindowPred mt t)
    (pc : t.pc = l.caller + addr (Site.offset a.preset .tooLow)) :
    ∃ fm f trace, ScalarBoard fm ∧ StateAgrees ramWindowPred fm f ∧ Continues mt t fm f trace ∧
      LocalState l a mem s f ∧ f.mem = t.mem ∧ f.reg 6#5 = t.reg 6#5 ∧ f.reg 28#5 = t.reg 28#5 ∧
      f.pc = l.caller + addr (if (t.reg 6#5).toNat < (t.reg 28#5).toNat then Site.offset a.preset .statusOk
        else Site.offset a.preset .remaining) ∧
      trace.flatMap Event.accesses = [] ∧ trace.length = 1 ∧ trace.filterMap Event.target = [] ∧
      (∀ ev ∈ trace, ev.sp = frameBase s) ∧ trace.map Event.pc = sitePCs l a.preset [.tooLow] := by
  have ready := thresholdReady a.preset t pc hl.code.1
  obtain ⟨fm, fb, fa, fsys, flow⟩ := runBlock _ mt t h.valid tb ta ready
  obtain ⟨fpc, fmem, fr, facc, fsp⟩ := thresholdEffect a.preset t pc
  have fl := afterReadOnly hl fmem (fr _) (fr _) (fr _) (fr _) (fr _) (fr _) (fr _) (fr _) (fr _)
  exact ⟨fm, _, _, fb, fa, ⟨fsys, flow⟩, fl, fmem, fr _, fr _, fpc, facc, blockTrace_length _ _ _,
    blockTrace_targets _ _ _, fun ev he => (traceRegister (n := 1) fsp ev he).trans hl.sp, blockTrace_pcs _ _ ready⟩

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
