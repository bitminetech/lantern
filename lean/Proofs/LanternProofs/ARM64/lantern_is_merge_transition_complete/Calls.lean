import LanternProofs.ARM64.lantern_all_zero.Equal
import LanternProofs.ARM64.lantern_is_merge_transition_complete.Linked

/-! Execution of the ARM64 signed BL and the previously verified all-zero body. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

private abbrev Leaf := lantern_all_zero.machine
private abbrev leafWords := Lantern.Models.ARM64.lantern_all_zero.words0

def assembly (p : Preset) (base : Lantern.Reference.Address) (gap : Fin 3 → BitVec 32) : Program :=
  .ofWords base (leafWords.toList ++ List.ofFn gap ++ (linkedWords p).toList)

def leafEnv (e : Env) (s : State) : Env :=
  { state := s
    prog := .ofWords e.base leafWords.toList
    base := e.base
    textBytes := 52
    calleeName := fun _ => ""
    mkEvent := lantern_all_zero.event
    stackBytes := 0
    entryOffset := 0 }

structure Match (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 64
  mkEvent : e.mkEvent = lantern_all_zero.event
  callLabel : e.calleeName e.base = "lantern_all_zero"
  words : ∃ gap, e.prog = assembly p e.base gap

theorem leafMatch {e : Env} {s : State} : lantern_all_zero.Match (leafEnv e s) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem leafFetch {e : Env} {p : Preset} (hm : Match p e) {s u : State} :
    e.prog.fetchMem u.mem u.pc = (leafEnv e s).prog.fetchMem u.mem u.pc := by
  obtain ⟨gap, hg⟩ := hm.words
  rw [hg]
  rfl

theorem leafEval {e : Env} {p : Preset} (hm : Match p e) {s u : State} (i : Instr) :
    e.prog.evalInst i u = (leafEnv e s).prog.evalInst i u := by
  obtain ⟨gap, hg⟩ := hm.words
  rw [hg]
  rfl

private theorem liftWalk {e : Env} {p : Preset} (hm : Match p e) (s : State)
    {d : Nat} {u f : State} {ev : List Event}
    (w : DWalk (leafEnv e s).prog lantern_all_zero.event d u f ev) :
    DWalk e.prog lantern_all_zero.event d u f ev := by
  induction w with
  | last hr hfetch hret hp =>
    rw [← leafFetch hm] at hfetch
    rw [← leafEval hm] at hp ⊢
    exact .last hr hfetch hret hp
  | step hr hfetch hinner _ ih =>
    rw [← leafFetch hm] at hfetch
    rw [← leafEval hm] at ih
    exact .step hr hfetch hinner ih

private theorem appendWalk {prog : Program} {event : Instr → State → Event}
    {s t f : State} {pre post : List Event} {d k : Nat}
    (a : DWalk prog event d s t pre) (b : DWalk prog event k t f post) :
    DWalk prog event (d + k + 1) s f (pre ++ post) := by
  induction a with
  | @last s i hr hp hret alive =>
    have hneq : ¬(isReturn i = true ∧ 0 + k + 1 = 0) := by omega
    exact .step hr hp hneq (by simpa [depthAfter_ret _ hret] using b)
  | @step d s t i evs hr hp inner rest ih =>
    have hn : ¬(isReturn i = true ∧ d + k + 1 = 0) := by omega
    refine .step hr hp hn ?_
    have he := depthAfter_shift i d (k + 1) inner
    rw [Nat.add_assoc, he, ← Nat.add_assoc]
    exact ih b

def calledState (e : Env) (s : State) : State :=
  (s.writeReg64 (.gpr 30#5) (s.pc + 4)).setPC e.base

theorem blExec {e : Env} {p : Preset} {s : State} {off : Nat}
    (ho : off ∈ callSites p) (hs : s.pc = e.base + 64#64 + addr off) :
    e.prog.evalInst (.bl (callDisp off)) s = calledState e s := by
  have hdest := (callTarget (e.base + 64#64) ho).2
  have hbase : leafBase (e.base + 64#64) = e.base := by
    unfold leafBase
    bv_omega
  rw [hbase] at hdest
  have hpc : s.pc + callDisp off = e.base := hs ▸ hdest
  change (s.writeReg64 (.gpr 30#5) (s.pc + 4)).setPC (s.pc + callDisp off) = _
  rw [hpc]
  rfl

theorem wrapperFetch {e : Env} {p : Preset} (hm : Match p e) {s : State} {off : Nat}
    (hc : e.prog.CodeLoaded s.mem) (hoff : off % 4 = 0) (hind : off / 4 < (linkedWords p).size)
    (hs : s.pc = e.base + 64#64 + addr off) :
    e.prog.fetchMem s.mem s.pc = Arm64.decode (linkedWords p)[off / 4]! := by
  obtain ⟨gap, hg⟩ := hm.words
  let words : Array (BitVec 32) := (leafWords.toList ++ List.ofFn gap ++ (linkedWords p).toList).toArray
  have hprog : e.prog = .ofWords e.base words.toList := by simpa [words, assembly] using hg
  have hlen : (leafWords.toList ++ List.ofFn gap).length = 16 := by
    rw [List.length_append, List.length_ofFn, Array.length_toList, lantern_all_zero.wordsSize]
  have htotal : 16 + off / 4 < words.size := by
    unfold words
    rw [List.size_toArray, List.length_append, hlen, Array.length_toList]
    omega
  have hx : e.base + addr (4 * (16 + off / 4)) = s.pc := by
    rw [hs, show 4 * (16 + off / 4) = 64 + off by omega]
    change e.base + BitVec.ofNat 64 (64 + off) = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [hprog] at hc ⊢
  rw [← hx, fetch_word_at _ _ _ hc ⟨16 + off / 4, htotal⟩]
  rw [← getElem!_pos words (16 + off / 4) htotal]
  have hw : words[16 + off / 4]! = (linkedWords p)[off / 4]! := by
    rw [getElem!_pos words (16 + off / 4) htotal, getElem!_pos (linkedWords p) (off / 4) hind]
    simp only [words, List.getElem_toArray]
    rw [List.getElem_append_right (by rw [hlen]; omega)]
    have he : 16 + off / 4 - (leafWords.toList ++ List.ofFn gap).length = off / 4 := by
      rw [hlen]
      omega
    simp only [he, Array.getElem_toList]
  rw [hw]

theorem blFetch {e : Env} {p : Preset} (hm : Match p e) {s : State} {off : Nat}
    (hc : e.prog.CodeLoaded s.mem) (ho : off ∈ callSites p)
    (hs : s.pc = e.base + 64#64 + addr off) :
    e.prog.fetchMem s.mem s.pc = some (.bl (callDisp off)) := by
  have hsite : off % 4 = 0 ∧ off / 4 < (linkedWords p).size := by
    cases p <;> simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at ho <;>
      rcases ho with rfl | rfl | rfl | rfl <;> decide
  rw [wrapperFetch hm hc hsite.1 hsite.2 hs]
  exact (callTarget (e.base + 64#64) ho).1

/-- Retire the wrapper's BL before invoking the kernel-checked leaf theorem.
The caller supplies the verified pointer ABI premises for that retired state. -/
theorem linkCall {p : Preset} {e : Env} {s : State} {off : Nat}
    (hm : Match p e) (ho : off ∈ callSites p) (hs : s.pc = e.base + 64#64 + addr off)
    (hc : e.prog.CodeLoaded s.mem) (running : s.status = .Running)
    (args : AllZero.Args)
    (he : AllZero.Entry (calledState e s).mem.read8 args)
    (ha : Admissible (AllZero.argsList args) 0 (AllZero.readable (calledState e s).mem.read8 args)
      (AllZero.writable (calledState e s).mem.read8 args)
      (leafEnv e (calledState e s)) (calledState e s).mem.read8) :
    ∃ f ev run, DWalk e.prog e.mkEvent 0 (calledState e s) f ev ∧
      (∀ final tail, DWalk e.prog e.mkEvent 0 f final tail →
        DWalk e.prog e.mkEvent 0 s final (e.mkEvent (.bl (callDisp off)) s :: (ev ++ tail))) ∧
      AllZero.spec.Guarantees .arm64 lantern_all_zero.stepBound
        (stack (leafEnv e (calledState e s))) (calledState e s).mem.read8 args run ∧
      Leaf.returned (leafEnv e (calledState e s)) f ∧
      run = project (leafEnv e (calledState e s)) f ev := by
  obtain ⟨⟨f, run, hx⟩, hcorrect⟩ :=
    lantern_all_zero.equal (leafEnv e (calledState e s)) _ args he ⟨leafMatch, ha⟩
  obtain ⟨ev, hw, hr⟩ := hx
  have hw' : DWalk e.prog e.mkEvent 0 (calledState e s) f ev := by
    rw [hm.mkEvent]
    exact liftWalk hm (calledState e s) hw
  have hc' := hcorrect f run ⟨ev, hw, hr⟩
  refine ⟨f, ev, run, hw', ?_, hc'.1, hc'.2, hr⟩
  intro final tail ht
  have hf := blFetch hm hc ho hs
  have hbl := blExec (e := e) ho hs
  have hd : depthAfter (.bl (callDisp off)) 0 = 1 := rfl
  have hnr : ¬(isReturn (.bl (callDisp off)) = true ∧ 0 = 0) := by
    change ¬(false = true ∧ 0 = 0)
    decide
  apply DWalk.step running hf hnr
  rw [hbl, hd]
  exact appendWalk hw' ht

/-- The exact callee trace and store after the caller's real BL. -/
theorem linkReplay {p : Preset} {e : Env} {s : State} {off : Nat}
    (hm : Match p e) (ho : off ∈ callSites p) (hs : s.pc = e.base + 64#64 + addr off)
    (hc : e.prog.CodeLoaded s.mem) (running : s.status = .Running)
    (args : AllZero.Args)
    (he : AllZero.Entry (calledState e s).mem.read8 args)
    (ha : Admissible (AllZero.argsList args) 0 (AllZero.readable (calledState e s).mem.read8 args)
      (AllZero.writable (calledState e s).mem.read8 args)
      (leafEnv e (calledState e s)) (calledState e s).mem.read8) :
    let sub := leafEnv e (calledState e s)
    let obs := lantern_all_zero.events sub args (AllZero.count sub.state.mem.read8 args)
    ∃ f, lantern_all_zero.Replay sub sub.state.mem.read8 args f ∧
      (∀ final tail, DWalk e.prog e.mkEvent 0 f final tail →
        DWalk e.prog e.mkEvent 0 s final (e.mkEvent (.bl (callDisp off)) s :: (obs ++ tail))) := by
  obtain ⟨f, _, _, hw, continued, _, _, _⟩ := linkCall hm ho hs hc running args he ha
  obtain ⟨u, hu⟩ := lantern_all_zero.replay (leafEnv e (calledState e s))
    (calledState e s).mem.read8 args he ⟨leafMatch, ha⟩
  let sub := leafEnv e (calledState e s)
  have hw' : DWalk e.prog e.mkEvent 0 (calledState e s) u
      (lantern_all_zero.events sub args (AllZero.count sub.state.mem.read8 args)) := by
    rw [hm.mkEvent]
    exact liftWalk hm (calledState e s) hu.walked
  obtain ⟨rfl, hobs⟩ := hw.unique hw'
  rw [hobs] at continued
  exact ⟨f, hu, continued⟩

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
