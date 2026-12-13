import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Close

/-! The section 8 obligations for the actual linked RV64 Bellatrix body. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

structure Environment where
  sail : SailMachine
  cpu : CPU
  base : Addr
  preset : Preset
  frame : Nat

def Environment.execRun (e : Environment) (sail : SailMachine) (s : CPU) (final : SailMachine) (f : CPU)
    (ev : List Event) : Prop :=
  CloseRun e.base (returnSite e.base e.preset) sail final ev ∧
  StateAgrees ramWindowPred final f ∧
  ∀ q, ramWindowPred q 1 = false → f.mem q = s.mem q

def Environment.platform (e : Environment) : Contract.Env :=
  { sail := e.sail
    cpu := e.cpu
    base := e.base
    textBytes := (linkedBytes e.preset).size
    entryOffset := 0
    bound := 128
    calleeName := fun q => if q = leafBase e.base then "lantern_all_zero" else ""
    view := StateAgrees ramWindowPred e.sail e.cpu
    board := ScalarBoard e.sail
    placed := wrapperLoaded e.preset e.base e.cpu
    imageRead := RAMWindow e.base ((linkedBytes e.preset).size+2)
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := e.execRun }

structure Admit (e : Environment) (m : Memory) (a : Args) : Prop where
  preset : e.preset = a.preset
  active : Active e.base a.preset e.sail e.cpu
  frame : FrameEntry e.base m a e.frame e.cpu
  entry : e.cpu.pc = e.base

def SamePublic (e₁ e₂ : Environment) : Prop :=
  e₁.base = e₂.base ∧ e₁.preset = e₂.preset ∧ e₁.frame = e₂.frame ∧
  e₁.cpu.pc = e₂.cpu.pc ∧ e₁.cpu.reg 1#5 = e₂.cpu.reg 1#5 ∧ e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 ∧
  ∀ r ∈ lp64dArgRegs, e₁.cpu.reg (BitVec.ofNat 5 r) = e₂.cpu.reg (BitVec.ofNat 5 r)

def machine : Lantern.Contract.Machine Args where
  Env := Environment
  Final := Final
  admissible := Admit
  stack e := stack e.platform
  exec e := Exec e.platform
  returned e f := Returned e.platform f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧
    SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 3298

theorem stackFits {e m a} (ha : Admit e m a) : e.frame+128 ≤ 0x100000000 := by
  have fr := ha.frame.fits
  have hi := ha.frame.room.2
  have hnat : (addr e.frame).toNat = e.frame := by
    unfold Fits at fr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rwa [hnat] at hi

theorem stack_eq {e m a} (ha : Admit e m a) (q : Address) :
    stack e.platform q ↔ Within e.frame 128 q := by
  have hf := stackFits ha
  unfold stack Within
  change (e.cpu.reg 2#5).toNat - 128 ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat ↔ _
  rw [ha.frame.sp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.frame+128 < 2^64)]
  simp only [Nat.add_sub_cancel]

theorem unmapped {e m a} (he : Entry m a) (ha : Admit e m a) {q : Address}
    (h : ramWindowPred q 1 = false) : ¬Within e.frame 128 q ∧ ¬writable m a q := by
  constructor
  · intro hh
    have hn := ha.frame.fits
    unfold Fits at hn
    have hnat : (addr e.frame).toNat = e.frame := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlo := ha.frame.room.1
    have hhi := ha.frame.room.2
    rw [hnat] at hlo hhi
    unfold Within at hh
    have htrue : ramWindowPred q 1 = true := decide_eq_true ⟨by omega, by omega⟩
    exact Bool.false_ne_true (h.symm.trans htrue)
  · intro hh
    have hf := he.outFits
    unfold Fits at hf
    have hnat : (addr a.out).toNat = a.out := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlo := ha.frame.outPerm.1
    have hhi := ha.frame.outPerm.2
    rw [hnat] at hlo hhi
    unfold writable Within at hh
    have htrue : ramWindowPred q 1 = true := decide_eq_true ⟨by omega, by omega⟩
    exact Bool.false_ne_true (h.symm.trans htrue)

theorem finished {e m a} (he : Entry m a) (ha : Admit e m a) :
    ∃ f : Final, Completed e.base m a e.frame e.sail e.cpu f.sail f.cpu ∧
      e.execRun e.sail e.cpu f.sail f.cpu (executionEvents e.base m a e.frame) := by
  obtain ⟨u, f, h⟩ := execute he ha.frame ha.active ha.entry
  refine ⟨⟨u,f⟩, h, ⟨?_, h.view, ?_⟩⟩
  · change CloseRun e.base (returnSite e.base e.preset) e.sail u _
    rw [ha.preset]
    exact closeObserved ha.active h
  · intro q hq
    have hh := unmapped he ha hq
    rw [h.frame q hh.1 hh.2, ha.frame.memory]

theorem cpuSame {e : Environment} {f g : Final} {xs ys}
    (h : e.execRun e.sail e.cpu f.sail f.cpu xs) (hx : e.execRun e.sail e.cpu g.sail g.cpu ys) :
    g.sail = f.sail ∧ ys = xs ∧ g.cpu.pc = f.cpu.pc ∧
      (∀ r, g.cpu.reg r = f.cpu.reg r) ∧ g.cpu.mem = f.cpu.mem := by
  obtain ⟨hf, ht⟩ := CloseRun.unique hx.1 h.1
  have hv := hx.2.1
  rw [hf] at hv
  refine ⟨hf, ht, ((Option.some.inj (hv.regs.pc.symm.trans h.2.1.regs.pc))), ?_, ?_⟩
  · intro r
    exact Option.some.inj ((hv.regs.gprs r).symm.trans (h.2.1.regs.gprs r))
  · funext q
    cases hq : ramWindowPred q 1
    · exact (hx.2.2 q hq).trans (h.2.2 q hq).symm
    · exact Option.some.inj ((hv.ram q hq).symm.trans (h.2.1.ram q hq))

theorem returned {e : Environment} {m a} {f : Final} (h : Completed e.base m a e.frame e.sail e.cpu f.sail f.cpu) :
    Returned e.platform f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail f.sail := by
  refine ⟨⟨h.returnPC, ?_⟩, h.restoredWords 0, h.observed.system⟩
  intro n hn
  have hm : n = 2 ∨ BitVec.ofNat 5 n ∈ unchangedLP64D ∨
      ∃ j : Fin 11, BitVec.ofNat 5 n = savedRegister ⟨j.val, by have := j.isLt; omega⟩ := by
    unfold lp64dPreservedRegs at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hm with rfl | hn | ⟨j,hj⟩
  · exact h.restoredSP
  · exact h.stable _ hn
  · rw [hj]
    exact h.restoredWords j

theorem scanCount (base : Addr) (m : Memory) (a : Args) (frame : Nat) (sc : Scan) :
    (scanEvents base m a frame sc).length = 6*sc.length+16 := by
  unfold scanEvents
  simp only [List.length_append, lantern_all_zero.eventsLength, stagingEvents, callEvents,
    List.length_cons, List.length_nil]
  omega

open Classical in
theorem eventBound (base : Addr) (m : Memory) (a : Args) (frame : Nat) :
    (executionEvents base m a frame).length ≤ 3298 := by
  have hl : (lastScanEvents base m a frame).length ≤ 609 := by
    unfold lastScanEvents
    split <;> simp only [List.length_append, scanCount, Scan.length, gateEvents, List.length_cons, List.length_nil] <;> decide
  have hc : (coreEvents base m a frame).length ≤ 3262 := by
    unfold coreEvents
    repeat' split
    all_goals simp only [List.length_append, scanCount, Scan.length, gateEvents, extraEvents,
      List.length_cons, List.length_nil]
    all_goals omega
  have hPrefix (n : Nat) (hn : n ≤ 12) : (saveEvents base frame n hn).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [saveEvents, List.length_append, List.length_cons, List.length_nil, ih (by omega)]
  have hPop (n : Nat) : (restoreEvents base frame a.preset n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [restoreEvents, List.length_append, List.length_cons, List.length_nil, ih]
  simp only [executionEvents, List.length_append, entryEvents, finishEvents, headerEvents, returnEvents,
    List.length_cons, List.length_nil, hPrefix 12 (by decide), hPop 11]
  omega

private theorem maxLe {α : Type} (f : α → Nat) (xs : List α) (n k : Nat)
    (hk : k ≤ n) (h : ∀ x ∈ xs, f x ≤ n) : (xs.map f).foldl max k ≤ n := by
  induction xs generalizing k with
  | nil => exact hk
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (max k (f x)) (Nat.max_le.mpr ⟨hk, h x (List.mem_cons_self ..)⟩) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem equal : IsMergeTransitionComplete.spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Environment at e
  obtain ⟨f, hf, hrun⟩ := finished he ha
  let ev := executionEvents e.base m a e.frame
  refine ⟨⟨f, project e.platform f.cpu ev, ev, hrun, rfl⟩, ?_⟩
  intro g run h
  change Final at g
  change Exec e.platform g run at h
  obtain ⟨es, hwalk, rfl⟩ := h
  obtain ⟨hs, htrace, hpc, hg, hm⟩ := cpuSame hrun hwalk
  subst es
  have hk := traceOk (base := e.base) he ha.frame.fits
  have hdata (w : Bool) (p : Address) (hp : p ∈ dataBytes e.platform w ev) :
      if w then writable m a p else readable m a p ∧ isPublic m a p := by
    unfold dataBytes at hp
    obtain ⟨hin, hskip⟩ := List.mem_filter.mp hp
    obtain ⟨d, hds, hdp⟩ := List.mem_flatMap.mp hin
    obtain ⟨hd, hdw⟩ := List.mem_filter.mp hds
    have hn : ¬Within e.frame 128 p := by
      intro h
      have hs := (stack_eq ha p).mpr h
      simp [hs] at hskip
    have dw : d.write = w := beq_iff_eq.mp hdw
    simpa only [dw] using (hk.2 d hd p hdp).resolve_left hn
  have hflag : flag m a < 2^64 := by unfold flag; split <;> decide
  have hresult : IsMergeTransitionComplete.spec.result m a (project e.platform g.cpu ev).status g.cpu.mem := by
    refine ⟨?_, hflag, ?_⟩
    · change (g.cpu.reg 10#5).toNat = _
      rw [hg, hf.success]
      rfl
    · rw [hm]
      exact hf.output
  have hr := returned (e := e) (f := f) hf
  refine ⟨?_, ?_⟩
  · change IsMergeTransitionComplete.spec.Guarantees .riscv64 stepBound (stack e.platform) m a
      (project e.platform g.cpu ev)
    constructor
    · exact hresult
    · intro p hp
      simp only [project] at hp
      change writable m a p ∨ _
      exact .inl (hdata true p hp)
    · intro p hp
      simp only [project] at hp
      change readable m a p ∨ _
      have hs : readable m a p ∧ isPublic m a p := hdata false p hp
      exact .inl hs.1
    · intro p hw _ hstack
      simp only [project, hm]
      exact hf.frame p (fun h => hstack ((stack_eq ha p).mpr h)) hw
    · intro hn
      exact (hn hresult.1).elim
    · intro _; rfl
    · intro c hc
      simp only [project] at hc
      obtain ⟨x, hx, hname⟩ := List.mem_filterMap.mp hc
      rcases (hk.1 x hx).2 with hn | hh
      · simp [hn] at hname
      · simpa [hh, Environment.platform, IsMergeTransitionComplete.spec] using hname.symm
    · simp only [project, IsMergeTransitionComplete.spec]
      change stackUse e.platform ev ≤ 128
      apply maxLe (fun x => (e.cpu.reg 2#5-x.sp).toNat) ev 128 0 (by decide)
      intro x hx
      rcases (hk.1 x hx).1 with h₀ | h₁
      · rw [ha.frame.sp, h₀, BitVec.sub_self]
        decide
      · rw [ha.frame.sp, h₁, ← frameAddr, BitVec.add_comm, BitVec.add_sub_cancel]
        decide
    · simp only [project, stepBound]
      exact eventBound e.base m a e.frame
    · rfl
  · exact ⟨⟨hpc.trans hr.1.1, fun r h => (hg _).trans (hr.1.2 r h)⟩,
      (hg _).trans hr.2.1, hs.symm ▸ hr.2.2⟩

theorem actualTrace {e₁ e₂ : Environment} {m₁ m₂ a} {f₁ f₂ : Final} {xs ys} (he₁ : Entry m₁ a) (he₂ : Entry m₂ a)
    (ha₁ : Admit e₁ m₁ a) (ha₂ : Admit e₂ m₂ a) (hpub : SamePublic e₁ e₂)
    (hmem : SamePublicBytes m₁ m₂ a)
    (h₁ : e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu xs)
    (h₂ : e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu ys) : xs = ys := by
  obtain ⟨u, _, hu⟩ := finished he₁ ha₁
  obtain ⟨v, _, hv⟩ := finished he₂ ha₂
  obtain ⟨hb, _, hfr, _⟩ := hpub
  rw [(CloseRun.unique h₁.1 hu.1).2, (CloseRun.unique h₂.1 hv.1).2, hb, hfr, traceCongr he₁ hmem]

theorem publicTrace : IsMergeTransitionComplete.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm ex₁ ex₂
  change Environment at e₁ e₂
  change Exec e₁.platform f₁ r₁ at ex₁
  change Exec e₂.platform f₂ r₂ at ex₂
  obtain ⟨xs,hx,rfl⟩ := ex₁
  obtain ⟨ys,hy,rfl⟩ := ex₂
  have hev := actualTrace (f₁ := f₁) (f₂ := f₂) he₁ he₂ ha₁ ha₂ hpub hm hx hy
  obtain ⟨hb,hp,hfr,_⟩ := hpub
  have sameStack : stack e₁.platform = stack e₂.platform :=
    by
      funext p
      exact propext (by rw [stack_eq ha₁, stack_eq ha₂, hfr])
  have sameImg : image e₁.platform = image e₂.platform := by
    funext p
    simp only [image, Environment.platform, hb, hp]
  have hdata (w : Bool) : dataBytes e₁.platform w xs = dataBytes e₂.platform w ys := by
    rw [hev]
    unfold dataBytes
    have hs (p : Address) : decide (stack e₁.platform p) = decide (stack e₂.platform p) := by
      have he := congrFun sameStack p
      by_cases h : stack e₁.platform p
      · have h' := he ▸ h
        simp only [h, h', decide_true]
      · have h' : ¬stack e₂.platform p := fun hh => h (he.symm ▸ hh)
        simp only [h, h', decide_false]
    have hi (p : Address) : decide (image e₁.platform p) = decide (image e₂.platform p) := by
      have he := congrFun sameImg p
      by_cases h : image e₁.platform p
      · have h' := he ▸ h
        simp only [h, h', decide_true]
      · have h' : ¬image e₂.platform p := fun hh => h (he.symm ▸ hh)
        simp only [h, h', decide_false]
    simp only [hs, hi]
  have hcalls : calls e₁.platform xs = calls e₂.platform ys := by
    rw [hev]
    simp only [calls, Environment.platform, hb]
  exact ⟨hdata false, hdata true, hcalls, rfl, congrArg List.length hev⟩

def controlExecution (e : Environment) (f : Final) (pcs : List Address) : Prop :=
  ∃ ev, e.execRun e.sail e.cpu f.sail f.cpu ev ∧ pcs = ev.map Event.pc

theorem controlTrace :
    ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂,
      Entry m₁ a → Entry m₂ a → Admit e₁ m₁ a → Admit e₂ m₂ a → SamePublic e₁ e₂ →
      SamePublicBytes m₁ m₂ a → controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx hy
  obtain ⟨xs, hx, rfl⟩ := hx
  obtain ⟨ys, hy, rfl⟩ := hy
  exact congrArg (List.map Event.pc) (actualTrace (f₁ := f₁) (f₂ := f₂) he₁ he₂ ha₁ ha₂ hp hm hx hy)

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
