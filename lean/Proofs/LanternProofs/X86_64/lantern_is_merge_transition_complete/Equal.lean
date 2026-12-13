import LanternProofs.X86_64.lantern_is_merge_transition_complete.Epilogue

/-! Baseline guarantees and ordered observations of the exact linked SysV execution. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := Admit
  stack := stack
  exec := Exec
  returned e f := Contract.Returned e f ∧ Live f ∧ lantern_all_zero.floatingState f = lantern_all_zero.floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 3312

private def Allowed (e : Env) (m : Memory) (a : Args) (d : DataAccess) : Prop :=
  ∀ p ∈ d.addresses, stack e p ∨ if d.write then writable m a p else readable m a p

private def Scoped (e : Env) (m : Memory) (a : Args) (ds : List DataAccess) : Prop :=
  ∀ d ∈ ds, Allowed e m a d

private theorem Scoped.append {e m a} {xs ys : List DataAccess}
    (hx : Scoped e m a xs) (hy : Scoped e m a ys) : Scoped e m a (xs ++ ys) :=
  fun d hd => (List.mem_append.mp hd).elim (hx d) (hy d)

private theorem Scoped.nil (e : Env) (m : Memory) (a : Args) : Scoped e m a [] :=
  fun _ h => (List.not_mem_nil h).elim

private theorem Scoped.cons {e m a} {x : DataAccess} {xs : List DataAccess}
    (hx : Allowed e m a x) (hs : Scoped e m a xs) : Scoped e m a (x :: xs) := by
  intro d hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hx
  · exact hs d hm

private theorem byteInSpan {b n : Nat} {w : Bool} (hfit : Fits b n) {p : Val}
    (h : p ∈ (DataAccess.mk w (addr b) n).addresses) : Within b n p := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  have hj := List.mem_range.mp hk
  rw [← BitVec.ofNat_add]
  exact within_addr hfit hj

private theorem stackAccess {e m a} {b n : Nat} {w : Bool}
    (hf : Fits b n) (hs : ∀ p, Within b n p → stack e p) :
    Allowed e m a ⟨w, addr b, n⟩ :=
  fun p hp => .inl (hs p (byteInSpan hf hp))

private theorem scratchAccess {e m a} (ha : Admit e m a) {b off : Nat} {w : Bool}
    (hb : b = stackBase e + off) (ho : off + 8 ≤ 136) :
    Allowed e m a ⟨w, addr b, 8⟩ := by
  subst b
  exact stackAccess (slotFits ha ho) (slotInside ha ho)

private theorem readAccess {e m a} {b n : Nat}
    (hf : Fits b n) (hr : ∀ p, Within b n p → readable m a p) :
    Allowed e m a ⟨false, addr b, n⟩ :=
  fun p hp => .inr (hr p (byteInSpan hf hp))

private theorem entryScoped {e m a} (he : Entry m a) (ha : Admit e m a) :
    Scoped e m a (entryAccess e a) := by
  apply Scoped.append
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    have hs := List.mem_range.mp hk
    exact stackAccess (saveSlotFit ha hs) (fun _ => saveSlotInside ha hs)
  · exact Scoped.cons (scratchAccess ha (frameAddresses ha).2.2.2 (by decide))
      (Scoped.cons (readAccess he.offsetFits he.offsetReadable) (Scoped.nil e m a))

private theorem scanScoped {e m a} (he : Entry m a) (ha : Admit e m a) (sc : Scan) :
    Scoped e m a (scanPlan e m a sc).accesses := by
  change Scoped e m a (scanAccess e m a sc ++ [⟨false, addr (flagAddr e), 8⟩])
  have hs : Allowed e m a ⟨false, addr (stackBase e), 8⟩ :=
    scratchAccess ha (Nat.add_zero _).symm (by decide)
  have hl : Allowed e m a ⟨false, addr (lenAddr e), 8⟩ :=
    scratchAccess ha (frameAddresses ha).2.1 (by decide)
  apply Scoped.append
  · change Scoped e m a ([⟨true, addr (lenAddr e), 8⟩, ⟨true, addr (stackBase e), 8⟩] ++
      (([⟨false, addr (lenAddr e), 8⟩] ++
        (List.range sc.length).map (fun k => ⟨false, addr (sc.base m a + k), 1⟩)) ++
      [⟨true, addr (flagAddr e), 8⟩, ⟨false, addr (stackBase e), 8⟩]))
    apply Scoped.append
    · exact Scoped.cons (scratchAccess ha (frameAddresses ha).2.1 (by decide))
        (Scoped.cons (scratchAccess ha (Nat.add_zero _).symm (by decide)) (Scoped.nil e m a))
    · apply Scoped.append
      · apply Scoped.cons hl
        intro d hd
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
        have hk := List.mem_range.mp hk
        have hf : Fits (sc.base m a) sc.length := he.subHeaderFits sc.fits
        apply readAccess (show Fits (sc.base m a + k) 1 by unfold Fits at *; omega)
        intro p hp
        apply he.headerReadable sc.fits p
        change Within (sc.base m a) sc.length p
        unfold Within at *
        omega
      · exact Scoped.cons (scratchAccess ha (frameAddresses ha).2.2.1 (by decide))
          (Scoped.cons hs (Scoped.nil e m a))
  · exact Scoped.cons (scratchAccess ha (frameAddresses ha).2.2.1 (by decide)) (Scoped.nil e m a)

private theorem extraScoped {e m a} (he : Entry m a) :
    Scoped e m a (extraPlan e m a).accesses :=
  Scoped.cons (readAccess (he.subHeaderFits (by decide : 0x1c8 + 8 ≤ headerFixed))
    (he.headerReadable (by decide : 0x1c8 + 8 ≤ headerFixed))) (Scoped.nil e m a)

private theorem exitScoped {e m a} (he : Entry m a) (ha : Admit e m a) :
    Scoped e m a (exitPlan e a).accesses := by
  apply Scoped.append
  · exact Scoped.cons (scratchAccess ha (frameAddresses ha).2.2.2 (by decide))
      (Scoped.cons (fun _ hp => .inr (byteInSpan he.outFits hp)) (Scoped.nil e m a))
  · apply Scoped.append
    · intro d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
      have hidx : 5 - k < 6 := by omega
      exact stackAccess (saveSlotFit ha hidx) (fun _ => saveSlotInside ha hidx)
    · apply Scoped.cons _ (Scoped.nil e m a)
      apply stackAccess (originRoom ha).2
      intro p hp
      apply (stackRange ha p).mpr
      have hlo := (originRoom ha).1
      unfold Within stackBase at *
      omega

private theorem feeScoped {e m a} (he : Entry m a) (ha : Admit e m a) :
    Scoped e m a (feePlan e m a).accesses := by
  unfold feePlan
  split
  · exact ((scanScoped he ha .feeAndHash).append (Scoped.nil e m a)).append (scanScoped he ha .transactions)
  · exact (scanScoped he ha .feeAndHash).append (Scoped.nil e m a)

private theorem completeScoped {e m a} (he : Entry m a) (ha : Admit e m a) :
    Scoped e m a (completePlan e m a).accesses := by
  apply Scoped.append _ (exitScoped he ha)
  have hp := ((entryScoped he ha).append (scanScoped he ha .packed)).append (Scoped.nil e m a)
  have hw := (hp.append (scanScoped he ha .words)).append (Scoped.nil e m a)
  have hx := hw.append (extraScoped he)
  unfold corePlan
  split
  · split
    · split
      · exact hx.append (feeScoped he ha)
      · exact hx.append (Scoped.nil e m a)
    · exact hw.append (Scoped.nil e m a)
  · exact hp.append (Scoped.nil e m a)

private def atPosition (e : Env) (x : Val × Instr) : Option String :=
  callName e { e.cpu with rip := x.1 } x.2

private theorem callsFromRun {e : Env} {s f : Cpu} {tr : Trace}
    (hr : Lantern.Models.X86_64.Run e.fetch s tr f) :
    calls e (observe s (tr.map Prod.snd)) = tr.filterMap (atPosition e) := by
  induction hr with
  | nil => rfl
  | @step s i l f _ _ _ hi =>
    simp only [List.map_cons, observe, calls, List.filterMap_cons, atPosition] at hi ⊢
    rw [hi]
    cases h : i.op <;> simp [callName, h]

private def Declared (e : Env) (tr : Trace) : Prop :=
  ∀ x ∈ tr, atPosition e x = none ∨ atPosition e x = some "lantern_all_zero"

private theorem Declared.append {e : Env} {x y : Trace}
    (hx : Declared e x) (hy : Declared e y) : Declared e (x ++ y) :=
  fun v h => (List.mem_append.mp h).elim (hx v) (hy v)

private theorem Declared.ofNoCall {e : Env} {tr : Trace}
    (h : ∀ x ∈ tr, isCall x.2 = false) : Declared e tr := by
  intro x hx
  left
  have hn := h x hx
  exact callName_none_of_not_call e _ _ hn

private theorem entryDeclared (e : Env) (p : Preset) : Declared e (entryTrace e p) := by
  apply Declared.ofNoCall
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl

private theorem scanDeclared {e m a} (ha : Admit e m a) (sc : Scan) :
    Declared e (scanPlan e m a sc).trace := by
  apply Declared.append
  · unfold scanTrace
    apply Declared.append
    · apply Declared.ofNoCall
      intro x hx
      simp only [stageTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · right
        change some (e.calleeName (e.base + addr (callOffset sc) + 5 + callDisp (callOffset sc))) = _
        have ht := (callTarget e.base (off := callOffset sc) (by cases sc <;> decide)).1
        exact congrArg some ((congrArg e.calleeName ht).trans ha.matching.leafLabel)
      · exact (Declared.ofNoCall (e := e) (lantern_all_zero.linkedTraceNoCall
          { e with base := leafBase e.base } sc.length)) x hx
  · apply Declared.ofNoCall
    intro x hx
    have h := List.mem_singleton.mp hx
    subst x
    rfl

private theorem branchDeclared (e : Env) (g : Gate) : Declared e (branchPlan e g).trace := by
  apply Declared.ofNoCall
  intro x hx
  simp only [branchPlan, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

private theorem extraDeclared (e : Env) (m : Memory) (a : Args) : Declared e (extraPlan e m a).trace := by
  apply Declared.ofNoCall
  intro x hx
  simp only [extraPlan, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem exitDeclared (e : Env) (a : Args) : Declared e (exitPlan e a).trace := by
  apply Declared.append
  · apply Declared.ofNoCall
    intro x hx
    simp only [storePlan, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  · apply Declared.ofNoCall
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      rfl
    · have h := List.mem_singleton.mp hx
      subst x
      rfl

private theorem completeDeclared {e m a} (ha : Admit e m a) :
    Declared e (completePlan e m a).trace := by
  apply Declared.append _ (exitDeclared e a)
  have hp := ((entryDeclared e a.preset).append (scanDeclared ha .packed)).append (branchDeclared e .packed)
  have hw := (hp.append (scanDeclared ha .words)).append (branchDeclared e .words)
  have hx := hw.append (extraDeclared e m a)
  have hf : Declared e (feePlan e m a).trace := by
    unfold feePlan
    split
    · exact ((scanDeclared ha .feeAndHash).append (branchDeclared e .shared)).append (scanDeclared ha .transactions)
    · exact (scanDeclared ha .feeAndHash).append (branchDeclared e .shared)
  unfold corePlan
  split
  · split
    · split
      · exact hx.append hf
      · exact hx.append (branchDeclared e .shared)
    · exact hw.append (branchDeclared e .shared)
  · exact hp.append (branchDeclared e .shared)

theorem equal : IsMergeTransitionComplete.spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, trace, hrun, hclose, hstep, habi, hresult, hmemory, hlive, hfp, hobs⟩ := execution he ha
  refine ⟨⟨f, project e f trace, trace, hrun, hclose, rfl⟩, ?_⟩
  intro g run hg
  change Exec e g run at hg
  obtain ⟨tr, hr, hc, rfl⟩ := hg
  obtain ⟨ht, hg⟩ := closes_unique hr hc hrun hclose
  subst tr
  subst g
  have hs := completeScoped he ha
  have hdata (w : Bool) (p : Val) (hp : p ∈ dataBytes e w (observe e.cpu (trace.map Prod.snd))) :
      if w then writable m a p else readable m a p := by
    unfold dataBytes at hp
    rw [hobs.2.access] at hp
    obtain ⟨hin, hskip⟩ := List.mem_filter.mp hp
    obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp hin
    obtain ⟨hd, hdw⟩ := List.mem_filter.mp hd
    have hn : ¬stack e p := by
      intro h
      simp [h] at hskip
    have dw : d.write = w := beq_iff_eq.mp hdw
    simpa only [dw] using (hs d hd p hdp).resolve_left hn
  refine ⟨⟨hresult, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, hstep, rfl⟩, habi, hlive, hfp⟩
  · exact fun p hp => .inl (hdata true p hp)
  · exact fun p hp => .inl (hdata false p hp)
  · exact fun p hw _ hk => hmemory p hk hw
  · intro hn
    exact (hn hresult.1).elim
  · intro c hc
    change c ∈ calls e (observe e.cpu (trace.map Prod.snd)) at hc
    rw [callsFromRun hrun] at hc
    obtain ⟨x, hx, hname⟩ := List.mem_filterMap.mp hc
    have hd := completeDeclared ha x (hobs.1 ▸ hx)
    rcases hd with hn | hs
    · simp [hn] at hname
    · simpa [hs, spec] using hname.symm
  · change stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 136
    exact stackUse_le_of_all e _ 136 hobs.2.within

private theorem plansPublic {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂) (hd : SamePublicBytes m₁ m₂ a) :
    completePlan e₁ m₁ a = completePlan e₂ m₂ a := by
  have horigin : origin e₁ = origin e₂ := congrArg BitVec.toNat hp.2.2.2.2.2.1
  have hhead := headerBase_public he hd
  have hextra := extraCount_public he hd
  have hlen : lenAddr e₁ = lenAddr e₂ := by simp only [lenAddr, localBase, horigin]
  have hflag : flagAddr e₁ = flagAddr e₂ := by simp only [flagAddr, localBase, horigin]
  have hstack : stackBase e₁ = stackBase e₂ := congrArg (· - 128) horigin
  have hscan (sc : Scan) : scanPlan e₁ m₁ a sc = scanPlan e₂ m₂ a sc := by
    unfold scanPlan scanTrace scanAccess stageTrace loadPlan callArgs Scan.base
    rw [hp.1, hlen, hflag, hstack, hhead]
  have hentry : (⟨entryTrace e₁ a.preset, entryAccess e₁ a⟩ : Plan) =
      ⟨entryTrace e₂ a.preset, entryAccess e₂ a⟩ := by
    simp only [entryTrace, entryAccess, pushTrace, pushAccess, saveSlot, hstack, outputSlot, localBase, hp.1, horigin]
  have hbranch (g : Gate) : branchPlan e₁ g = branchPlan e₂ g := by simp only [branchPlan, hp.1]
  have hcheck : extraPlan e₁ m₁ a = extraPlan e₂ m₂ a := by simp only [extraPlan, hp.1, hhead]
  have hexit : exitPlan e₁ a = exitPlan e₂ a := by
    simp only [exitPlan, returnPlan, storePlan, restoredTrace, restoredAccess, saveSlot, hstack,
      outputSlot, localBase, hp.1, horigin]
  unfold completePlan corePlan feePlan
  simp only [hentry, hscan, hbranch, hcheck, hexit, hextra]
  have pp := Scan.zeroPublic .packed he hd
  have pw := Scan.zeroPublic .words he hd
  have pf := Scan.zeroPublic .feeAndHash he hd
  by_cases h₁ : Scan.packed.zero m₁ a
  · rw [ite_eq_left h₁, ite_eq_left (pp.mp h₁)]
    by_cases h₂ : Scan.words.zero m₁ a
    · rw [ite_eq_left h₂, ite_eq_left (pw.mp h₂)]
      by_cases h₃ : extraCount m₂ a = 0
      · rw [ite_eq_left h₃, ite_eq_left h₃]
        by_cases h₄ : Scan.feeAndHash.zero m₁ a
        · rw [ite_eq_left h₄, ite_eq_left (pf.mp h₄)]
        · rw [ite_eq_right h₄, ite_eq_right (fun hz => h₄ (pf.mpr hz))]
      · rw [ite_eq_right h₃, ite_eq_right h₃]
    · rw [ite_eq_right h₂, ite_eq_right (fun hz => h₂ (pw.mpr hz))]
  · rw [ite_eq_right h₁, ite_eq_right (fun hz => h₁ (pp.mpr hz))]

private theorem declaredLabels {e₁ e₂ : Env} {tr : Trace} (h₁ : Declared e₁ tr) (h₂ : Declared e₂ tr) :
    tr.filterMap (atPosition e₁) = tr.filterMap (atPosition e₂) := by
  suffices h : ∀ x ∈ tr, atPosition e₁ x = atPosition e₂ x by
    induction tr with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, h x (List.mem_cons_self ..)]
      rw [ih (fun w hm => h₁ w (List.mem_cons_of_mem _ hm))
        (fun w hm => h₂ w (List.mem_cons_of_mem _ hm)) (fun w hm => h w (List.mem_cons_of_mem _ hm))]
  intro x hx
  by_cases hc : isCall x.2 = false
  · exact (callName_none_of_not_call _ _ _ hc).trans (callName_none_of_not_call _ _ _ hc).symm
  · have nonempty (e : Env) : atPosition e x ≠ none := by
      unfold atPosition callName
      cases h : x.2.op <;> simp [isCall, h] at hc
      rename_i target
      cases target <;> simp
    rw [(h₁ x hx).resolve_left (nonempty e₁), (h₂ x hx).resolve_left (nonempty e₂)]

private theorem followsRun {e : Env} {m : Memory} {a : Args} {f : Cpu} {tr : Trace}
    (he : Entry m a) (ha : Admit e m a) (hr : Lantern.Models.X86_64.Run e.fetch e.cpu tr f)
    (hc : closes 0 tr = true) : Follows e e.cpu tr (completePlan e m a) := by
  obtain ⟨_, _, hu, hs, _, _, _, _, _, _, hobs⟩ := execution he ha
  exact (closes_unique hr hc hu hs).1.symm ▸ hobs

theorem publicTrace : IsMergeTransitionComplete.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hp hd hr₁ hr₂
  change Env at e₁ e₂
  change Exec e₁ f₁ r₁ at hr₁
  change Exec e₂ f₂ r₂ at hr₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := hr₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := hr₂
  have h₁ := followsRun he₁ ha₁ hw₁ hc₁
  have h₂ := followsRun he₂ ha₂ hw₂ hc₂
  have hplan := plansPublic he₁ hp hd
  have ht : t₁ = t₂ := h₁.1.trans ((congrArg Plan.trace hplan).trans h₂.1.symm)
  have hs := hp.2.2.2.2.2.1
  have hfilt : (fun p : Val => !decide (stack e₁ p) && !decide (code e₁ p)) =
      (fun p : Val => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    funext p
    simp only [stack, stackLow, code, hp.1, hp.2.1, hs, hp.2.2.2.1]
    rfl
  refine ⟨?_, ?_, ?_, rfl, congrArg List.length ht⟩
  · simp only [project, dataBytes]
    rw [h₁.2.access, h₂.2.access, hplan, hfilt]
  · simp only [project, dataBytes]
    rw [h₁.2.access, h₂.2.access, hplan, hfilt]
  · simp only [project]
    rw [callsFromRun hw₁, callsFromRun hw₂, h₁.1, h₂.1, hplan]
    exact declaredLabels (hplan ▸ completeDeclared ha₁) (completeDeclared ha₂)

def controlExecution (e : Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ trace : Trace, Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧
    closes 0 trace = true ∧ pcs = trace.map Prod.fst

theorem controlTrace {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args} {f₁ f₂ : Cpu} {pcs₁ pcs₂ : List Val}
    (he₁ : Entry m₁ a) (he₂ : Entry m₂ a) (ha₁ : Admit e₁ m₁ a) (ha₂ : Admit e₂ m₂ a)
    (hp : SamePublic e₁ e₂) (hd : SamePublicBytes m₁ m₂ a)
    (h₁ : controlExecution e₁ f₁ pcs₁) (h₂ : controlExecution e₂ f₂ pcs₂) : pcs₁ = pcs₂ := by
  obtain ⟨t₁, hr₁, hc₁, rfl⟩ := h₁
  obtain ⟨t₂, hr₂, hc₂, rfl⟩ := h₂
  rw [(followsRun he₁ ha₁ hr₁ hc₁).1, (followsRun he₂ ha₂ hr₂ hc₂).1, plansPublic he₁ hp hd]


end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete
