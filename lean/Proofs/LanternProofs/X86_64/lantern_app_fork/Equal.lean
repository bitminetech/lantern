import LanternProofs.X86_64.lantern_app_fork.Execution

namespace Lantern.Proofs.X86_64.lantern_app_fork

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_app_fork
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

private theorem loopTrace_length (m : Memory) (a : Args) (e : Env) :
    ∀ k, (loopTrace m a e k).length ≤ 6 * k + 6
  | 0 => by simp [loopTrace, epilogueTrace]
  | k+1 => by
    simp only [loopTrace]
    split
    · simp [epilogueTrace]; omega
    · have h := loopTrace_length m a e k
      simp only [List.cons_append, List.nil_append, List.length_cons]
      omega

theorem runTrace_length (m : Memory) (a : Args) (e : Env) :
    (runTrace m a e).length ≤ stepBound m a := by
  have h := loopTrace_length m a e 7
  simp only [runTrace, stepBound, List.cons_append, List.nil_append, List.length_cons]
  omega

def allowed (p : Preset) : List Instr :=
  [i0, iShift p, i3 7, i8, i11, i13, i17, i19, i23, i29, i32, i34, i36]

private theorem loopTrace_allowed (m : Memory) (a : Args) (e : Env) :
    ∀ k x, x ∈ loopTrace m a e k → x.2 ∈ allowed a.preset
  | 0, x, hx => by
    simp [loopTrace, epilogueTrace] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allowed]
  | k+1, x, hx => by
    simp only [loopTrace] at hx
    split at hx
    · simp [epilogueTrace] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allowed]
    · simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first | exact loopTrace_allowed m a e k x h | simp [allowed]

private theorem runTrace_allowed (m : Memory) (a : Args) (e : Env) :
    ∀ x ∈ runTrace m a e, x.2 ∈ allowed a.preset := by
  intro x hx
  simp [runTrace] at hx
  rcases hx with rfl | rfl | rfl | h
  all_goals first | exact loopTrace_allowed m a e 7 x h | simp [allowed]

@[simp] private theorem fpSetRip (s : Cpu) (v : Val) :
    floatingState (s.setRip v) = floatingState s := rfl

@[simp] private theorem fpSetRipChecked (s : Cpu) (v : Val) :
    floatingState (s.setRipChecked v) = floatingState s := by
  unfold Cpu.setRipChecked Cpu.halt
  split <;> first | rfl | (split <;> rfl)

@[simp] private theorem fpSetReg (s : Cpu) (z : Size) (r : GPR) (v : Val) :
    floatingState (s.setReg z r v) = floatingState s := rfl

@[simp] private theorem fpSetFlags (s : Cpu) (f : Flags) :
    floatingState (s.setFlags f) = floatingState s := rfl

@[simp] private theorem fpUndef (s : Cpu) : floatingState s.undefBit.2 = floatingState s := by
  unfold Cpu.undefBit
  split <;> rfl

@[simp] private theorem fpHalt (s : Cpu) (err : MsErr) : floatingState (s.halt err) = floatingState s := by
  unfold Cpu.halt; split <;> rfl

@[simp] private theorem fpIte (cond : Prop) [Decidable cond] (s t : Cpu) :
    floatingState (if cond then s else t) = (if cond then floatingState s else floatingState t) := by
  split <;> rfl

@[simp] private theorem fpWriteRip (s : Cpu) (v : Val) :
    floatingState { s with rip := v } = floatingState s := rfl

private theorem stepFloating (p : Preset) (s : Cpu) (i : Instr) (hlive : s.ms = none)
    (hi : i ∈ allowed p) : floatingState (X86.step i s) = floatingState s := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [iShift, i0, i3, i8, i11, i13, i17, i19, i23, i29, i32, i34, i36, shift,
      X86.step, hstop, Bool.false_eq_true, ↓reduceIte, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
    first | rfl | simp
  by_cases hc : canonical (s.readMem .q (s.regs.get .rsp)) = true
  · erw [ite_eq_left hc]; rfl
  · erw [ite_eq_right hc]; exact fpHalt ..

theorem traceFloating (p : Preset) {fetch : Cpu → Option Instr} (s f : Cpu) (tr : List (Val × Instr))
    (h : Run fetch s tr f) (hs : ∀ x ∈ tr, x.2 ∈ allowed p) :
    floatingState f = floatingState s := by
  induction h with
  | nil => rfl
  | @step q i tr' f' hl _ _ ih =>
    exact (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))).trans
      (stepFloating p q i hl (hs _ (List.mem_cons_self ..)))

attribute [local irreducible] runTrace

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, hrun, hcls, hrax, hret, hhold, hunch, hr, hw, hc, hs, _, _⟩ :=
    execExact e m a hent hadm
  have hfit_e : Fits a.slot 8 := hent.slotFits
  have hfit_c : Fits a.schedule scheduleBytes := hent.scheduleFits
  have hfit_o : Fits a.out 8 := hent.outFits
  have hex : ∃ f run, machine.exec e f run := by
    refine ⟨f, Contract.project e f (runTrace m a e), runTrace m a e, hrun, hcls, rfl⟩
  refine ⟨hex, ?_⟩
  rintro f' run ⟨tr', hrun', hcls', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcls hrun' hcls'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hret, traceFloating a.preset e.cpu f (runTrace m a e) hrun (runTrace_allowed m a e)⟩
  · exact hhold
  · intro p hp
    have hp' : p ∈ dataBytes e true (observe e.cpu ((runTrace m a e).map Prod.snd)) := by
      simpa [Contract.project] using hp
    rw [hw] at hp'
    unfold filtAddr at hp'
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp'.1 with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_add hfit_o hj)
  · intro p hp
    have hp' : p ∈ dataBytes e false (observe e.cpu ((runTrace m a e).map Prod.snd)) := by
      simpa [Contract.project] using hp
    rw [hr, List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · unfold filtAddr at hp'
      simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp'.1 with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_of_add hfit_e hj))
    · exact Or.inl (loopReads_readable m a e hfit_c 7 (by decide) p hp')
  · intro p hnw _ _
    change f.mem.read p = m p
    exact hunch p hnw
  · intro _ p hs'; exact False.elim hs'
  · intro hnz; exfalso; apply hnz; exact hrax
  · intro c hcm
    have hcm' : c ∈ calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) := by
      simpa [Contract.project] using hcm
    rw [hc] at hcm'; cases hcm'
  · change stackUse e (observe e.cpu ((runTrace m a e).map Prod.snd)) ≤ 8
    rw [hs]; exact Nat.le_refl _
  · have hb := runTrace_length m a e
    simpa only [Contract.project] using hb
  · rfl

attribute [local semireducible] runTrace

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory}
    (hagree : ∀ p, Within off 8 p → m₁ p = m₂ p) (hfit : Fits off 8) :
    u64At m₁ off = u64At m₂ off := by
  have hle : ∀ (w a : Nat), a + w ≤ off + 8 → off ≤ a → readLE m₁ a w = readLE m₂ a w := by
    intro w
    induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro a hhi hlo
      unfold readLE byteAt
      have hp : m₁ (addr a) = m₂ (addr a) := by
        apply hagree
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        omega
      rw [hp, ih (a + 1) (by omega) (by omega)]
  exact hle 8 off (by omega) (Nat.le_refl _)

private theorem filtAddr_eq_of_samePublic (e₁ e₂ : Contract.Env) (acc : DataAccess)
    (hstk : ∀ p, stack e₁ p ↔ stack e₂ p)
    (hcode : ∀ p, code e₁ p ↔ code e₂ p) :
    filtAddr e₁ acc = filtAddr e₂ acc := by
  unfold filtAddr
  refine congrArg (fun fn => (DataAccess.addresses acc).filter fn) (funext fun p => ?_)
  have hs : decide (stack e₁ p) = decide (stack e₂ p) := decide_eq_decide.mpr (hstk p)
  have hc : decide (code e₁ p) = decide (code e₂ p) := decide_eq_decide.mpr (hcode p)
  rw [hs, hc]

private theorem loopReads_eq_of_eq (m₁ m₂ : Memory) (a : Args) (e₁ e₂ : Env)
    (heq_ep : slotEpoch m₁ a = slotEpoch m₂ a)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j))
    (hfilt : ∀ acc : DataAccess, filtAddr e₁ acc = filtAddr e₂ acc) :
    ∀ k, k ≤ 7 → loopReads m₁ a e₁ k = loopReads m₂ a e₂ k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [loopReads, heq_ep, heq_cfg (k + 1) hk, hfilt]
    split
    · rfl
    · rw [loopReads_eq_of_eq m₁ m₂ a e₁ e₂ heq_ep heq_cfg hfilt k (by omega)]

private theorem loopTrace_eq_of_eq (m₁ m₂ : Memory) (a : Args) (e₁ e₂ : Env)
    (hbase : e₁.base = e₂.base) (heq_ep : slotEpoch m₁ a = slotEpoch m₂ a)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j)) :
    ∀ k, k ≤ 7 → loopTrace m₁ a e₁ k = loopTrace m₂ a e₂ k
  | 0, _ => by simp only [loopTrace, epilogueTrace, hbase]
  | k + 1, hk => by
    simp only [loopTrace, epilogueTrace, hbase, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · rw [loopTrace_eq_of_eq m₁ m₂ a e₁ e₂ hbase heq_ep heq_cfg k (by omega)]

private theorem publicWords {m₁ m₂ : Memory} {a : Args} (hent₁ : Entry m₁ a)
    (hmemeq : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    slotEpoch m₁ a = slotEpoch m₂ a ∧
      ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j) := by
  have heq_ep : slotEpoch m₁ a = slotEpoch m₂ a :=
    congrArg (epoch a.preset) (u64At_eq_of_readable (fun p hp => hmemeq p (Or.inl hp) False.elim) hent₁.slotFits)
  have heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j) := by
    intro j hj
    have hfit_c : Fits a.schedule scheduleBytes := hent₁.scheduleFits
    have hj7 : 16 * j + 8 ≤ 120 := by omega
    have hfit_j : Fits (a.schedule + 16 * j) 8 := by
      unfold Fits at hfit_c ⊢; unfold scheduleBytes at hfit_c; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hmemeq p
      · right
        unfold Within at hp ⊢
        unfold scheduleBytes
        omega
      · exact False.elim) hfit_j
  exact ⟨heq_ep, heq_cfg⟩

private theorem publicTrace_aux (e₁ e₂ : Contract.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (f₁ f₂ : Cpu) (r₁ r₂ : Contract.Run)
    (hent₁ : spec.entry m₁ a) (hent₂ : spec.entry m₂ a)
    (hadm₁ : machine.admissible e₁ m₁ a) (hadm₂ : machine.admissible e₂ m₂ a)
    (hpub : SamePublic e₁ e₂)
    (hmemeq : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex₁ : Exec e₁ f₁ r₁) (hex₂ : Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hex₁ with ⟨tr₁, hr₁, hc₁, rfl⟩
  rcases hex₂ with ⟨tr₂, hr₂, hc₂, rfl⟩
  obtain ⟨g₁, hrg₁, hcg₁, _, _, _, _, hobs_r₁, hobs_w₁, hobs_c₁, _, _, _⟩ :=
    execExact e₁ m₁ a hent₁ hadm₁
  obtain ⟨g₂, hrg₂, hcg₂, _, _, _, _, hobs_r₂, hobs_w₂, hobs_c₂, _, _, _⟩ :=
    execExact e₂ m₂ a hent₂ hadm₂
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hrg₁ hcg₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hrg₂ hcg₂

  obtain ⟨heq_ep, heq_cfg⟩ := publicWords hent₁ hmemeq

  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    unfold stack stackLow
    rw [hpub.2.2.2.2.2.1, hpub.2.2.2.1]
  have hcode_eq : ∀ p, code e₁ p ↔ code e₂ p := fun p => by
    unfold code
    rw [hpub.1, hpub.2.1]
  have hfilt_eq : ∀ acc : DataAccess, filtAddr e₁ acc = filtAddr e₂ acc := fun acc =>
    filtAddr_eq_of_samePublic e₁ e₂ acc hstk_eq hcode_eq

  have hloopReads_eq := loopReads_eq_of_eq m₁ m₂ a e₁ e₂ heq_ep heq_cfg hfilt_eq
  have hloopTrace_eq := loopTrace_eq_of_eq m₁ m₂ a e₁ e₂ hpub.1 heq_ep heq_cfg

  dsimp only [Contract.project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs_r₁, hobs_r₂, hfilt_eq, hloopReads_eq 7 (by decide)]
  · rw [hobs_w₁, hobs_w₂, hfilt_eq]
  · rw [hobs_c₁, hobs_c₂]
  · unfold runTrace
    rw [hpub.1, hloopTrace_eq 7 (by decide)]

theorem publicTrace : spec.PublicTrace machine := publicTrace_aux

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace : ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm ex₁ ex₂
  obtain ⟨_, hr₁, hc₁, _⟩ := execExact e₁ m₁ a he₁ ha₁
  obtain ⟨_, hr₂, hc₂, _⟩ := execExact e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, rt₁, ct₁, rfl⟩ := ex₁
  obtain ⟨t₂, rt₂, ct₂, rfl⟩ := ex₂
  obtain ⟨ep, cfg⟩ := publicWords he₁ hm
  rw [(closes_unique rt₁ ct₁ hr₁ hc₁).1, (closes_unique rt₂ ct₂ hr₂ hc₂).1]
  unfold runTrace
  rw [hpub.1, loopTrace_eq_of_eq m₁ m₂ a e₁ e₂ hpub.1 ep cfg 7 (by decide)]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x30000, 0x40000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.slot)).set .rsi (addr a.schedule)).set .rdx (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt .mainnet) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have him : Match e .mainnet :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a,
    ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits scheduleBytes; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart scheduleBytes; dsimp [a]; omega⟩,
    ⟨him, ?_⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, AppFork.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, AppFork.argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 39; bv_omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [a, scheduleBytes] at h1 h2 <;> omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 39
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_app_fork

namespace Lantern.X86_64.lantern_app_fork

abbrev machine : Lantern.Contract.Machine Lantern.Reference.AppFork.Args :=
  Lantern.Proofs.X86_64.lantern_app_fork.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.AppFork.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_app_fork.stepBound

theorem equal :
    Lantern.Reference.AppFork.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_app_fork.equal

theorem publicTrace :
    Lantern.Reference.AppFork.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_app_fork.publicTrace

abbrev controlExecution := Lantern.Proofs.X86_64.lantern_app_fork.controlExecution

theorem controlTrace : Lantern.Reference.AppFork.ControlTrace machine controlExecution :=
  Lantern.Proofs.X86_64.lantern_app_fork.controlTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.AppFork.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_app_fork.nonVacuity

end Lantern.X86_64.lantern_app_fork
