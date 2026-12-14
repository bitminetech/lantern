import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Linked

/-! Read control, addresses and call targets directly from the retiring Sail state. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 14000

def unchangedLP64D : List Reg := [3#5, 4#5, 8#5, 27#5]

def StableRegs (s t : CPU) : Prop := ∀ r ∈ unchangedLP64D, t.reg r = s.reg r

theorem StableRegs.trans {s t u : CPU} (h₁ : StableRegs s t) (h₂ : StableRegs t u) : StableRegs s u :=
  fun r h => (h₂ r h).trans (h₁ r h)

theorem stableNot {r d : Reg} (hr : r ∈ unchangedLP64D) (hd : d ∉ unchangedLP64D) : r ≠ d :=
  fun h => hd (h ▸ hr)

theorem stableNat {r : Reg} (h : r ∈ unchangedLP64D) :
    ∃ n ∈ lp64dPreservedRegs, BitVec.ofNat 5 n = r := by
  simp only [unchangedLP64D, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨27, by decide, rfl⟩

theorem cpuPut_stable (s : CPU) (n : Nat) (d : Reg) (v : Addr) (hd : d ∉ unchangedLP64D) :
    StableRegs s (cpuPut (cpuAdvance s n) d v) := by
  intro r hr
  rw [cpuPut_reg, ite_eq_right (stableNot hr (by decide)), ite_eq_right (stableNot hr hd), cpuAdvance_reg]

def instructionAccesses (r : Reg → Addr) : instruction → List DataAccess
  | .Make_instruction_C (.C_LDSP (off, _)) => [⟨false, r 2#5 + (off +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SDSP (off, _)) => [⟨true, r 2#5 + (off +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SD (off, .Cregidx base, _)) =>
      [⟨true, r (base.zeroExtend 5 + 8#5) + (off +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_L (.LOAD (off, .Regidx base, _, _, n)) =>
      [⟨false, r base + off.signExtend 64, n⟩]
  | .Make_instruction_S (.STORE (off, _, .Regidx base, n)) =>
      [⟨true, r base + off.signExtend 64, n⟩]
  | _ => []

def instructionCall (r : Reg → Addr) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo, .Regidx x, .Regidx rd)) =>
      if rd = 1#5 then some (Sail.BitVec.update (r x + lo.signExtend 64) 0 0#1) else none
  | _ => none

def observe (m : SailMachine) (i : instruction) : Event :=
  let r := fun k => (readGpr m k).getD 0#64
  ⟨(m.regs.get? .PC).getD 0#64, r 2#5, instructionAccesses r i, instructionCall r i⟩

def cpuObservation (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, instructionAccesses s.reg i, instructionCall s.reg i⟩

theorem observe_eq {m : SailMachine} {s : CPU} (h : RegistersAgree m s) (i : instruction) :
    observe m i = cpuObservation s i := by
  have hr : (fun k => (readGpr m k).getD 0#64) = s.reg :=
    funext fun r => congrArg (fun x : Option Addr => x.getD 0#64) (h.gprs r)
  unfold observe cpuObservation
  rw [hr, h.pc]
  rfl

def row (base sp : Addr) (off : Nat) (accesses : List DataAccess := []) (target : Option Addr := none) : Event :=
  ⟨base+addr off, sp, accesses, target⟩

def stackRow (base : Addr) (frame off k : Nat) (w : Bool) : Event :=
  row base (addr frame) off [⟨w, addr (frame+k), 8⟩]

inductive Observed : SailMachine → SailMachine → List Event → Prop
  | done (s) : Observed s s []
  | next {s t u i ev} (h : stepScalar.run s = .ok (some i) t) (system : SystemRegistersAgree s t) (hs : Observed t u ev) :
      Observed s u (observe s i :: ev)

theorem Observed.nextAt {m t u s i ev row} (step : stepScalar.run m = .ok (some i) t)
    (system : SystemRegistersAgree m t) (view : RegistersAgree m s) (entry : cpuObservation s i = row)
    (tail : Observed t u ev) : Observed m u (row :: ev) := by
  rw [← entry, ← observe_eq view]
  exact .next step system tail

theorem Observed.append {a b c xs ys} (h : Observed a b xs) (t : Observed b c ys) :
    Observed a c (xs++ys) := by
  induction h with
  | done => exact t
  | next hs sy _ ih => exact .next hs sy (ih t)

def wrapperPC (base : Addr) (ev : Event) : Prop := base.toNat ≤ ev.pc.toNat

theorem wrapperRow {base : Addr} {off n : Nat} (win : RAMWindow base n) (hf : off < n)
    (sp : Addr) (ac : List DataAccess) (target : Option Addr) :
    wrapperPC base (row base sp off ac target) := by
  have hfit := win.2
  unfold wrapperPC row
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat+off < 2^64)]
  omega

theorem leafRow {base : Addr} {off n : Nat} (win : RAMWindow base n) (hf : off < 52) :
    (leafBase base + addr off).toNat < base.toNat := by
  have h₀ := win.1
  have h₁ := win.2
  have hh : (leafBase base).toNat = base.toNat-64 :=
    BitVec.toNat_sub_of_le (show (64#64 : Addr) ≤ base from BitVec.le_def.mpr (by change 64 ≤ base.toNat; omega))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64), hh,
    Nat.mod_eq_of_lt (by omega : base.toNat-64+off < 2^64)]
  omega

def observedPC (m : SailMachine) : Addr := (m.regs.get? .PC).getD 0#64

def leafObservation (m : SailMachine) (i : instruction) : Event :=
  let r := fun k => (readGpr m k).getD 0#64
  let s : CPU := ⟨observedPC m, r, fun _ => 0#8⟩
  ⟨observedPC m, r 2#5, lantern_all_zero.accesses s i, none⟩

theorem leafObservation_eq {m : SailMachine} {s : CPU} (h : RegistersAgree m s) (i : instruction) :
    leafObservation m i = ⟨s.pc, s.reg 2#5, lantern_all_zero.accesses s i, none⟩ := by
  let q : CPU := ⟨observedPC m, fun k => (readGpr m k).getD 0#64, fun _ => 0#8⟩
  have hR (r : Reg) : (readGpr m r).getD 0#64 = s.reg r := by rw [h.gprs]; rfl
  have hPC : observedPC m = s.pc := by unfold observedPC; rw [h.pc]; rfl
  have hs (r : Reg) : q.reg r = s.reg r := by
    by_cases hz : r = 0#5
    · subst r; rfl
    · change (if r = 0 then 0 else (readGpr m r).getD 0#64) = _
      rw [ite_eq_right (show r ≠ (0 : Reg) from hz), hR]
  have ha : lantern_all_zero.accesses q i = lantern_all_zero.accesses s i := by
    unfold lantern_all_zero.accesses
    split <;> simp only [hs]
  change (⟨observedPC m, (readGpr m 2#5).getD 0#64, lantern_all_zero.accesses q i, none⟩ : Event) = _
  rw [hPC, hR, ha]

def observeLinked (base : Addr) (m : SailMachine) (i : instruction) : Event :=
  if base.toNat ≤ (observedPC m).toNat then observe m i else leafObservation m i

inductive ViewRun (base : Addr) : SailMachine → SailMachine → List Event → Prop
  | done (s) : ViewRun base s s []
  | next {s t u i ev} (h : stepScalar.run s = .ok (some i) t) (hs : ViewRun base t u ev) :
      ViewRun base s u (observeLinked base s i :: ev)

theorem ViewRun.append {base a b c xs ys} (h : ViewRun base a b xs) (t : ViewRun base b c ys) :
    ViewRun base a c (xs++ys) := by
  induction h with
  | done => exact t
  | next hs _ ih => exact .next hs (ih t)

theorem Observed.viewRun {base s t ev} (h : Observed s t ev)
    (hw : ∀ x ∈ ev, wrapperPC base x) : ViewRun base s t ev := by
  induction h with
  | done => exact .done _
  | @next s t u i ev hst _ ht ih =>
    have hb := hw (observe s i) (List.mem_cons_self ..)
    have hh : observeLinked base s i = observe s i := by
      have hc : base.toNat ≤ (observedPC s).toNat := hb
      simp only [observeLinked, hc, ite_true]
    rw [← hh]
    exact .next hst (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))

theorem leafViewRun {base m f s t ev} (h : lantern_all_zero.SailWalk ramWindowPred m s f t ev)
    (ha : RegistersAgree m s) (pc : ∀ e ∈ ev, ¬wrapperPC base e) : ViewRun base m f ev := by
  induction h with
  | @last m u s t i hi hn he hh =>
    have hp := pc (⟨s.pc, s.reg 2#5, lantern_all_zero.accesses s i, none⟩ : Event) (List.mem_cons_self ..)
    have hc : observeLinked base m i = ⟨s.pc, s.reg 2#5, lantern_all_zero.accesses s i, none⟩ := by
      have hpc : observedPC m = s.pc := by rw [observedPC, ha.pc]; rfl
      have hn : ¬base.toNat ≤ (observedPC m).toNat := by
        rw [hpc]
        exact hp
      rw [observeLinked, ite_eq_right hn, leafObservation_eq ha]
    rw [← hc]
    exact .next hn (.done _)
  | @step m u v s t f i ev hi hn he hh walk ih =>
    have hp := pc _ (List.mem_cons_self ..)
    have hc : observeLinked base m i = ⟨s.pc, s.reg 2#5, lantern_all_zero.accesses s i, none⟩ := by
      have hpc : observedPC m = s.pc := by rw [observedPC, ha.pc]; rfl
      have hn : ¬base.toNat ≤ (observedPC m).toNat := by
        rw [hpc]
        exact hp
      rw [observeLinked, ite_eq_right hn, leafObservation_eq ha]
    rw [← hc]
    exact .next hn (ih hh.regs (fun e he => pc e (List.mem_cons_of_mem _ he)))

inductive RunEvents (base : Addr) : SailMachine → SailMachine → List Event → Prop
  | direct {s t es} : Observed s t es → (∀ x ∈ es, wrapperPC base x) → RunEvents base s t es
  | leaf {m s f t es} : lantern_all_zero.SailWalk ramWindowPred m s f t es → RegistersAgree m s →
      (∀ x ∈ es, ¬wrapperPC base x) → SystemRegistersAgree m f → RunEvents base m f es
  | append {s t u xs ys} : RunEvents base s t xs → RunEvents base t u ys → RunEvents base s u (xs++ys)

theorem RunEvents.viewRun {base s t ev} (h : RunEvents base s t ev) : ViewRun base s t ev := by
  induction h with
  | direct h hp => exact h.viewRun hp
  | leaf h hs hp _ => exact leafViewRun h hs hp
  | append _ _ a b => exact a.append b

theorem Observed.system {s t ev} (h : Observed s t ev) : SystemRegistersAgree s t := by
  induction h with
  | done => exact fun _ _ => rfl
  | next _ hs _ ih => exact hs.trans ih

theorem RunEvents.system {base s t ev} (h : RunEvents base s t ev) : SystemRegistersAgree s t := by
  induction h with
  | direct h _ => exact h.system
  | leaf _ _ _ h => exact h
  | append _ _ a b => exact a.trans b

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
