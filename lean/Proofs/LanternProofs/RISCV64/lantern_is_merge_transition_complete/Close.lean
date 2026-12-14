import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Scope

/-! The calibrated observer walks until the real compressed outer return. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def returnSite (base : Addr) (p : Preset) : Addr := base+addr (atMain p 0xbe)

inductive CloseRun (base stop : Addr) : SailMachine → SailMachine → List Event → Prop
  | last {s t i} : stepScalar.run s = .ok (some i) t → observedPC s = stop →
      CloseRun base stop s t [observeLinked base s i]
  | next {s t u i ev} : stepScalar.run s = .ok (some i) t → observedPC s ≠ stop →
      CloseRun base stop t u ev → CloseRun base stop s u (observeLinked base s i :: ev)

theorem observeLinked_pc (base : Addr) (m : SailMachine) (i : instruction) :
    (observeLinked base m i).pc = observedPC m := by
  unfold observeLinked
  split <;> rfl

theorem CloseRun.unique {base stop s f g xs ys} (h : CloseRun base stop s f xs)
    (k : CloseRun base stop s g ys) : f = g ∧ xs = ys := by
  induction h generalizing g ys with
  | last hs hp =>
    cases k with
    | last ht _ =>
      rw [hs] at ht
      cases ht
      exact ⟨rfl, rfl⟩
    | next ht hn _ => exact (hn hp).elim
  | next hs hp _ ih =>
    cases k with
    | last ht hn => exact (hp hn).elim
    | next ht hn hk =>
      rw [hs] at ht
      cases ht
      obtain ⟨rfl, rfl⟩ := ih hk
      exact ⟨rfl, rfl⟩

theorem CloseRun.ofView {base stop s f xs last} (h : ViewRun base s f (xs++[last]))
    (hp : last.pc = stop) (hw : ∀ x ∈ xs, x.pc ≠ stop) : CloseRun base stop s f (xs++[last]) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append] at h ⊢
    cases h with
    | next hs ht =>
      cases ht
      exact .last hs ((observeLinked_pc _ _ _).symm.trans hp)
  | cons x xs ih =>
    simp only [List.cons_append] at h ⊢
    cases h with
    | next hs ht =>
      have hn := hw _ (List.mem_cons_self ..)
      have hn' : observedPC s ≠ stop := by simpa only [observeLinked_pc] using hn
      exact .next hs hn' (ih ht (fun y hy => hw y (List.mem_cons_of_mem _ hy)))

def BeforeReturn (base : Addr) (p : Preset) (es : List Event) : Prop :=
  ∀ ev ∈ es, ev.pc.toNat < (returnSite base p).toNat

theorem BeforeReturn.append {base p xs ys} (h₁ : BeforeReturn base p xs) (h₂ : BeforeReturn base p ys) :
    BeforeReturn base p (xs++ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

theorem BeforeReturn.nil (base p) : BeforeReturn base p [] := fun _ h => nomatch h

theorem returnSiteFits (p : Preset) : atMain p 0xbe < (linkedBytes p).size := by cases p <;> decide

theorem natPC {base : Addr} {n off : Nat} (win : RAMWindow base n) (h : off < n) :
    (base+addr off).toNat = base.toNat+off := by
  have hl := win.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat+off < 2^64)]

theorem beforeRow {base p sp off ac target} (win : RAMWindow base ((linkedBytes p).size+2))
    (hp : off < atMain p 0xbe) : BeforeReturn base p [row base sp off ac target] := by
  intro x hx
  have h := List.mem_singleton.mp hx
  subst x
  have ht := returnSiteFits p
  change (base+addr off).toNat < (base+addr (atMain p 0xbe)).toNat
  rw [natPC win (by omega : off < _), natPC win (by omega : atMain p 0xbe < _)]
  omega

theorem scanBefore {base m a frame} (win : RAMWindow base ((linkedBytes a.preset).size+2)) (sc : Scan) :
    BeforeReturn base a.preset (scanEvents base m a frame sc) := by
  have hs : BeforeReturn base a.preset (stagingEvents base (addr frame) a.preset sc) := by
    unfold stagingEvents
    exact (beforeRow win (by cases a.preset <;> cases sc <;> decide)).append
      ((beforeRow win (by cases a.preset <;> cases sc <;> decide)).append
      ((beforeRow win (by cases a.preset <;> cases sc <;> decide)).append
      ((beforeRow win (by cases a.preset <;> cases sc <;> decide)).append
        (beforeRow win (by cases a.preset <;> cases sc <;> decide)))))
  have hcall : BeforeReturn base a.preset (callEvents base (addr frame) (linkAt a.preset sc)) :=
    (beforeRow win (by cases a.preset <;> cases sc <;> decide)).append
      (beforeRow win (by cases a.preset <;> cases sc <;> decide))
  have hleaf : BeforeReturn base a.preset
      (lantern_all_zero.events (eventEnv base frame) (callArgs m a sc frame) sc.length) := by
    intro ev hev
    obtain ⟨off, h, hp⟩ := lantern_all_zero.eventOffsets _ _ _ _ hev
    change ev.pc = leafBase base+addr off at hp
    rw [hp]
    have hb := leafRow win h
    have hret := returnSiteFits a.preset
    unfold returnSite
    rw [natPC win (by omega : atMain a.preset 0xbe < _)]
    omega
  exact ((hs.append hcall).append hleaf).append (beforeRow win (by cases a.preset <;> cases sc <;> decide))

theorem gateBefore {base frame p} (win : RAMWindow base ((linkedBytes p).size+2)) (g : Gate) :
    BeforeReturn base p (gateEvents base frame p g) :=
  beforeRow win (by cases p <;> cases g <;> decide)

open Classical in
theorem coreBefore {base m a frame} (win : RAMWindow base ((linkedBytes a.preset).size+2)) :
    BeforeReturn base a.preset (coreEvents base m a frame) := by
  have hlast : BeforeReturn base a.preset (lastScanEvents base m a frame) := by
    unfold lastScanEvents
    apply ((scanBefore win .feeAndHash).append (gateBefore win .shared)).append
    split
    · exact scanBefore win .transactions
    · exact BeforeReturn.nil _ _
  have hextra : BeforeReturn base a.preset (extraEvents base m a frame) :=
    (beforeRow win (by cases a.preset <;> decide)).append ((beforeRow win (by cases a.preset <;> decide)).append
      (beforeRow win (by cases a.preset <;> decide)))
  unfold coreEvents
  apply ((scanBefore win .packed).append (gateBefore win .packed)).append
  split
  · apply ((scanBefore win .words).append (gateBefore win .words)).append
    split
    · apply hextra.append
      split
      · exact hlast
      · exact gateBefore win .shared
    · exact gateBefore win .shared
  · exact gateBefore win .shared

theorem entryBefore {base a frame} (win : RAMWindow base ((linkedBytes a.preset).size+2)) :
    BeforeReturn base a.preset (entryEvents base a frame) := by
  have hsave (n : Nat) (hn : n ≤ 12) : BeforeReturn base a.preset (saveEvents base frame n hn) := by
    induction n with
    | zero => exact BeforeReturn.nil _ _
    | succ k ih =>
      apply (ih (by omega)).append
      exact beforeRow (off := 2+2*k) win (by cases a.preset <;> simp [atMain] <;> omega)
  have hhead : BeforeReturn base a.preset (headerEvents base a frame) :=
    (beforeRow win (by cases a.preset <;> decide)).append ((beforeRow win (by cases a.preset <;> decide)).append
      ((beforeRow win (by cases a.preset <;> decide)).append ((beforeRow win (by cases a.preset <;> decide)).append
        (beforeRow win (by cases a.preset <;> decide)))))
  exact (((beforeRow win (by cases a.preset <;> decide)).append (hsave 12 (by decide))).append
      (beforeRow win (by cases a.preset <;> decide))).append hhead

theorem finishBefore {base a frame} (win : RAMWindow base ((linkedBytes a.preset).size+2)) :
    BeforeReturn base a.preset (finishEvents base a frame) :=
  (beforeRow win (by cases a.preset <;> decide)).append ((beforeRow win (by cases a.preset <;> decide)).append
    ((beforeRow win (by cases a.preset <;> decide)).append (beforeRow win (by cases a.preset <;> decide))))

theorem restoreBefore {base p frame} (win : RAMWindow base ((linkedBytes p).size+2)) (n : Nat) (hn : n ≤ 11) :
    BeforeReturn base p (restoreEvents base frame p n) := by
  induction n with
  | zero => exact BeforeReturn.nil _ _
  | succ k ih =>
    apply (ih (by omega)).append
    exact beforeRow (off := atMain p 0xa6+2*k) win (by cases p <;> simp [atMain] <;> omega)

theorem closeObserved {base m a frame sm s u f} (ha : Active base a.preset sm s)
    (h : Completed base m a frame sm s u f) :
    CloseRun base (returnSite base a.preset) sm u (executionEvents base m a frame) := by
  let es := ((entryEvents base a frame ++ coreEvents base m a frame) ++ finishEvents base a frame) ++
    restoreEvents base frame a.preset 11
  let ret := row base (addr (frame+128)) (atMain a.preset 0xbe)
  let prev := row base (addr frame) (atMain a.preset 0xbc)
  have hpre : BeforeReturn base a.preset (es ++ [prev]) :=
    ((((entryBefore ha.window).append (coreBefore ha.window)).append (finishBefore ha.window)).append
      (restoreBefore ha.window 11 (by decide))).append (beforeRow ha.window (by cases a.preset <;> decide))
  have hh : executionEvents base m a frame = (es ++ [prev]) ++ [ret] := by
    simp [executionEvents, es, ret, prev, returnEvents, List.append_assoc]
  have run := h.observed.viewRun
  rw [hh] at run ⊢
  apply CloseRun.ofView run rfl
  intro x hx
  exact fun he => Nat.ne_of_lt (hpre x hx) (congrArg BitVec.toNat he)

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
