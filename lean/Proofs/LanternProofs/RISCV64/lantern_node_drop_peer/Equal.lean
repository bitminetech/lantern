import LanternProofs.RISCV64.lantern_node_drop_peer.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_drop_peer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDropPeer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

set_option linter.unusedSimpArgs false



private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr a.count,8⟩,
   ⟨false,addr a.index,8⟩,
   ⟨true,addr a.count,8⟩,
   ⟨false,addr (src a 0),8⟩,
   ⟨true,addr (cell a 1),8⟩,
   ⟨false,addr (src a 1),8⟩,
   ⟨true,addr (cell a 2),8⟩,
   ⟨false,addr (src a 2),8⟩,
   ⟨true,addr (cell a 3),8⟩,
   ⟨false,addr (src a 3),8⟩,
   ⟨true,addr (cell a 4),8⟩,
   ⟨false,addr (src a 4),8⟩,
   ⟨true,addr (cell a 5),8⟩,
   ⟨false,addr (src a 5),8⟩,
   ⟨true,addr (cell a 6),8⟩,
   ⟨false,addr (src a 6),8⟩,
   ⟨true,addr (cell a 7),8⟩,
   ⟨false,addr (src a 7),8⟩,
   ⟨true,addr (cell a 8),8⟩,
   ⟨false,addr (src a 8),8⟩,
   ⟨true,addr (cell a 9),8⟩,
   ⟨false,addr (src a 9),8⟩,
   ⟨true,addr (cell a 10),8⟩,
   ⟨false,addr (src a 10),8⟩,
   ⟨true,addr (cell a 11),8⟩,
   ⟨false,addr (src a 11),8⟩,
   ⟨true,addr (cell a 12),8⟩,
   ⟨false,addr (src a 12),8⟩,
   ⟨true,addr (cell a 13),8⟩,
   ⟨false,addr (src a 13),8⟩,
   ⟨true,addr (cell a 14),8⟩,
   ⟨false,addr (src a 14),8⟩,
   ⟨true,addr (cell a 15),8⟩,
   ⟨false,addr (src a 15),8⟩,
   ⟨true,addr (cell a 16),8⟩,
   ⟨false,addr (src a 16),8⟩,
   ⟨true,addr (cell a 17),8⟩,
   ⟨false,addr (src a 17),8⟩,
   ⟨true,addr (cell a 18),8⟩,
   ⟨false,addr (src a 18),8⟩,
   ⟨true,addr (cell a 19),8⟩,
   ⟨false,addr (src a 19),8⟩,
   ⟨true,addr (cell a 20),8⟩,
   ⟨false,addr (src a 20),8⟩,
   ⟨true,addr (cell a 21),8⟩,
   ⟨false,addr (src a 21),8⟩,
   ⟨true,addr (cell a 22),8⟩,
   ⟨false,addr (src a 22),8⟩,
   ⟨true,addr (cell a 23),8⟩,
   ⟨false,addr (src a 23),8⟩,
   ⟨true,addr (cell a 24),8⟩,
   ⟨false,addr (src a 24),8⟩,
   ⟨true,addr (cell a 25),8⟩,
   ⟨false,addr (src a 25),8⟩,
   ⟨true,addr (cell a 26),8⟩,
   ⟨false,addr (src a 26),8⟩,
   ⟨true,addr (cell a 27),8⟩,
   ⟨false,addr (src a 27),8⟩,
   ⟨true,addr (cell a 28),8⟩,
   ⟨false,addr (src a 28),8⟩,
   ⟨true,addr (cell a 29),8⟩,
   ⟨false,addr (src a 29),8⟩,
   ⟨true,addr (cell a 30),8⟩]

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  have all : (footprint e m a).flatMap Event.accesses = allowedAccesses a := rfl
  rw [all] at hx
  clear all h
  unfold allowedAccesses at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact Or.inr (Or.inl (inside (off := 0) (w := false) (he.countFit) (by decide) hq))
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := false) (he.indexFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := true) (he.countFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 0 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 0 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 1 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 1 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 1 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 1 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 2 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 2 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 2 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 2 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 3 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 3 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 3 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 3 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 4 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 4 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 4 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 4 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 5 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 5 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 5 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 5 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 6 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 6 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 6 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 6 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 7 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 7 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 7 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 7 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 8 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 8 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 8 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 8 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 9 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 9 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 9 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 9 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 10 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 10 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 10 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 10 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 11 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 11 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 11 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 11 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 12 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 12 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 12 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 12 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 13 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 13 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 13 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 13 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 14 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 14 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 14 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 14 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 15 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 15 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 15 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 15 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 16 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 16 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 16 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 16 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 17 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 17 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 17 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 17 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 18 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 18 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 18 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 18 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 19 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 19 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 19 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 19 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 20 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 20 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 20 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 20 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 21 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 21 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 21 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 21 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 22 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 22 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 22 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 22 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 23 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 23 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 23 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 23 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 24 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 24 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 24 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 24 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 25 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 25 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 25 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 25 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 26 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 26 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 26 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 26 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 27 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 27 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 27 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 27 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 28 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 28 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 28 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 28 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 29 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 29 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 29 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 29 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 30 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 30 < 31)) (by decide) hq)
private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    unfold footprint at he
    simp only [List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

attribute [local irreducible] footprint

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => r.frame q hq,
    fun hn _ _ => (hn r.written.1).elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    unfold footprint at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e m a) ≤ 0
    exact Nat.le_of_eq (stackZero e m a)
  · unfold footprint
    exact Nat.le_refl 70

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : (spec).Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes, footprint, List.map_cons, List.map_nil, rd, wr, quiet, pcAt, stack, image, hb, ht, hk, hp]
  refine ⟨hd false, hd true, ?_, ?_, ?_⟩ <;>
    simp only [project, footprint, List.map_cons, List.map_nil, rd, wr, quiet, pcAt, hb, hp] <;>
    rfl

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.NodeDropPeer.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  simp only [footprint, List.map_cons, List.map_nil, rd, wr, quiet, pcAt, hb, hp]



private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f2b0
private def wArgs : Args := ⟨0x8018f400,0x8018f408,0x8018f410,0,1⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 280 then linkedByte (p.toNat - 0x8018f2b0)
  else if p.toNat = 0x8018f408 then 1 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f510 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f510)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f390 else if i = 2 then 0x8018f510
    else if i = 10 then addr wArgs.index else if i = 11 then addr wArgs.count else if i = 12 then addr wArgs.rows else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 280
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 280 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 280 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 280 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f510 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 280, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 280 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f510 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x8018f510 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f510 at hq
      omega
    · intro q hq h
      change (0x8018f408 ≤ q.toNat ∧ q.toNat < 0x8018f408 + 8) ∨ (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f410 + 240) at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 280 at h
      omega
    · intro q hq
      change 0x8018f510 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f510 at hq
      omega
    · intro q hq
      change (0x8018f400 ≤ q.toNat ∧ q.toNat < 0x8018f400 + 8) ∨ (0x8018f408 ≤ q.toNat ∧ q.toNat < 0x8018f408 + 8) ∨ (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f410 + 240) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x8018f408 ≤ q.toNat ∧ q.toNat < 0x8018f408 + 8) ∨ (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f410 + 240) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_node_drop_peer

namespace Lantern.RISCV64.lantern_node_drop_peer

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_drop_peer.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_drop_peer.stepBound

theorem equal : Lantern.Reference.NodeDropPeer.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_drop_peer.equal

theorem publicTrace : Lantern.Reference.NodeDropPeer.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_drop_peer.publicTrace

theorem controlTrace : Lantern.Reference.NodeDropPeer.ControlTrace machine
    Lantern.Proofs.RISCV64.lantern_node_drop_peer.controlExecution :=
  Lantern.Proofs.RISCV64.lantern_node_drop_peer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDropPeer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_drop_peer.nonVacuity

end Lantern.RISCV64.lantern_node_drop_peer
