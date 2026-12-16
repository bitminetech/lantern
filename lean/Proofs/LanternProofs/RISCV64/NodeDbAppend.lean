import LanternProofs.RISCV64.NodeDbAppend.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeDbAppend

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbAppend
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

private def allowedAccesses (a : Args) : List DataAccess := [
    ⟨false,addr (a.list+8),8⟩,
    ⟨false,addr (countPtr a),8⟩,
    ⟨true,addr (countPtr a),8⟩,
    ⟨true,addr (dst a),8⟩,
    ⟨true,addr (dst a+8),8⟩,
    ⟨false,addr (src a 0),8⟩,
    ⟨true,addr (dst a+16),8⟩,
    ⟨false,addr (src a 1),8⟩,
    ⟨true,addr (dst a+24),8⟩,
    ⟨false,addr (src a 2),8⟩,
    ⟨true,addr (dst a+32),8⟩,
    ⟨false,addr (src a 3),8⟩,
    ⟨true,addr (dst a+40),8⟩,
    ⟨false,addr (src a 4),8⟩,
    ⟨true,addr (dst a+48),8⟩,
    ⟨false,addr (src a 5),8⟩,
    ⟨true,addr (dst a+56),8⟩,
    ⟨false,addr (src a 6),8⟩,
    ⟨true,addr (dst a+64),8⟩,
    ⟨false,addr (src a 7),8⟩,
    ⟨true,addr (dst a+72),8⟩,
    ⟨false,addr (src a 8),8⟩,
    ⟨true,addr (dst a+80),8⟩,
    ⟨false,addr (src a 9),8⟩,
    ⟨true,addr (dst a+88),8⟩,
    ⟨false,addr (src a 10),8⟩,
    ⟨true,addr (dst a+96),8⟩,
    ⟨false,addr (src a 11),8⟩,
    ⟨true,addr (dst a+104),8⟩,
    ⟨false,addr (src a 12),8⟩,
    ⟨true,addr (dst a+112),8⟩,
    ⟨false,addr (src a 13),8⟩,
    ⟨true,addr (dst a+120),8⟩]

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
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw]
    have sub := inside (off := 0) (w := false) he.startFit (by decide) hq
    exact Or.inl (by simp only [Within,countPtr] at sub ⊢;omega)
  · rw [← beq_iff_eq.mp hw]
    have sub := inside (off := 0) (w := false) he.countFit (by decide) hq
    exact Or.inl (by simp only [Within,countPtr] at sub ⊢;omega)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inl (inside (off := 0) (w := true) he.countFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 0) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 8) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 0 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 0 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 16) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 1 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 1 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 24) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 2 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 2 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 32) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 3 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 3 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 40) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 4 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 4 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 48) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 5 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 5 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 56) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 6 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 6 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 64) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 7 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 7 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 72) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 8 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 8 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 80) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 9 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 9 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 88) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 10 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 10 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 96) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 11 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 11 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 104) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 12 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 12 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 112) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 13 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 13 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 120) (w := true) he.outFit (by decide) hq)

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    unfold footprint at he
    simp only [List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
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
    exact Nat.le_refl 40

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
abbrev ControlTrace := Lantern.Reference.NodeDbAppend.ControlTrace (machine) controlExecution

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

private def codeBase : Addr := 0x8018f2b0
private def wArgs : Args := ⟨0x8018f400,0x8018f4a0,0x8018f4a8,0x8018f4b0,0x8018f4b8,0x8018f4c0,152,24,0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 152 then linkedByte (p.toNat - 0x8018f2b0)
  else if p = 0x8018f400 then 152 else if p = 0x8018f408 then 24 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f580 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu : CPU := {
  pc := codeBase
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.list else if i = 11 then addr wArgs.ident
    else if i = 12 then addr wArgs.segment else if i = 13 then addr wArgs.sidecars
    else if i = 14 then addr wArgs.offset else if i = 15 then addr wArgs.record else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit codeBase (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := codeBase
  textBytes := 152
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm codeBase (wMemory)
  imageRead := ∀ q, Within codeBase.toNat 152 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within codeBase.toNat 152 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 152 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, (spec).entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 152, (wMemory) (codeBase + addr i) = linkedByte i := by
    intro i hi
    have hpc : (codeBase + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show codeBase.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 152 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals try apply Input.mk
    all_goals first | (unfold Fits;decide) | (unfold Apart;decide) | (decide +kernel)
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
        writePerm := ?_ }, by decide, by decide, ?_⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | _ + 6 => change _ < 6 at hi; omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq h
      change (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f418) ∨ (0x8018f418 ≤ q.toNat ∧ q.toNat < 0x8018f498) at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 152 at h
      omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq
      change Readable wArgs q at hq
      unfold Readable Within at hq
      simp only [wArgs] at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x8018f410 ≤ q.toNat ∧ q.toNat < 0x8018f418) ∨ (0x8018f418 ≤ q.toNat ∧ q.toNat < 0x8018f498) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => decide
      | _ + 14 => omega

end Lantern.Proofs.RISCV64.NodeDbAppend

namespace Lantern.RISCV64.NodeDbAppend

abbrev machine := Lantern.Proofs.RISCV64.NodeDbAppend.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NodeDbAppend.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.NodeDbAppend.controlExecution
export Lantern.Proofs.RISCV64.NodeDbAppend (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.NodeDbAppend
