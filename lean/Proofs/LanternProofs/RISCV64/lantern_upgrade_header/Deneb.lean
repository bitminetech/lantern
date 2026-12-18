import LanternProofs.RISCV64.lantern_upgrade_header.Deneb.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeHeader
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 60000
set_option maxHeartbeats 36000000

set_option linter.unusedSimpArgs false



private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def layout : List (Nat × Nat) :=
  [(0,456), (2,0), (0,8), (2,8),
    (0,16), (2,16), (0,24), (2,24),
    (0,32), (2,32), (0,40), (2,40),
    (0,48), (2,48), (0,56), (2,56),
    (0,64), (2,64), (0,72), (2,72),
    (0,80), (2,80), (0,88), (2,88),
    (0,96), (2,96), (0,104), (2,104),
    (0,112), (2,112), (0,120), (2,120),
    (0,128), (2,128), (0,136), (2,136),
    (0,144), (2,144), (0,152), (2,152),
    (0,160), (2,160), (0,168), (2,168),
    (0,176), (2,176), (0,184), (2,184),
    (0,192), (2,192), (0,200), (2,200),
    (0,208), (2,208), (0,216), (2,216),
    (0,224), (2,224), (0,232), (2,232),
    (0,240), (2,240), (0,248), (2,248),
    (0,256), (2,256), (0,264), (2,264),
    (0,272), (2,272), (0,280), (2,280),
    (0,288), (2,288), (0,296), (2,296),
    (0,304), (2,304), (0,312), (2,312),
    (0,320), (2,320), (0,328), (2,328),
    (0,336), (2,336), (0,344), (2,344),
    (0,352), (2,352), (0,360), (2,360),
    (0,368), (2,368), (0,376), (2,376),
    (0,384), (2,384), (0,392), (2,392),
    (0,400), (2,400), (0,408), (2,408),
    (0,416), (2,416), (0,424), (2,424),
    (0,432), (2,432), (0,440), (2,440),
    (2,448), (0,456), (2,456), (0,464),
    (2,464), (0,472), (2,472), (0,480),
    (2,480), (0,488), (2,488), (0,496),
    (2,496), (0,504), (2,504), (0,512),
    (2,512), (0,520), (2,520), (0,528),
    (2,528), (0,536), (2,536), (0,544),
    (2,544), (0,552), (2,552), (0,560),
    (2,560), (0,568), (2,568), (0,576),
    (2,576), (0,584), (2,584), (2,592),
    (2,600), (1,0), (2,608), (1,8),
    (2,616), (1,16), (2,624), (1,24),
    (2,632)]

private def item (a : Args) (v : Nat × Nat) : DataAccess :=
  if v.1 = 2 then ⟨true,addr (a.header+v.2),8⟩
  else ⟨false,addr (origin a v.1+v.2),8⟩

private theorem checked : ∀ v ∈ layout,
    v.2+8 ≤ (if v.1 = 2 then 640 else if v.1 = 0 then 592 else 32) := by
  decide +kernel

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) (hs : a.stage = .deneb)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  have all : (footprint e m a).flatMap Event.accesses = layout.map (item a) := rfl
  rw [all] at hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  rw [← beq_iff_eq.mp hw]
  have h := checked v hv
  by_cases test : v.1 = 2
  · simp only [item,test,ite_true] at h hq ⊢
    apply inside he.outFits _ hq
    rw [hs];exact h
  simp only [item,test,ite_false] at h hq ⊢
  have lim : v.2+8 ≤ extent a v.1 := by unfold extent;rw [hs];exact h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact inInput _ _ lim (addr_within_sub (inputFit he _ _ lim)
    (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    unfold footprint at he
    simp only [List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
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
    (he : Entry m a) (hs : a.stage = .deneb) (r : Replay e m a) :
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access e he hs true q hq),
    fun q hq => Or.inl (access e he hs false q hq), fun q hq _ _ => r.frame q hq,
    fun hn _ _ => (hn r.written.1).elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    unfold footprint at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e m a) ≤ 0
    exact Nat.le_of_eq (stackZero e m a)
  · unfold footprint
    exact (by decide : 165 ≤ 165)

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
  obtain ⟨r⟩ := replay e m a ha.1 he ha.2
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha.1 r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha.2 r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁.1 he₁ ha₁.2
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂.1 he₂ ha₂.2
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁.1 rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂.1 rep₂ ex₂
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
abbrev ControlTrace := Lantern.Reference.UpgradeHeader.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁.1 he₁ ha₁.2
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂.1 he₂ ha₂.2
  rw [ha₁.1.1.execRun] at hw₁
  rw [ha₂.1.1.execRun] at hw₂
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

private def base : Addr := 0x80190000
private def wArgs : Args := ⟨.deneb, 0x80190300, 0x80190580, 0x80190600⟩
private def wMemory : Memory := fun p =>
  if 0x80190000 ≤ p.toNat ∧ p.toNat < 0x80190000 + 660 then linkedByte (p.toNat - 0x80190000)
  else 0
private def wAddresses : List Nat := List.range' 0x80190000 (0x80190900 - 0x80190000)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x80190000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80190900)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80190910 else if i = 2 then 0x80190900
    else if i = 10 then addr wArgs.pre else if i = 11 then addr wArgs.extra else if i = 12 then addr wArgs.header else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 660
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 660 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 660 q) : wPerm q 1 = true := by
  change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 660 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x80190000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80190900 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x80190000, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 660, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x80190000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x80190000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x80190000 + i < 0x80190000 + 660 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_, rfl⟩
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
        writePerm := ?_ }, by decide, by decide, by decide⟩
    · have h : 0x80190000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80190900 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x80190900 - 0 ≤ q.toNat ∧ q.toNat < 0x80190900 at hq
      omega
    · intro q hq h
      change 0x80190600 ≤ q.toNat ∧ q.toNat < 0x80190600 + 640 at hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 660 at h
      omega
    · intro q hq
      change 0x80190900 - 0 ≤ q.toNat ∧ q.toNat < 0x80190900 at hq
      omega
    · intro q hq
      change (0x80190300 ≤ q.toNat ∧ q.toNat < 0x80190300 + 592) ∨
        (0x80190580 ≤ q.toNat ∧ q.toNat < 0x80190580 + 32) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80190600 ≤ q.toNat ∧ q.toNat < 0x80190600 + 640 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb

namespace Lantern.RISCV64.lantern_upgrade_header.Deneb

abbrev controlExecution := Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.controlExecution
abbrev machine := Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.stepBound

theorem equal : Lantern.Reference.UpgradeHeader.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.equal

theorem publicTrace : Lantern.Reference.UpgradeHeader.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeHeader.ControlTrace machine
    Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.controlExecution :=
  Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb.nonVacuity

end Lantern.RISCV64.lantern_upgrade_header.Deneb
