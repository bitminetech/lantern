import LanternProofs.RISCV64.lantern_node_layout.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_layout

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 60000
set_option maxHeartbeats 36000000

set_option linter.unusedSimpArgs false



attribute [local irreducible] cell

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  obtain ⟨ev,hev,hv⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨i,act⟩,hr,rfl⟩ := List.mem_map.mp hev
  have hv' := permitted _ hr
  cases act with
  | silent => exact (List.not_mem_nil hv).elim
  | required =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inl (addr_within_sub he.requiredFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
  | size =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have fit : Fits a.node 8 := by have := he.header;have := he.nodeFit;unfold Fits at *;omega
    exact Or.inr (Or.inr (addr_within_sub fit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
  | room k =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (addr_within_sub he.roomFit (NodeSize.fieldFits k) (List.mem_range.mp hj))
  | write n =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    obtain ⟨ok,hn⟩ := hv'.resolve_left (by simp [limit])
    change Writable a (addr (cell a n) + BitVec.ofNat 64 j)
    have hj' : j < 8 := List.mem_range.mp hj
    exact cellInside ok (i := n) hn (addr_within_sub (cellFit he ok hn)
      (by decide : 0+8 ≤ 8) hj')

private theorem callFree (e : Env) (a : Args) : calls e (footprint e a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c h
  obtain ⟨v,hv,hc⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
  cases u <;> cases hc

private theorem stackZero (e : Env) (a : Args) : stackUse e (footprint e a) = 0 := by
  have allSp : ∀ ev ∈ footprint e a, ev.sp = e.cpu.reg 2 := by
    intro ev hv
    obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
    cases u <;> rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons,List.foldl_cons,h ev (List.mem_cons_self ..),BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem samePath {e f : Env} (a : Args) (hb : e.base = f.base)
    (hs : e.cpu.reg 2 = f.cpu.reg 2) : footprint e a = footprint f a := by
  apply List.map_congr_left
  rintro ⟨i,k⟩ _
  cases k <;> simp only [eventOf,rd,wr,quiet,pcAt,hb,hs]

attribute [local irreducible] footprint

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => r.frame q hq,
    fun hn q _ => by
      change (r.final.cpu.reg 10).toNat ≠ 0 at hn
      have hh := r.written.2
      rw [ite_eq_right hn] at hh
      exact congrFun hh q, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e a) at hc
    rw [callFree e a] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e a)
  · exact lengthBound e m a

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e a) := by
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
  let es := footprint e a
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
  have pathEq := samePath a hb hp
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    rw [pathEq]
    simp only [dataBytes,stack,image,hb,ht,hk,hp]
  refine ⟨hd false,hd true,?_,?_,?_⟩
  · exact (callFree e₁ a).trans (callFree e₂ a).symm
  · rfl
  · exact congrArg List.length pathEq

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.NodeLayout.ControlTrace (machine) controlExecution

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
  rw [samePath a hb hp]



private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x80190000
private def wArgs : Args := ⟨0x80190300, 0x80190580, 0x80190600, 6392, fun k => if k = .dbRoots then 1 else 0⟩
private def wMemory : Memory := fun p =>
  if 0x80190000 ≤ p.toNat ∧ p.toNat < 0x80190000 + 620 then linkedByte (p.toNat - 0x80190000)
  else if p.toNat = 0x80190358 then 1
  else if p.toNat = 0x80190580 ∨ p.toNat = 0x80190600 then 248
  else if p.toNat = 0x80190581 ∨ p.toNat = 0x80190601 then 24
  else 0
private def wAddresses : List Nat := List.range' 0x80190000 (0x80193000 - 0x80190000)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x80190000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80193000)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80193010 else if i = 2 then 0x80193000
    else if i = 10 then addr wArgs.room else if i = 11 then addr wArgs.required else if i = 12 then addr wArgs.node else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 620
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 620 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 620 q) : wPerm q 1 = true := by
  change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 620 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x80190000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80193000 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x80190000, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 620, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x80190000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x80190000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x80190000 + i < 0x80190000 + 620 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    case roomEq =>
      funext k
      apply UInt64.toNat_inj.1
      rw [NodeSize.decodeField]
      cases k <;> decide +kernel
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
    · have h : 0x80190000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80193000 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x80193000 - 0 ≤ q.toNat ∧ q.toNat < 0x80193000 at hq
      omega
    · intro q hq h
      change 0x80190600 ≤ q.toNat ∧ q.toNat < 0x80190600 + 6392 at hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 620 at h
      omega
    · intro q hq
      change 0x80193000 - 0 ≤ q.toNat ∧ q.toNat < 0x80193000 at hq
      omega
    · intro q hq
      change (0x80190300 ≤ q.toNat ∧ q.toNat < 0x80190300 + 152) ∨
        (0x80190580 ≤ q.toNat ∧ q.toNat < 0x80190580 + 8) ∨ (0x80190600 ≤ q.toNat ∧ q.toNat < 0x80190600 + 8) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80190600 ≤ q.toNat ∧ q.toNat < 0x80190600 + 6392 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_node_layout

namespace Lantern.RISCV64.lantern_node_layout

abbrev controlExecution := Lantern.Proofs.RISCV64.lantern_node_layout.controlExecution
abbrev machine := Lantern.Proofs.RISCV64.lantern_node_layout.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_layout.stepBound

theorem equal : Lantern.Reference.NodeLayout.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_layout.equal

theorem publicTrace : Lantern.Reference.NodeLayout.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_layout.publicTrace

theorem controlTrace : Lantern.Reference.NodeLayout.ControlTrace machine
    Lantern.Proofs.RISCV64.lantern_node_layout.controlExecution :=
  Lantern.Proofs.RISCV64.lantern_node_layout.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeLayout.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_layout.nonVacuity

end Lantern.RISCV64.lantern_node_layout
