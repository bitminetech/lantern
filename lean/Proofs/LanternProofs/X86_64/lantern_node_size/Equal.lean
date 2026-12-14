import LanternProofs.X86_64.lantern_node_size.Placement
import LanternProofs.X86_64.lantern_node_size.Facts
import LanternProofs.X86_64.lantern_node_size.Value
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

private def fullAccess (e : Env) (a : Args) (p : RunPlan) : List DataAccess :=
  p.slice.reads ++ exitAccess e a p.value

private theorem realReplay (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    let p := plan e a (decodeRoom m a.room)
    Nonempty (Completed e (fullPath e p) (fullAccess e a p) (bodyStatus p.value) (bodyMemory e a p.value)) := by
  simpa only [Conforms, fullPath, fullAccess, List.nil_append] using replay ha he

private theorem callFree (e : Env) (p : RunPlan) {a : Args} (h : p.slice.sound a) :
    calls e (observe e.cpu ((fullPath e p).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hi := observe_mem_snd hx
  rw [fullPath, List.map_append] at hi
  rcases List.mem_append.mp hi with hbody | htail
  · obtain ⟨pair, hp, eq⟩ := List.mem_map.mp hbody
    have hh := List.all_eq_true.mp h.1 pair hp
    have v := (Bool.and_eq_true _ _).mp hh
    have j : !isCall x.2 = true := eq ▸ v.2
    simpa using j
  · have hall : ((exitTrace e p.value).map Prod.snd).all (fun i => !isCall i) = true := by
      cases p.value <;> rfl
    simpa using List.all_eq_true.mp hall _ htail

private theorem lengthBound (e : Env) (a : Args) (room : Room) :
    (fullPath e (plan e a room)).length ≤ program.length := by
  have h := planLength e a room
  have exitSmall : (exitTrace e (plan e a room).value).length ≤ 3 := by
    cases (plan e a room).value
    · exact (by decide : 2 ≤ 3)
    · exact Nat.le_refl 3
  rw [fullPath, List.length_append, programBound]
  omega

private theorem fitsRead (a : Args) (m : Memory) (he : entry m a) (f : Field) {x : Lantern.Reference.Address}
    (hx : x ∈ DataAccess.addresses (readField a f)) : readable m a x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj8 : j < 8 := List.mem_range.mp hj
  change readable m a (addr (a.room + f.offset) + BitVec.ofNat 64 j)
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  exact inRoom (j := f.offset + j) he.2.1 (by have := fieldFits f; omega)

private theorem returnInStack (e : Env) (hb : e.bound = 8) {x : Lantern.Reference.Address}
    (hx : x ∈ DataAccess.addresses (returnRead e)) : stack e x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj8 : j < 8 := List.mem_range.mp hj
  unfold stack stackLow
  rw [hb]
  have eq : e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - addr 8) = addr j := by
    bv_omega
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - addr 8)).toNat < 8
  rw [eq, addr_exact (by omega)]
  exact hj8

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (p : RunPlan) (h : p.slice.sound a)
    (ac : accessList (observe e.cpu ((fullPath e p).map Prod.snd)) = fullAccess e a p)
    (w : Bool) (x : Lantern.Reference.Address) (hx : x ∈ dataBytes e w (observe e.cpu ((fullPath e p).map Prod.snd))) :
    if w then writable m a x else readable m a x := by
  unfold dataBytes at hx
  rw [ac] at hx
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, addressIn⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, sameWrite⟩ := List.mem_filter.mp hd
  rcases List.mem_append.mp hd with body | exitPart
  · obtain ⟨field, rfl⟩ := h.2 d body
    have hread : w = false := by simpa [readField] using sameWrite.symm
    subst w
    exact fitsRead a m he field addressIn
  · have hkind : d = returnRead e ∨ d = ⟨true, addr a.size, 8⟩ := by
      cases h : p.value
      · apply Or.inl
        rw [h] at exitPart
        exact List.mem_singleton.mp exitPart
      · rw [h] at exitPart
        rcases List.mem_cons.mp exitPart with store | tail
        · exact Or.inr store
        · exact Or.inl (List.mem_singleton.mp tail)
    rcases hkind with rfl | rfl
    · simp [returnInStack e ha.1.bound addressIn] at exposed
    · have hwrite : w = true := by simpa using sameWrite.symm
      subst w
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp addressIn
      exact within_of_add he.2.2.2.1 (List.mem_range.mp hj)

attribute [local irreducible] NodeSize.result NodeSize.accepts NodeSize.decodeRoom

private theorem resultFromMemory (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (f : Cpu) (p : RunPlan)
    (hValue : p.value = machineSize (decodeRoom m a.room))
    (status : f.regs.get .rax = bodyStatus p.value) (memory : f.mem = bodyMemory e a p.value) :
    result m a (f.regs.get .rax).toNat f.mem.read := by
  rw [result_iff]
  have outcome := hValue.trans (machineSize_eq (decodeRoom m a.room))
  by_cases h : accepts (decodeRoom m a.room)
  · have hbound : exactSize (decodeRoom m a.room) < 2^64 := by
      unfold accepts at h
      exact h.2
    have which := outcome.trans (ite_eq_left h)
    have hs : f.regs.get .rax = 0 := status.trans (congrArg bodyStatus which)
    have hm := memory.trans (congrArg (bodyMemory e a) which)
    rw [ite_eq_left h, hs, hm]
    refine ⟨rfl, hbound, ?_⟩
    change u64At (e.cpu.mem.writeSize .q (addr a.size) (addr (exactSize (decodeRoom m a.room)))).read a.size = _
    rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.2.2.2.1, addr_exact hbound]
  · have which := outcome.trans (ite_eq_right h)
    have hs : f.regs.get .rax = 4 := status.trans (congrArg bodyStatus which)
    have hm := memory.trans (congrArg (bodyMemory e a) which)
    rw [ite_eq_right h, hs, hm]
    exact ⟨rfl, fun j _ => ha.2.memory (addr (a.size + j))⟩

private theorem frameMemory (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (f : Cpu) (p : RunPlan) (memory : f.mem = bodyMemory e a p.value)
    (x : Lantern.Reference.Address) (hx : ¬writable m a x) : f.mem.read x = m x := by
  rw [memory, ← ha.2.memory x]
  cases h : p.value with
  | none => rfl
  | some x => exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hx

private theorem deterministic (e : Env) (a : Args) (p : RunPlan) (hs : p.slice.sound a)
    (r : Completed e (fullPath e p) (fullAccess e a p) (bodyStatus p.value) (bodyMemory e a p.value))
    {f : Cpu} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final (fullPath e p) := by
  obtain ⟨trace, hw, hc, hr⟩ := hx
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc r.runPrefix.walked (fullCloses hs)
  exact ⟨rfl, hr⟩

private theorem proofOfGuarantees (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (p : RunPlan) (hp : p = plan e a (decodeRoom m a.room))
    (r : Completed e (fullPath e p) (fullAccess e a p) (bodyStatus p.value) (bodyMemory e a p.value)) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (fullPath e p)) := by
  have hs : p.slice.sound a := hp.symm ▸ planSound e a (decodeRoom m a.room)
  have hsize : p.value = machineSize (decodeRoom m a.room) := (congrArg RunPlan.value hp).trans (planValue e a _)
  have hlength : (fullPath e p).length ≤ program.length := hp.symm ▸ lengthBound e a (decodeRoom m a.room)
  have resultP := resultFromMemory e m a he ha r.final p hsize r.statusEq r.memoryEq
  have memoryP := frameMemory e m a he ha r.final p r.memoryEq
  have stk : stackUse e (observe e.cpu ((fullPath e p).map Prod.snd)) ≤ 8 := by
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack y hy]
    have eq : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [eq]
    decide
  have rs : spec.result m a (project e r.final (fullPath e p)).status
      (project e r.final (fullPath e p)).after := resultP
  refine ⟨rs, ?_, ?_, fun x hx _ _ => memoryP x hx, fun _ _ h => h.elim, fun _ => rfl,
    ?_, stk, hlength, rfl⟩
  · intro x hx
    exact Or.inl (allowed e m a he ha p hs r.runPrefix.accesses true x hx)
  · intro x hx
    exact Or.inl (allowed e m a he ha p hs r.runPrefix.accesses false x hx)
  · intro c hc
    change c ∈ calls e (observe e.cpu ((fullPath e p).map Prod.snd)) at hc
    rw [callFree e p hs] at hc
    exact (List.not_mem_nil hc).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := realReplay e m a he ha
  let p := plan e a (decodeRoom m a.room)
  have h := planSound e a (decodeRoom m a.room)
  refine ⟨⟨r.final, project e r.final (fullPath e p),
    ⟨fullPath e p, r.runPrefix.walked, fullCloses h, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hrun⟩ := deterministic e a p h r hex
  exact ⟨hrun.symm ▸ proofOfGuarantees e m a he ha p rfl r, hf.symm ▸ r.returnAbi⟩

private theorem roomEq {m₁ m₂ : Memory} {a : Args} (he : entry m₁ a)
    (hm : ∀ x, spec.readable m₁ a x → ¬spec.secret m₁ a x → m₁ x = m₂ x) :
    decodeRoom m₁ a.room = decodeRoom m₂ a.room := by
  funext f
  apply UInt64.toNat_inj.1
  rw [decodeField, decodeField]
  apply SaturatingSub.u64At_of_sameBytes
  intro j h
  rw [Nat.add_assoc]
  exact hm _ (inRoom (j := f.offset + j) he.2.1 (by have := fieldFits f; omega)) not_false

private theorem matchPlan {e₁ e₂ : Env} (a : Args) (room : Room) (base : e₁.base = e₂.base) :
    plan e₁ a room = plan e₂ a room := by
  simp only [plan, widthPlan, variablePlan, sumPlan, bodyPlan, afterCounts, afterLists, productPlan,
    listPlan, rootPlan, fixedPlan, startCommit, widthTrace, variableTrace, accumulationTrace,
    productTrace, listTrace, listTail, rootsRead, rootsPower, rootsWidth, rootsTail,
    databaseHeaderTrace, nodeHeaderTrace, base]

private theorem matchTrace {e₁ e₂ : Env} {a : Args} {m₁ m₂ : Memory}
    (base : e₁.base = e₂.base) (h : decodeRoom m₁ a.room = decodeRoom m₂ a.room) :
    fullPath e₁ (plan e₁ a (decodeRoom m₁ a.room)) =
      fullPath e₂ (plan e₂ a (decodeRoom m₂ a.room)) := by
  rw [h, matchPlan a _ base, fullPath, fullPath]
  cases (plan e₂ a (decodeRoom m₂ a.room)).value <;> simp [exitTrace, accepted, rejected, base]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨re₁⟩ := realReplay e₁ m₁ a he₁ ha₁
  obtain ⟨re₂⟩ := realReplay e₂ m₂ a he₂ ha₂
  let p₁ := plan e₁ a (decodeRoom m₁ a.room)
  let p₂ := plan e₂ a (decodeRoom m₂ a.room)
  have hs₁ := planSound e₁ a (decodeRoom m₁ a.room)
  have hs₂ := planSound e₂ a (decodeRoom m₂ a.room)
  obtain ⟨_, hr₁⟩ := deterministic e₁ a p₁ hs₁ re₁ ex₁
  obtain ⟨_, hr₂⟩ := deterministic e₂ a p₂ hs₂ re₂ ex₂
  have hroom := roomEq he₁ hmem
  rcases hpub with ⟨base, text, _, bound, _, sp, _⟩
  have pathEq : fullPath e₁ p₁ = fullPath e₂ p₂ := matchTrace base hroom
  have planEq : p₁ = p₂ := by
    dsimp only [p₁, p₂]
    rw [hroom, matchPlan a _ base]
  have acEq : fullAccess e₁ a p₁ = fullAccess e₂ a p₂ := by
    rw [planEq]
    cases p₂.value <;> simp [fullAccess, exitAccess, returnRead, sp]
  have compare (x : Lantern.Reference.Address) :
      (!(decide (stack e₁ x)) && !(decide (code e₁ x))) =
        (!(decide (stack e₂ x)) && !(decide (code e₂ x))) := by
    have hst : stack e₁ x = stack e₂ x := by unfold stack stackLow; rw [sp, bound]
    have hc : code e₁ x = code e₂ x := by unfold code; rw [base, text]
    simp [hst, hc]
  have data (write : Bool) :
      dataBytes e₁ write (observe e₁.cpu ((fullPath e₁ p₁).map Prod.snd)) =
        dataBytes e₂ write (observe e₂.cpu ((fullPath e₂ p₂).map Prod.snd)) := by
    unfold dataBytes
    rw [re₁.runPrefix.accesses, re₂.runPrefix.accesses, acEq]
    rw [show (fun x => !(decide (stack e₁ x)) && !(decide (code e₁ x))) =
      (fun x => !(decide (stack e₂ x)) && !(decide (code e₂ x))) from funext compare]
  rw [hr₁, hr₂]
  exact ⟨data false, data true, (callFree e₁ p₁ hs₁).trans (callFree e₂ p₂ hs₂).symm, rfl,
    congrArg List.length pathEq⟩

private def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : Trace, Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
    pcs = trace.map Prod.fst

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Cpu) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := ex₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := ex₂
  obtain ⟨r₁⟩ := realReplay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := realReplay e₂ m₂ a he₂ ha₂
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (fullCloses (planSound e₁ a _))).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (fullCloses (planSound e₂ a _))).1
  rw [h₁, h₂, matchTrace hpub.1 (roomEq he₁ hmem)]

end Lantern.Proofs.X86_64.lantern_node_size

namespace Lantern.X86_64.lantern_node_size

abbrev machine := Lantern.Proofs.X86_64.lantern_node_size.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_size.stepBound

theorem equal : Lantern.Reference.NodeSize.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_node_size.equal

theorem publicTrace : Lantern.Reference.NodeSize.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_node_size.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.NodeSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_node_size.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_node_size.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_node_size.controlTrace

end Lantern.X86_64.lantern_node_size
