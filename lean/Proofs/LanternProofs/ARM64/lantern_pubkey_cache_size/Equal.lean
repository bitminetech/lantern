import LanternProofs.ARM64.lantern_pubkey_cache_size.Replay
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

abbrev trace (e : Env) (a : Args) (fit : Bool) := prefixEvents e a ++ suffixEvents e a fit

private def frameAccesses (e : Env) (w : Bool) : List DataAccess :=
  [⟨w, spFrame e.state, 8⟩, ⟨w, spFrame e.state + 8#64, 8⟩]

private def keep (e : Env) (p : Addr) := !decide (stack e p) && !decide (image e p)

private theorem frameFiltered (e : Env) (hbound : e.stackBytes = 32) (hroom : 32 ≤ e.state.sp.toNat)
    (w : Bool) : ((frameAccesses e w).flatMap DataAccess.addresses).filter (keep e) = [] := by
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots hbound hroom
  have filterOne (b : Addr) (hb : Fits b.toNat 8)
      (hs : ∀ q, Within b.toNat 8 q → stack e q) :
      (DataAccess.addresses ⟨w, b, 8⟩).filter (keep e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    change p ∈ (List.range 8).map (fun j => b + addr j) at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hh := wordAddr hb (List.mem_range.mp hj)
    rw [show addr b.toNat = b by simp [addr]] at hh
    simp [keep, hs _ hh]
  simp only [frameAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
    filterOne _ h0 hs0, filterOne _ h1 hs1]

private theorem readAddrs (e : Env) (a : Args) (b : Bool) :
    (((trace e a b).flatMap Event.accesses).filter fun a => a.write == false).flatMap DataAccess.addresses =
      DataAccess.addresses ⟨false, addr a.validators, 8⟩ ++ (frameAccesses e false).flatMap DataAccess.addresses := by
  cases b <;> rfl

private theorem writeAddrs (e : Env) (a : Args) (b : Bool) :
    (((trace e a b).flatMap Event.accesses).filter fun a => a.write == true).flatMap DataAccess.addresses =
      (frameAccesses e true).flatMap DataAccess.addresses ++
        if b then DataAccess.addresses ⟨true, addr a.size, 8⟩ else [] := by
  cases b <;> rfl

private theorem readBytes (e : Env) (a : Args) (fit : Bool) (hbound : e.stackBytes = 32)
    (hroom : 32 ≤ e.state.sp.toNat) :
    dataBytes e false (trace e a fit) = (DataAccess.addresses ⟨false, addr a.validators, 8⟩).filter (keep e) := by
  change ( _ : List Addr).filter (keep e) = _
  rw [readAddrs, List.filter_append, frameFiltered e hbound hroom false, List.append_nil]

private theorem writeBytes (e : Env) (a : Args) (fit : Bool) (hbound : e.stackBytes = 32)
    (hroom : 32 ≤ e.state.sp.toNat) :
    dataBytes e true (trace e a fit) =
      if fit then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (keep e) else [] := by
  change ( _ : List Addr).filter (keep e) = _
  rw [writeAddrs, List.filter_append, frameFiltered e hbound hroom true, List.nil_append]
  cases fit <;> rfl

private theorem insideWord {b : Nat} {w : Bool} {p : Addr} (hb : Fits b 8)
    {e : Env} (hp : p ∈ (DataAccess.addresses ⟨w, addr b, 8⟩).filter (keep e)) : Within b 8 p := by
  have hp' := (List.mem_filter.mp hp).1
  change p ∈ (List.range 8).map (fun j => addr b + addr j) at hp'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
  exact wordAddr hb (List.mem_range.mp hj)

private theorem callsNil (e : Env) (a : Args) (fit : Bool) : calls e (trace e a fit) = [] := by
  cases fit <;> rfl

private theorem bounded (e : Env) (a : Args) (fit : Bool) : stackUse e (trace e a fit) ≤ 32 := by
  have h32 : e.state.sp - spFrame e.state = 32#64 := by unfold spFrame; bv_omega
  cases fit <;>
    simp only [stackUse, trace, prefixEvents, suffixEvents, evAt, Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Event.low, BitVec.sub_self, h32] <;> decide

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (trace e a (decide (fits m a))) ∧
      (Returned e f ∧ floatingState f = floatingState e.state) ∧
      f.readReg64 (r 0) = (if fits m a then 0 else 4) ∧
      f.mem = if fits m a then (frameMem e.state).write64 (addr a.size)
        (addr (exactSize a.preset (u64At m a.validators))) else frameMem e.state := by
  obtain ⟨p⟩ := replayPrefix e m a ha he
  obtain ⟨t⟩ := tail e m a ha he p
  exact ⟨t.final, p.path t.walked, t.ret, t.status, t.memory⟩

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (f : State)
    (hstatus : f.readReg64 (r 0) = if fits m a then 0 else 4)
    (hmem : f.mem = if fits m a then (frameMem e.state).write64 (addr a.size)
      (addr (exactSize a.preset (u64At m a.validators))) else frameMem e.state) :
    result m a (f.readReg64 (r 0)).toNat f.mem.read8 := by
  rw [result_iff]
  change if fits m a then _ else _
  rw [hstatus, hmem]
  by_cases h : fits m a
  · simp only [h, ite_true]
    have hn := (exactSize_lt_iff _ _).2 h
    refine ⟨rfl, hn, ?_⟩
    change u64At ((frameMem e.state).write64 (addr a.size)
      (addr (exactSize a.preset (u64At m a.validators)))).read8 a.size = _
    rw [readLE_write64 _ _ _ he.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · simp only [h, ite_false]
    refine ⟨rfl, fun q hq => ?_⟩
    have hframe := frameWrite ha.2.stackBytes ha.2.stackRoom
    exact (hframe.outside q (fun hs => (ha.2.stackApart q hs).2.2 hq)).trans (ha.2.memory q)

private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (f : State)
    (hmem : f.mem = if fits m a then (frameMem e.state).write64 (addr a.size)
      (addr (exactSize a.preset (u64At m a.validators))) else frameMem e.state)
    (q : Addr) (hq : ¬writable m a q) (hs : ¬stack e q) : f.mem.read8 q = m q := by
  have hv := ha.2
  have hframe := frameWrite hv.stackBytes hv.stackRoom
  have hbaseFit : a.size < 2 ^ 64 := by have := he.2.2.2.1; unfold Fits at this; omega
  have hwordFit : Fits (addr a.size).toNat 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseFit]
    exact he.2.2.2.1
  have hout (v : Addr) : BytesRelation (frameMem e.state) ((frameMem e.state).write64 (addr a.size) v) (writable m a) :=
    (wordWrite _ _ hwordFit v).mono (by
      intro p hp
      change Within a.size 8 p
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseFit] at hp)
  rw [hmem, ← hv.memory q, ← hframe.outside q hs]
  by_cases h : fits m a
  · rw [ite_eq_left h]; exact (hout _).outside q hq
  · rw [ite_eq_right h]

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args) (run : Lantern.Contract.Run)
    (hr : result m a run.status run.after)
    (hw : ∀ p ∈ run.writes, writable m a p)
    (hd : ∀ p ∈ run.reads, readable m a p)
    (hm : ∀ p, ¬writable m a p → ¬stack e p → run.after p = m p)
    (hc : run.calls = []) (he : run.effects = []) (hb : run.stack ≤ 32) (hn : run.steps ≤ 19) :
    spec.Guarantees .arm64 stepBound (stack e) m a run := by
  refine ⟨hr, fun p h => Or.inl (hw p h), fun p h => Or.inl (hd p h),
    fun p hw' _ hst => hm p hw' hst, fun _ _ h => h.elim, fun _ => he, ?_, hb, hn, he⟩
  intro c h
  rw [hc] at h
  exact (List.not_mem_nil h).elim

private theorem projectStatus (e : Env) (f : State) (es : List Event) :
    (project e f es).status = (f.readReg64 (r 0)).toNat := rfl

private theorem projectAfter (e : Env) (f : State) (es : List Event) :
    (project e f es).after = f.mem.read8 := rfl

private theorem projectWrites (e : Env) (f : State) (es : List Event) :
    (project e f es).writes = dataBytes e true es := rfl

private theorem projectReads (e : Env) (f : State) (es : List Event) :
    (project e f es).reads = dataBytes e false es := rfl

private theorem projectCalls (e : Env) (f : State) (es : List Event) :
    (project e f es).calls = calls e es := rfl

private theorem projectStack (e : Env) (f : State) (es : List Event) :
    (project e f es).stack = stackUse e es := rfl

private theorem projectSteps (e : Env) (f : State) (es : List Event) :
    (project e f es).steps = es.length := rfl

private theorem stepCount (e : Env) (a : Args) (fit : Bool) : (trace e a fit).length ≤ 19 := by
  cases fit <;> simp [trace, prefixEvents, suffixEvents]

private theorem promised (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (f : State)
    (hstatus : f.readReg64 (r 0) = if fits m a then 0 else 4)
    (hmem : f.mem = if fits m a then (frameMem e.state).write64 (addr a.size)
      (addr (exactSize a.preset (u64At m a.validators))) else frameMem e.state) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f (trace e a (decide (fits m a)))) := by
  have hv := ha.2
  let fit := decide (fits m a)
  let es := trace e a fit
  let run := project e f es
  have hcalls : run.calls = [] := (projectCalls e f es).trans (callsNil e a fit)
  have hstack : run.stack ≤ 32 := by rw [show run.stack = _ from projectStack e f es]; exact bounded e a fit
  have hsteps : run.steps ≤ 19 := by rw [show run.steps = _ from projectSteps e f es]; exact stepCount e a fit
  change spec.Guarantees .arm64 stepBound (stack e) m a run
  apply assemble e m a run ?_ ?_ ?_ ?_ hcalls rfl hstack hsteps
  · rw [show run.status = _ from projectStatus e f es, show run.after = _ from projectAfter e f es]
    exact projectedResult e m a he ha f hstatus hmem
  · rw [show run.writes = _ from projectWrites e f es]
    intro q hq
    change q ∈ dataBytes e true (trace e a fit) at hq
    rw [writeBytes e a fit hv.stackBytes hv.stackRoom] at hq
    by_cases h : fits m a
    · have hfit : fit = true := decide_eq_true h
      rw [hfit] at hq
      exact insideWord he.2.2.2.1 hq
    · have hfit : fit = false := decide_eq_false_iff_not.mpr h
      rw [hfit] at hq
      exact (List.not_mem_nil hq).elim
  · rw [show run.reads = _ from projectReads e f es]
    intro q hq
    change q ∈ dataBytes e false (trace e a fit) at hq
    rw [readBytes e a fit hv.stackBytes hv.stackRoom] at hq
    exact insideWord he.2.1 hq
  · rw [show run.after = _ from projectAfter e f es]
    exact unchanged e m a he ha f hmem

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, hw, hr, hx, hm⟩ := replay e m a ha he
  let es := trace e a (decide (fits m a))
  have hgood := promised e m a he ha f hx hm
  refine ⟨⟨f, project e f es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro t run hex
  change Exec e t run at hex
  obtain ⟨es', hw', hrun⟩ := hex
  obtain ⟨hs, ht⟩ := DWalk.unique hw' hw
  subst t
  rw [ht] at hrun
  exact ⟨hrun.symm ▸ hgood, hr⟩

theorem publicEvents (e₁ e₂ : Env) (a : Args) (b : Bool)
    (hbase : e₁.base = e₂.base) (hsp : e₁.state.sp = e₂.state.sp) :
    trace e₁ a b = trace e₂ a b := by
  have hsp' : spFrame e₁.state = spFrame e₂.state := by simp [spFrame, hsp]
  simp only [trace, prefixEvents, suffixEvents, evAt, hbase, hsp, hsp']

private theorem publicData (e₁ e₂ : Env) (h : keep e₁ = keep e₂)
    (write : Bool) (es : List Event) : dataBytes e₁ write es = dataBytes e₂ write es := by
  unfold dataBytes
  change List.filter (keep e₁) _ = List.filter (keep e₂) _
  rw [h]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change Env at e₁ e₂
  change State at f₁ f₂
  obtain ⟨_, hw₁, _⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := replay e₂ m₂ a ha₂ he₂
  change Exec e₁ f₁ r₁ at ex₁
  change Exec e₂ f₂ r₂ at ex₂
  obtain ⟨ev₁, hex₁, hr₁⟩ := ex₁
  obtain ⟨ev₂, hex₂, hr₂⟩ := ex₂
  obtain ⟨_, h₁⟩ := DWalk.unique hex₁ hw₁
  obtain ⟨_, h₂⟩ := DWalk.unique hex₂ hw₂
  rw [hr₁, hr₂, h₁, h₂]
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    apply hmem
    · change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact wordAddr he₁.2.1 hj
    · exact not_false
  obtain ⟨hbase, hbytes, _, hbound, _, hsp, _⟩ := hpub
  have hp : fits m₁ a = fits m₂ a := congrArg (fun n => n ≤ maxValidators a.preset) hn
  have hf : decide (fits m₁ a) = decide (fits m₂ a) := by
    by_cases h : fits m₂ a <;> simp only [hp, h, decide_true, decide_false]
  let fit := decide (fits m₂ a)
  let es₁ := trace e₁ a fit
  let es₂ := trace e₂ a fit
  have hev : es₁ = es₂ := publicEvents e₁ e₂ a fit hbase hsp
  have filters : keep e₁ = keep e₂ := by
    funext q
    simp [keep, stack, image, hbase, hbytes, hsp, hbound]
  rw [hf]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change (project e₁ f₁ es₁).reads = (project e₂ f₂ es₂).reads
    rw [projectReads, projectReads, hev]
    exact publicData e₁ e₂ filters false es₂
  · change (project e₁ f₁ es₁).writes = (project e₂ f₂ es₂).writes
    rw [projectWrites, projectWrites, hev]
    exact publicData e₁ e₂ filters true es₂
  · change (project e₁ f₁ es₁).calls = (project e₂ f₂ es₂).calls
    rw [projectCalls, projectCalls]
    exact (callsNil e₁ a fit).trans (callsNil e₂ a fit).symm
  · change (project e₁ f₁ es₁).steps = (project e₂ f₂ es₂).steps
    rw [projectSteps, projectSteps, hev]

private def sampleArgs : Args := ⟨.minimal, .phase0, 0x2000000, 0x2100000⟩
private def sampleBase : Addr := 0x4784c0
private def sampleProg : Program := .ofWords sampleBase (presetWords sampleArgs.preset).toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 88 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, 0#8)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.validators)).write 1 (addr sampleArgs.size)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 88
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 32
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 88 at hi
  have hp : (sampleBase + addr i).toNat = 0x4784c0 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x4784c0 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x4784c0 from rfl, hi']
    rw [ite_eq_left (by omega : 0x4784c0 ≤ 0x4784c0 + i ∧ 0x4784c0 + i < 0x4784c0 + 88),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Addr) (hq : 0x4784c0 + 88 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, 0#8) := by
    change (if 0x4784c0 ≤ q.toNat ∧ q.toNat < 0x4784c0 + 88 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x4784c0 ≤ q.toNat ∧ q.toNat < 0x4784c0 + 88))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change entry sampleMem.read8 sampleArgs
    unfold entry Fits Apart
    decide
  · refine ⟨⟨⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      { loaded := sampleLoaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 32 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      refine ⟨?_, ?_, ?_⟩
      · intro h; change 0x4784c0 ≤ q.toNat ∧ q.toNat < 0x4784c0 + 88 at h; omega
      · intro h; change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 8 at h; omega
      · intro h; change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at h; omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x4784c0 ≤ q.toNat ∧ q.toNat < 0x4784c0 + 88 at h
      omega
    · intro q hq
      change 0x3000000 - 32 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      exact samplePerm q (by omega)
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 8 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.Proofs.ARM64.lantern_pubkey_cache_size

namespace Lantern.ARM64.lantern_pubkey_cache_size

abbrev machine := Lantern.Proofs.ARM64.lantern_pubkey_cache_size.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_pubkey_cache_size.stepBound

theorem equal : Lantern.Reference.PubkeyCacheSize.spec.Equal .arm64 stepBound machine := Lantern.Proofs.ARM64.lantern_pubkey_cache_size.equal
theorem publicTrace : Lantern.Reference.PubkeyCacheSize.spec.PublicTrace machine := Lantern.Proofs.ARM64.lantern_pubkey_cache_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.PubkeyCacheSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.ARM64.lantern_pubkey_cache_size.nonVacuity

end Lantern.ARM64.lantern_pubkey_cache_size
