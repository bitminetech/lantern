import LanternProofs.RISCV64.lantern_pubkey_cache_size.Replay
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_pubkey_cache_size
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 11000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private def keep (e : Env) (p : Addr) := !decide (stack e p) && !decide (image e p)

private theorem frameFiltered (e : Env) (hbound : e.bound = 32)
    (hwin : 0x80000000 + 32 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000)
    (hal : (e.cpu.reg 2).toNat % 16 = 0) (w : Bool) :
    (DataAccess.addresses ⟨w, frameSlot e.cpu, 8⟩).filter (keep e) = [] := by
  obtain ⟨_, _, hfit, hstack⟩ := frameFacts hbound hwin hal
  rw [List.filter_eq_nil_iff]
  intro p hp
  change p ∈ (List.range 8).map (fun j => frameSlot e.cpu + addr j) at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  simp [keep, hstack _ (addressIn hfit (List.mem_range.mp hj))]

private theorem readAddrs (e : Env) (a : Args) (b : Bool) :
    (((events e a b).flatMap Event.accesses).filter fun a => a.write == false).flatMap DataAccess.addresses =
      DataAccess.addresses ⟨false, addr a.validators, 8⟩ ++ DataAccess.addresses ⟨false, frameSlot e.cpu, 8⟩ := by
  cases b <;> rfl

private theorem writeAddrs (e : Env) (a : Args) (b : Bool) :
    (((events e a b).flatMap Event.accesses).filter fun a => a.write == true).flatMap DataAccess.addresses =
      DataAccess.addresses ⟨true, frameSlot e.cpu, 8⟩ ++
        if b then DataAccess.addresses ⟨true, addr a.size, 8⟩ else [] := by
  cases b <;> rfl

private theorem readBytes (e : Env) (a : Args) (b : Bool) (hbound : e.bound = 32)
    (hwin : 0x80000000 + 32 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000)
    (hal : (e.cpu.reg 2).toNat % 16 = 0) :
    dataBytes e false (events e a b) = (DataAccess.addresses ⟨false, addr a.validators, 8⟩).filter (keep e) := by
  change ( _ : List Addr).filter (keep e) = _
  rw [readAddrs, List.filter_append, frameFiltered e hbound hwin hal false, List.append_nil]

private theorem writeBytes (e : Env) (a : Args) (b : Bool) (hbound : e.bound = 32)
    (hwin : 0x80000000 + 32 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000)
    (hal : (e.cpu.reg 2).toNat % 16 = 0) :
    dataBytes e true (events e a b) =
      if b then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (keep e) else [] := by
  change ( _ : List Addr).filter (keep e) = _
  rw [writeAddrs, List.filter_append, frameFiltered e hbound hwin hal true, List.nil_append]
  cases b <;> rfl

private theorem called (e : Env) (a : Args) (b : Bool) : calls e (events e a b) = [] := by
  cases b <;> rfl

private theorem bounded (e : Env) (a : Args) (b : Bool) : stackUse e (events e a b) ≤ 32 := by
  have h32 : e.cpu.reg 2 - frameSp e.cpu = 32#64 := by unfold frameSp; bv_omega
  cases b <;>
    simp only [stackUse, events, headEvents, tailEvents, evt, Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Event.sp, BitVec.sub_self, h32] <;> decide

private theorem inside {e : Env} {base : Nat} {w : Bool} {p : Addr} (hf : Fits base 8)
    (h : p ∈ (DataAccess.addresses ⟨w, addr base, 8⟩).filter (keep e)) : Within base 8 p := by
  have hp := (List.mem_filter.mp h).1
  change p ∈ (List.range 8).map (fun j => addr base + addr j) at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  exact wordIn hf (List.mem_range.mp hj)

private theorem expectedRun (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (r : Replay e m a)
    {f : Final} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e a (decide (fits m a))) := by
  obtain ⟨es, hw, rfl⟩ := h
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, he⟩ := GenericSailWalk.unique hw r.walk
  have hh : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hh, by rw [hh, he]⟩

private theorem projectedResult (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.cpu.reg 10).toNat r.final.cpu.mem := by
  obtain ⟨_, _, hfit, hs⟩ := frameFacts ha.2.stackBound ha.2.stackRAM ha.2.spAligned
  rw [result_iff]
  change if fits m a then _ else _
  rw [r.status, r.memory]
  by_cases h : fits m a
  · simp only [h, ite_true]
    have hs' := (exactSize_lt_iff _ _).2 h
    refine ⟨rfl, hs', ?_⟩
    rw [u64At_store64Mem _ _ _ he.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs']
  · simp only [h, ite_false]
    refine ⟨rfl, fun q hq => ?_⟩
    unfold frameMem
    rw [← show addr (frameSlot e.cpu).toNat = frameSlot e.cpu by simp [addr],
      store64Mem_outside _ _ _ hfit _ (fun ht => (ha.2.stackApart q (hs _ ht)).2.2 hq), ha.2.memory]

private theorem unchanged (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (q : Addr) (hq : ¬writable m a q)
    (hstack : ¬stack e q) : r.final.cpu.mem q = m q := by
  have hv := ha.2
  obtain ⟨_, _, hfit, hs⟩ := frameFacts hv.stackBound hv.stackRAM hv.spAligned
  have hframe : frameMem e.cpu q = m q := by
    unfold frameMem
    rw [← show addr (frameSlot e.cpu).toNat = frameSlot e.cpu by simp [addr],
      store64Mem_outside _ _ _ hfit _ (fun hq => hstack (hs q hq)), hv.memory]
  rw [r.memory]
  by_cases h : fits m a
  · rw [ite_eq_left h, store64Mem_outside _ _ _ he.2.2.2.1 _ hq, hframe]
  · rw [ite_eq_right h, hframe]

private theorem assemble (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (hr : result m a run.status run.after)
    (hw : ∀ p ∈ run.writes, writable m a p)
    (hd : ∀ p ∈ run.reads, readable m a p)
    (hm : ∀ p, ¬writable m a p → ¬stack e p → run.after p = m p)
    (hc : run.calls = []) (he : run.effects = []) (hb : run.stack ≤ 32) (hn : run.steps ≤ 22) :
    spec.Guarantees .riscv64 stepBound (stack e) m a run := by
  refine ⟨hr, fun p h => Or.inl (hw p h), fun p h => Or.inl (hd p h),
    fun p hw' _ hst => hm p hw' hst, fun _ _ h => h.elim, fun _ => he, ?_, hb, hn, he⟩
  intro c h
  rw [hc] at h
  exact (List.not_mem_nil h).elim

private theorem projectStatus (e : Env) (f : CPU) (es : List Event) :
    (project e f es).status = (f.reg 10).toNat := rfl

private theorem projectAfter (e : Env) (f : CPU) (es : List Event) :
    (project e f es).after = f.mem := rfl

private theorem projectWrites (e : Env) (f : CPU) (es : List Event) :
    (project e f es).writes = dataBytes e true es := rfl

private theorem projectReads (e : Env) (f : CPU) (es : List Event) :
    (project e f es).reads = dataBytes e false es := rfl

private theorem projectCalls (e : Env) (f : CPU) (es : List Event) :
    (project e f es).calls = calls e es := rfl

private theorem projectStack (e : Env) (f : CPU) (es : List Event) :
    (project e f es).stack = stackUse e es := rfl

private theorem projectSteps (e : Env) (f : CPU) (es : List Event) :
    (project e f es).steps = es.length := rfl

private theorem stepCount (e : Env) (a : Args) (fit : Bool) : (events e a fit).length ≤ 22 := by
  cases fit <;> simp [events, headEvents, tailEvents]

private theorem promised (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e a (decide (fits m a)))) := by
  have hv := ha.2
  let fit := decide (fits m a)
  let es := events e a fit
  let run := project e r.final.cpu es
  have hcalls : run.calls = [] := (projectCalls e r.final.cpu es).trans (called e a fit)
  have hstack : run.stack ≤ 32 := by rw [show run.stack = _ from projectStack e r.final.cpu es]; exact bounded e a fit
  have hsteps : run.steps ≤ 22 := by rw [show run.steps = _ from projectSteps e r.final.cpu es]; exact stepCount e a fit
  change spec.Guarantees .riscv64 stepBound (stack e) m a run
  apply assemble e m a run ?_ ?_ ?_ ?_ hcalls rfl hstack hsteps
  · rw [show run.status = _ from projectStatus e r.final.cpu es, show run.after = _ from projectAfter e r.final.cpu es]
    exact projectedResult e m a he ha r
  · rw [show run.writes = _ from projectWrites e r.final.cpu es]
    intro q hq
    change q ∈ dataBytes e true (events e a fit) at hq
    rw [writeBytes e a fit hv.stackBound hv.stackRAM hv.spAligned] at hq
    by_cases h : fits m a
    · have hfit : fit = true := decide_eq_true h
      rw [hfit] at hq
      exact inside he.2.2.2.1 hq
    · have hfit : fit = false := decide_eq_false_iff_not.mpr h
      rw [hfit] at hq
      exact (List.not_mem_nil hq).elim
  · rw [show run.reads = _ from projectReads e r.final.cpu es]
    intro q hq
    change q ∈ dataBytes e false (events e a fit) at hq
    rw [readBytes e a fit hv.stackBound hv.stackRAM hv.spAligned] at hq
    exact inside he.2.1 hq
  · rw [show run.after = _ from projectAfter e r.final.cpu es]
    exact unchanged e m a he ha r

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨r⟩ := replay e m a ha he
  let es := events e a (decide (fits m a))
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hr
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hr
  exact ⟨hrun.symm ▸ promised e m a he ha r, hf.symm ▸ r.ret⟩

theorem publicEvents (e₁ e₂ : Env) (a : Args) (b : Bool) (hbase : e₁.base = e₂.base)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) : events e₁ a b = events e₂ a b := by
  have hlow : frameSp e₁.cpu = frameSp e₂.cpu := by
    unfold frameSp
    rw [hsp]
  have hslot : frameSlot e₁.cpu = frameSlot e₂.cpu := by simp [frameSlot, hlow]
  simp only [events, headEvents, tailEvents, evt, hbase, hsp, hlow, hslot]

private theorem publicData (e₁ e₂ : Env) (h : keep e₁ = keep e₂)
    (write : Bool) (es : List Event) : dataBytes e₁ write es = dataBytes e₂ write es := by
  unfold dataBytes
  change List.filter (keep e₁) _ = List.filter (keep e₂) _
  rw [h]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    apply hmem
    · change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact wordIn he₁.2.1 hj
    · exact not_false
  obtain ⟨hbase, hbytes, _, hbound, _, _, hsp, _⟩ := hpub
  have hp : fits m₁ a = fits m₂ a := congrArg (fun n => n ≤ maxValidators a.preset) hn
  have hf : decide (fits m₁ a) = decide (fits m₂ a) := by
    by_cases h : fits m₂ a <;> simp only [hp, h, decide_true, decide_false]
  let fit := decide (fits m₂ a)
  let es₁ := events e₁ a fit
  let es₂ := events e₂ a fit
  have hev : es₁ = es₂ := publicEvents e₁ e₂ a fit hbase hsp
  have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
  have filters : keep e₁ = keep e₂ := by
    funext q
    simp [keep, stack, image, hbase, hbytes, hsp', hbound]
  rw [hf]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change (project e₁ rep₁.final.cpu es₁).reads = (project e₂ rep₂.final.cpu es₂).reads
    rw [projectReads e₁ _ es₁, projectReads e₂ _ es₂, hev]
    exact publicData e₁ e₂ filters false es₂
  · change (project e₁ rep₁.final.cpu es₁).writes = (project e₂ rep₂.final.cpu es₂).writes
    rw [projectWrites e₁ _ es₁, projectWrites e₂ _ es₂, hev]
    exact publicData e₁ e₂ filters true es₂
  · change (project e₁ rep₁.final.cpu es₁).calls = (project e₂ rep₂.final.cpu es₂).calls
    rw [projectCalls e₁ _ es₁, projectCalls e₂ _ es₂]
    exact (called e₁ a fit).trans (called e₂ a fit).symm
  · change (project e₁ rep₁.final.cpu es₁).steps = (project e₂ rep₂.final.cpu es₂).steps
    rw [projectSteps e₁ _ es₁, projectSteps e₂ _ es₂, hev]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

-- The minimal Linux Phase0 body is mapped at its exact executable-image offset
-- relative to the scalar board's ordinary RAM start.
private def base : Addr := 0x801723e0
private def wArgs : Args := ⟨.minimal, .phase0, 0x80172440, 0x80172450⟩
private def wMemory : Memory := fun p =>
  if 0x801723e0 ≤ p.toNat ∧ p.toNat < 0x801723e0 + 76 then linkedByte .minimal (p.toNat - 0x801723e0)
  else 0
private def wAddresses : List Nat := List.range' 0x801723e0 (0x80172480 - 0x801723e0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x801723e0 ≤ p.toNat ∧ p.toNat + n ≤ 0x80172480)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80172490 else if i = 2 then 0x80172480
    else if i = 10 then addr wArgs.validators else if i = 11 then addr wArgs.size else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit base wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 76
  entryOffset := 0
  bound := 32
  calleeName := fun _ => ""
  view := Agrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := Placed wPerm .minimal base wMemory
  imageRead := ∀ q, Within base.toNat 76 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 76 q) : wPerm q 1 = true := by
  change 0x801723e0 ≤ q.toNat ∧ q.toNat < 0x801723e0 + 76 at hq
  exact decide_eq_true (by change 0x801723e0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80172480; omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm wMemory wSail := by
    intro p hp
    have hrange : 0x801723e0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80172480 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x801723e0, by omega, by omega⟩
    have hkv : (p.toNat, wMemory p) ∈ wAddresses.map (fun q => (q, wMemory (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, wMemory (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change wRam[p.toNat]? = some (wMemory p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : BytesLoaded .minimal base wMemory := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x801723e0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x801723e0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x801723e0 + i < 0x801723e0 + 76 by omega]
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart
    decide
  · refine ⟨⟨⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree wCpu _, hram⟩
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
        writePerm := ?_ }⟩
    · have h : 0x801723e0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80172480 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80172480 - 32 ≤ q.toNat ∧ q.toNat < 0x80172480 at hq
      refine ⟨?_, ?_, ?_⟩
      · intro h; change 0x801723e0 ≤ q.toNat ∧ q.toNat < 0x801723e0 + 76 at h; omega
      · intro h; change 0x80172440 ≤ q.toNat ∧ q.toNat < 0x80172440 + 8 at h; omega
      · intro h; change 0x80172450 ≤ q.toNat ∧ q.toNat < 0x80172450 + 8 at h; omega
    · intro q hq h
      change 0x80172450 ≤ q.toNat ∧ q.toNat < 0x80172450 + 8 at hq
      change 0x801723e0 ≤ q.toNat ∧ q.toNat < 0x801723e0 + 76 at h
      omega
    · intro q hq
      change 0x80172480 - 32 ≤ q.toNat ∧ q.toNat < 0x80172480 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x801723e0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80172480; omega)
      exact ⟨h, h⟩
    · intro q hq
      change 0x80172440 ≤ q.toNat ∧ q.toNat < 0x80172440 + 8 at hq
      exact decide_eq_true (by change 0x801723e0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80172480; omega)
    · intro q hq
      change 0x80172450 ≤ q.toNat ∧ q.toNat < 0x80172450 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x801723e0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80172480; omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

namespace Lantern.RISCV64.lantern_pubkey_cache_size

abbrev machine := Lantern.Proofs.RISCV64.lantern_pubkey_cache_size.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_pubkey_cache_size.stepBound

theorem equal : Lantern.Reference.PubkeyCacheSize.spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_pubkey_cache_size.equal
theorem publicTrace : Lantern.Reference.PubkeyCacheSize.spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_pubkey_cache_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.PubkeyCacheSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.RISCV64.lantern_pubkey_cache_size.nonVacuity

end Lantern.RISCV64.lantern_pubkey_cache_size
