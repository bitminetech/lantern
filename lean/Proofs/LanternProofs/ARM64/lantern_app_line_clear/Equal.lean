import LanternModels.ARM64.lantern_app_line_clearImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop
import LanternReference.AppLineClear

namespace Lantern.ARM64.lantern_app_line_clear

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_app_line_clear
open Lantern.Reference Lantern.Reference.AppLineClear
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 9000000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 3

private def publish : Instr := .str .X64 .xzr (.Offset (r 0) 0)

def instrs : Array Instr := #[publish, movZ 0 0, retInst]

theorem decoded (i : Fin 3) : decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 12
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} (h : Image e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 3} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < words0.size := i.isLt
  simpa only [getElem!_pos words0 i.val ix] using decoded i

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 0) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 0) 0)).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 12 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 12 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

def footprint (e : Env) (a : Args) : List Event :=
  let quiet := fun i => Event.mk (pcAt e i) e.state.sp [] none
  [⟨pcAt e 0, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩, quiet 1, quiet 2]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 3}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn instrs[i.val]! = false)
    (noCall : isCall instrs[i.val]! = false)
    (step : e.prog.evalInst instrs[i.val]! s = t)
    (observed : event instrs[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent instrs[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ machine.returned e f ∧
      spec.result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have out0 : get s0 0 = addr a.out := h.argRegs 0 (by simp [argsList])
  let post := s0.mem.write64 (addr a.out) 0
  let s1 := (s0.setMem post).advancePC
  let s2 := (put s1 0 0).advancePC
  let f := s2.setPC (ret e)
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have got0 : e.prog.evalInst instrs[0]! s0 = s1 := by
    have perm : s0.mem.canWrite (get s0 0) 8 = true := by
      rw [out0]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj =>
        (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s0 = _
    rw [storeStep _ _ perm, out0]
  have got1 : e.prog.evalInst instrs[1]! s1 = s2 := movZStep e.prog s1 0 0
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s2 i = get e.state i := by
    have hn0 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 0 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 0 at hx; omega
    have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
    simp only [s2, s1, getNext, getPutOther _ _ _ _ hn0, getMem, s0]
  have got2 : e.prog.evalInst instrs[2]! s2 = f := by
    change e.prog.evalInst retInst s2 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits 0 h.dataApart h.loaded
  have out0' : (evalAddrMode s0 (.Offset (r 0) 0)).1 = addr a.out := by
    change get s0 0 + 0 = addr a.out
    exact (BitVec.add_zero _).trans out0
  have obs0 : event instrs[0]! s0 = (footprint e a)[0]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out0', rfl⟩
  have obs1 : event instrs[1]! s1 = (footprint e a)[1]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at1
  have obs2 : event instrs[2]! s2 = (footprint e a)[2]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at2
  have w2 : DWalk e.prog e.mkEvent 0 s2 f [(footprint e a)[2]!] := by
    have one := DWalk.last (s := s2) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s2) (i := ⟨2, by decide⟩) hi hmem at2) (by decide) (by rw [got2]; exact h.running)
    rw [got2, show e.mkEvent instrs[2]! s2 = _ from (congrFun (congrFun hi.mkEvent instrs[2]!) s2).trans obs2] at one
    exact one
  have walk := one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 (by decide) (by decide) got0 obs0 _ _
    (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi hmem h.running at1 (by decide) (by decide) got1 obs1 _ _ w2)
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s2, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, ⟨hstatus, ?_⟩, ?_⟩
  · intro i lo up
    exact saved i (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · rw [length_zero]
    exact ⟨by decide, readLE_write64 e.state.mem a.out 0 he.outFits⟩
  · intro p hp
    change (e.state.mem.write64 (addr a.out) 0).read8 p = m p
    rw [read8_write64_outside _ _ he.outFits _ _ hp, h.memory]

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++ [] at h
  rw [List.append_nil] at h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (canWriteFootprint e he q hq),
    fun _ hq => (List.not_mem_nil hq).elim, fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 3, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    simp only [dataBytes, footprint, pcAt, stack, image, hb, hz, hk, hs]
  exact ⟨hd false, hd true, rfl, rfl, rfl⟩

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := AppLineClear.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 12 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, 0)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := RegFile.empty.write 0 (addr sampleArgs.out)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 12
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 12 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 12),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 12 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, 0) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 12 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 12))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change Entry sampleMem.read8 sampleArgs
    exact ⟨by decide, by unfold Fits; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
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
      have : i = 0 := by change i < 1 at hi; omega
      subst i; rfl
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 12 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro _ h; exact h.elim
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.lantern_app_line_clear
