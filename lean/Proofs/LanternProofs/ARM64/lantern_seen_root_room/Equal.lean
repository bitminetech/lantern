import LanternModels.ARM64.lantern_seen_root_roomImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop
import LanternReference.SeenRootRoom

namespace Lantern.ARM64.lantern_seen_root_room

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_seen_root_room
open Lantern.Reference Lantern.Reference.SeenRootRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 9000000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 9

private def subtract : Instr := regOp .SUB (r 3) (r 3) (r 2)
private def shift : Instr := .bitfield .W64 .UBFM (r 3) (r 3) 7 63
private def publish : Instr := .str .X64 (r 3) (.Offset (r 1) 0)

def instrs : Array Instr :=
  #[load 2 40, load 3 0, subtract, shift, load 2 48, subtract, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 9) : decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 36
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m ∧
  (∀ p, Within a.seen a.extent p → e.state.mem.canRead p 1 = true)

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 9} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < words0.size := i.isLt
  simpa only [getElem!_pos words0 i.val ix] using decoded i

private theorem shiftStep (p : Program) (s : State) :
    p.evalInst shift s = (put s 3 (get s 3 >>> (7 : Nat))).advancePC := rfl

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 1) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 1) (get s 3))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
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
  have hsize : e.prog.code.length = 36 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 36 := hsize ▸ hi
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
  let rd := fun i p => Event.mk (pcAt e i) e.state.sp [⟨false, addr p, 8⟩] none
  let quiet := fun i => Event.mk (pcAt e i) e.state.sp [] none
  [rd 0 (a.view + 40), rd 1 a.view, quiet 2, quiet 3, rd 4 (a.view + 48), quiet 5,
   ⟨pcAt e 6, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩, quiet 7, quiet 8]

private theorem entryRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {off : Nat} (hf : off + 8 ≤ viewBytes) :
    e.state.mem.canRead (addr (a.view + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _ hj => ha.2.1.readPerm _ (addr_within_sub he.viewFit hf hj))

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.1.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private theorem roomWord {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    (((addr (headersAt m a.view) - addr (rootsAt m a.view)) >>> (7 : Nat)) -
        addr (countAt m a.view)).toNat =
      room (rootsAt m a.view) (countAt m a.view) (headersAt m a.view) := by
  have h (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)
  rw [room_bv]
  · simp only [headersAt, rootsAt, countAt, h]
  · simpa only [headersAt, rootsAt, countAt, h] using he.rootsFit

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 9}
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
  have h := ha.2.1
  let s0 := e.state
  have fromArg : get s0 0 = addr a.view := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.out := h.argRegs 1 (by simp [argsList])
  let k := addr (rootsAt m a.view)
  let b := addr (headersAt m a.view)
  let n := addr (countAt m a.view)
  let val := (((b - k) >>> (7 : Nat)) - n)
  let s1 := (put s0 2 k).advancePC
  let s2 := (put s1 3 b).advancePC
  let s3 := (put s2 3 (b - k)).advancePC
  let s4 := (put s3 3 ((b - k) >>> (7 : Nat))).advancePC
  let s5 := (put s4 2 n).advancePC
  let s6 := (put s5 3 val).advancePC
  let post := s0.mem.write64 (addr a.out) val
  let s7 := (s6.setMem post).advancePC
  let s8 := (put s7 0 0).advancePC
  let f := s8.setPC (ret e)
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have at8 : s8.pc = pcAt e 8 := advancePcAt at7
  have in1 : get s1 0 + 0 = addr a.view := by
    simp (config := {decide := true}) only [s1, getNext, getPutOther, fromArg, BitVec.add_zero]
    exact BitVec.add_zero _
  have in4 : get s4 0 + 48 = addr (a.view + 48) := by
    simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getPutOther, fromArg, BitVec.ofNat_add]
    rfl
  have in0 : get s0 0 + 40 = addr (a.view + 40) := by
    simp only [fromArg, addr, BitVec.ofNat_add]
    rfl
  have got0 : e.prog.evalInst instrs[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 40) 8 = true := by
      rw [in0]
      simpa only [Nat.add_zero] using entryRead ha he (off := 40) (by decide)
    rw [show instrs[0]! = load 2 40 from rfl, loadStep _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
    rfl
  have got1 : e.prog.evalInst instrs[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 0 + 0) 8 = true := by
      rw [in1]; exact entryRead ha he (off := 0) (by decide)
    rw [show instrs[1]! = load 3 0 from rfl, loadStep _ _ _ _ perm, in1,
      show s1.mem = e.state.mem from rfl, uintRead e ha]
    rfl
  have got2 : e.prog.evalInst instrs[2]! s2 = s3 := by
    change e.prog.evalInst subtract s2 = _
    rw [subtract, subRegStep]
    simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutSame, getPutOther]
  have got3 : e.prog.evalInst instrs[3]! s3 = s4 := by
    change e.prog.evalInst shift s3 = _
    rw [shiftStep]
    simp (config := {decide := true}) only [s4, s3, getNext, getPutSame]
  have got4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    have perm : s4.mem.canRead (get s4 0 + 48) 8 = true := by
      rw [in4]; exact entryRead ha he (off := 48) (by decide)
    rw [show instrs[4]! = load 2 48 from rfl, loadStep _ _ _ _ perm, in4,
      show s4.mem = e.state.mem from rfl, uintRead e ha]
    rfl
  have got5 : e.prog.evalInst instrs[5]! s5 = s6 := by
    change e.prog.evalInst subtract s5 = _
    rw [subtract, subRegStep]
    simp (config := {decide := true}) only [s6, s5, s4, getNext, getPutSame, getPutOther, val]
  have out6 : get s6 1 = addr a.out := by
    simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getNext, getPutOther, outArg]
  have got6 : e.prog.evalInst instrs[6]! s6 = s7 := by
    have perm : s6.mem.canWrite (get s6 1) 8 = true := by
      rw [out6]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s6 = _
    rw [storeStep _ _ perm, out6]
    simp (config := {decide := true}) only [s7, s6, getNext, getPutSame, post]
    rfl
  have got7 : e.prog.evalInst instrs[7]! s7 = s8 := movZStep e.prog s7 0 0
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s8 i = get e.state i := by
    have hn0 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 0 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 0 at hx; omega
    have hn2 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 2 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 2 at hx; omega
    have hn3 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 3 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 3 at hx; omega
    have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutOther _ _ _ _ hn0,
      getPutOther _ _ _ _ hn2, getPutOther _ _ _ _ hn3, getMem, s0]
  have got8 : e.prog.evalInst instrs[8]! s8 = f := by
    change e.prog.evalInst retInst s8 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits val h.dataApart h.loaded
  have obs0 : event instrs[0]! s0 = (footprint e a)[0]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event instrs[1]! s1 = (footprint e a)[1]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at1, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in1, rfl⟩
  have obs2 : event instrs[2]! s2 = (footprint e a)[2]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at2
  have obs3 : event instrs[3]! s3 = (footprint e a)[3]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at3
  have obs4 : event instrs[4]! s4 = (footprint e a)[4]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at4, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in4, rfl⟩
  have obs5 : event instrs[5]! s5 = (footprint e a)[5]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at5
  have out6' : (evalAddrMode s6 (.Offset (r 1) 0)).1 = addr a.out := by
    change get s6 1 + 0 = addr a.out
    exact (BitVec.add_zero _).trans out6
  have obs6 : event instrs[6]! s6 = (footprint e a)[6]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at6, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out6', rfl⟩
  have obs7 : event instrs[7]! s7 = (footprint e a)[7]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at7
  have obs8 : event instrs[8]! s8 = (footprint e a)[8]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at8
  have w8 : DWalk e.prog e.mkEvent 0 s8 f [(footprint e a)[8]!] := by
    have one := DWalk.last (s := s8) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s8) (i := ⟨8, by decide⟩) hi hmem at8) (by decide) (by rw [got8]; exact h.running)
    rw [got8, show e.mkEvent instrs[8]! s8 = _ from (congrFun (congrFun hi.mkEvent instrs[8]!) s8).trans obs8] at one
    exact one
  have walk := one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 (by decide) (by decide) got0 obs0 _ _
    (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi h.loaded h.running at1 (by decide) (by decide) got1 obs1 _ _
    (one (s := s2) (t := s3) (i := ⟨2, by decide⟩) hi h.loaded h.running at2 (by decide) (by decide) got2 obs2 _ _
    (one (s := s3) (t := s4) (i := ⟨3, by decide⟩) hi h.loaded h.running at3 (by decide) (by decide) got3 obs3 _ _
    (one (s := s4) (t := s5) (i := ⟨4, by decide⟩) hi h.loaded h.running at4 (by decide) (by decide) got4 obs4 _ _
    (one (s := s5) (t := s6) (i := ⟨5, by decide⟩) hi h.loaded h.running at5 (by decide) (by decide) got5 obs5 _ _
    (one (s := s6) (t := s7) (i := ⟨6, by decide⟩) hi h.loaded h.running at6 (by decide) (by decide) got6 obs6 _ _
    (one (s := s7) (t := s8) (i := ⟨7, by decide⟩) hi hmem h.running at7 (by decide) (by decide) got7 obs7 _ _ w8)))))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s8, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  have hv : val.toNat = room (rootsAt m a.view) (countAt m a.view) (headersAt m a.view) := roomWord he
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, (result_iff he).mpr ⟨hstatus, ?_⟩, ?_⟩
  · intro i lo up
    exact saved i (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · rw [← hv]
    exact ⟨val.isLt, readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro p hp
    change (e.state.mem.write64 (addr a.out) val).read8 p = m p
    rw [read8_write64_outside _ _ he.outFits _ _ hp, h.memory]

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e a)) :
    Within a.view viewBytes q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ ([DataAccess.mk false (addr (a.view + 40)) 8, ⟨false, addr a.view, 8⟩,
    ⟨false, addr (a.view + 48), 8⟩] : List DataAccess).flatMap DataAccess.addresses at h
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have bound := List.mem_range.mp hj
  rcases hd with rfl | rfl | rfl
  · exact addr_within_sub he.viewFit (by decide : 40 + 8 ≤ viewBytes) bound
  · exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ viewBytes) bound
  · exact addr_within_sub he.viewFit (by decide : 48 + 8 ≤ viewBytes) bound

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
    fun q hq => Or.inl (canReadFootprint e he q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 9, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

abbrev ControlTrace := SeenRootRoom.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000000, 120, 0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000050 then 112 else if q = 0x2000058 then 1 else
    if (q - 0x2000000).toNat ∈ [0, 8, 24, 40, 56, 96] then 120 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 36 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 36
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 36 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 36),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 36 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 36 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 36))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change Entry sampleMem.read8 sampleArgs
    constructor
    · constructor <;> try unfold Fits
      all_goals decide +kernel
    all_goals first | rfl | (unfold Fits; decide) | (unfold Apart; decide) | decide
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
        writePerm := ?_ }, ?_⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 36 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 56 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 120 at hq
      exact (samplePerm q (by omega)).1

end Lantern.ARM64.lantern_seen_root_room
