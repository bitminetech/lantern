import LanternReference.E1Close
import LanternModels.ARM64.lantern_e1_closeImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.E1Close

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Close
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7


abbrev words := lantern_e1_close.words0


private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r 1) off)

def instrs : Array Instr :=
  #[readField 9 0 0, immOp .SUB 9 9 24, movZ 10 24, publish 10 0,
    publish 9 8, movZ 0 0, retInst]

theorem decoded (i : Fin 7) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 28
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 7} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readField dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readField, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 1 + off) 8 = true) :
    p.evalInst (publish src off) s =
      (s.setMem (s.mem.write64 (get s 1 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + off) 8 = true at hc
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
  have hsize : e.prog.code.length = 28 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 28 := hsize ▸ hi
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
  [rd 0 (a.view+0), quiet 1, quiet 2, ⟨pcAt e 3, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩,
    ⟨pcAt e 4, e.state.sp, [⟨true, addr (a.out+8), 8⟩], none⟩, quiet 5, quiet 6]


private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 7}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs)[i.val]! = false)
    (noCall : isCall (instrs)[i.val]! = false)
    (step : e.prog.evalInst (instrs)[i.val]! s = t)
    (observed : event (instrs)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ (machine).returned e f ∧
      spec.result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have fromArg : get s0 0 = addr a.view := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.out := h.argRegs 1 (by simp [argsList])
  let base := addr (u64At m a.view)
  let val := addr (room m a)
  let s1 := (put s0 9 base).advancePC
  let s2 := (put s1 9 val).advancePC
  let s3 := (put s2 10 24).advancePC
  let mid := s0.mem.write64 (addr a.out) 24
  let s4 := (s3.setMem mid).advancePC
  let post := mid.write64 (addr (a.out+8)) val
  let s5 := (s4.setMem post).advancePC
  let s6 := (put s5 0 0).advancePC
  let f := s6.setPC (ret e)
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have in0 : get s0 0 + 0 = addr (a.view + 0) := by
    simp (config := {decide := true}) only [getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got0 : e.prog.evalInst (instrs)[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 0) 8 = true := by
      rw [in0]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 8) hj))
    rw [show instrs[0]! = readField 9 0 0 from rfl, loadField _ _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have got1 : e.prog.evalInst (instrs)[1]! s1 = s2 := by
    change e.prog.evalInst (immOp .SUB 9 9 24) s1 = _
    have eq (v : State) : e.prog.evalInst (immOp .SUB 9 9 24) v =
        (put v 9 (get v 9 + (-24#64))).advancePC := by
      simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg]
      have sub := subResult (get v 9) (24 : BitVec 64)
      change (AddWithCarry64 (get v 9) 18446744073709551591#64 true).1 = _ at sub
      rw [BitVec.sub_eq_add_neg] at sub
      rw [sub]; rfl
    rw [eq, show get s1 9 = addr (u64At m a.view) from rfl, lengthEq he]
  have got2 : e.prog.evalInst (instrs)[2]! s2 = s3 := movZStep e.prog s2 10 24
  have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
  have out3 : get s3 1 + 0 = addr a.out := by
    simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,outArg]
    exact BitVec.add_zero _
  have out4 : get s4 1 + 8 = addr (a.out+8) := by
    simp only [s4,getNext,getMem]
    have ho : get s3 1 = addr a.out := (BitVec.add_zero _).symm.trans out3
    rw [ho]; exact (BitVec.ofNat_add ..).symm
  have got3 : e.prog.evalInst (instrs)[3]! s3 = s4 := by
    have perm : s3.mem.canWrite (get s3 1 + 0) 8 = true := by
      rw [out3]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 16) hj)).2)
    change e.prog.evalInst (publish 10 0) s3 = _
    rw [storeStep _ _ _ _ perm,out3]
    simp only [s3,getNext,getPutSame _ 10 _ (by decide)]
    rfl
  have got4 : e.prog.evalInst (instrs)[4]! s4 = s5 := by
    have perm : s4.mem.canWrite (get s4 1 + 8) 8 = true := by
      rw [out4]
      change mid.canWrite _ _ = _
      simp only [mid, Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 8 + 8 ≤ 16) hj)).2)
    change e.prog.evalInst (publish 9 8) s4 = _
    rw [storeStep _ _ _ _ perm,out4]
    simp (config := {decide := true}) only [s4,s3,s2,getNext,getMem,getPutOther,getPutSame]
    rfl
  have got5 : e.prog.evalInst (instrs)[5]! s5 = s6 := movZStep e.prog s5 0 0
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s6 i = get e.state i := by
    have hn0 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 0 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 0 at hx; omega
    have hn9 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 9 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 9 at hx; omega
    have hn10 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 10 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 10 at hx; omega
    have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
    simp only [s6, s5, s4, s3, s2, s1, getNext, getPutOther _ _ _ _ hn0,
      getPutOther _ _ _ _ hn9, getPutOther _ _ _ _ hn10, getMem, s0]
  have got6 : e.prog.evalInst (instrs)[6]! s6 = f := by
    change e.prog.evalInst retInst s6 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have hmid : e.prog.CodeLoaded mid := codeAfterStore hi he.first 24
    (fun q hq => h.dataApart q (left (a := a) hq)) h.loaded
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.second val
    (fun q hq => h.dataApart q (right (a := a) hq)) hmid
  have obs0 : event (instrs)[0]! s0 = (footprint e a)[0]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event (instrs)[1]! s1 = (footprint e a)[1]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at1
  have obs2 : event (instrs)[2]! s2 = (footprint e a)[2]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at2
  have obs3 : event (instrs)[3]! s3 = (footprint e a)[3]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at3, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out3, rfl⟩
  have obs4 : event (instrs)[4]! s4 = (footprint e a)[4]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at4, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out4, rfl⟩
  have obs5 : event (instrs)[5]! s5 = (footprint e a)[5]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at5
  have obs6 : event (instrs)[6]! s6 = (footprint e a)[6]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at6
  have w6 : DWalk e.prog e.mkEvent 0 s6 f [(footprint e a)[6]!] := by
    have one := DWalk.last (s := s6) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s6) (i := ⟨6, by decide⟩) hi hmem at6) (by rfl) (by rw [got6]; exact h.running)
    rw [got6, show e.mkEvent (instrs)[6]! s6 = _ from (congrFun (congrFun hi.mkEvent (instrs)[6]!) s6).trans obs6] at one
    exact one
  have walk := one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 (by rfl) (by rfl) got0 obs0 _ _
    (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi h.loaded h.running at1 (by rfl) (by rfl) got1 obs1 _ _
    (one (s := s2) (t := s3) (i := ⟨2, by decide⟩) hi h.loaded h.running at2 (by rfl) (by rfl) got2 obs2 _ _
    (one (s := s3) (t := s4) (i := ⟨3, by decide⟩) hi h.loaded h.running at3 (by rfl) (by rfl) got3 obs3 _ _
    (one (s := s4) (t := s5) (i := ⟨4, by decide⟩) hi hmid h.running at4 (by rfl) (by rfl) got4 obs4 _ _
    (one (s := s5) (t := s6) (i := ⟨5, by decide⟩) hi hmem h.running at5 (by rfl) (by rfl) got5 obs5 _ _ w6)))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s6, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  have hv : val.toNat = room m a := by
    rw [show val = addr (room m a) from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lengthBound m a)]
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, ⟨hstatus, ?_, ?_⟩, ?_⟩
  · intro i lo up
    change get f i = get e.state i
    rw [show f = s6.setPC (ret e) from rfl, getPc]
    exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
  · change get f 18 = get e.state 18
    rw [show f = s6.setPC (ret e) from rfl, getPc]
    exact saved 18 (by decide) (by decide)
  · rw [ref_eq]
    exact retained (a := a) (before := mid.read8) he.first
      ⟨by change 24 < 2^64; decide,readLE_write64 e.state.mem a.out 24 he.first⟩
      (read8_write64_outside mid _ he.second val)
  · rw [ref_eq]
    change HoldsU64 post.read8 (a.out+8) (room m a)
    rw [← hv]
    exact ⟨val.isLt, readLE_write64 mid _ val he.second⟩
  · intro p hp
    change (mid.write64 (addr (a.out+8)) val).read8 p = m p
    rw [read8_write64_outside _ _ he.second _ _ (fun hx => hp (right (a := a) hx))]
    change (e.state.mem.write64 (addr a.out) 24).read8 p = m p
    rw [read8_write64_outside _ _ he.first _ _ (fun hx => hp (left (a := a) hx)), h.memory]

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e a)) :
    Within a.view 8 q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++ [] at h
  rw [List.append_nil] at h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e a)) :
    Within a.out 16 q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++
    (DataAccess.mk true (addr (a.out+8)) 8).addresses ++ [] at h
  simp only [List.mem_append,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.outFits (by decide : 0+8 ≤ 16) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.outFits (by decide : 8+8 ≤ 16) (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (canWriteFootprint e he q hq),
    fun q hq => Or.inl (canReadFootprint e he q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 7, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem publicTrace : spec.PublicTrace (machine) := by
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

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.E1Close.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 28 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 28
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 28 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 28),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 28 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 28 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 28))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sampleLoaded)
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
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 28 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.E1Close
