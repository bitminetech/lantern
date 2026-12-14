import LanternReference.ProduceRoom
import LanternModels.ARM64.lantern_produce_roomImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProduceRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10


abbrev words := lantern_produce_room.words0


private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

def instrs : Array Instr :=
  #[readField 16 1 0, readField 1 1 8, readField 17 0 0, movZ 0 1,
    regOp .ADDS (r 16) (r 16) (r 1), .bCond .CS 16, regOp .SUBS .xzr (r 17) (r 16),
    .bCond .CC 8, movZ 0 0, retInst]

theorem decoded (i : Fin 10) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 40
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 10} (pc : s.pc = pcAt e i.val) :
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

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 10}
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

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]


private theorem carry (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x y false).2 = decide (x+y < y) := by
  simp only [ConditionHolds,AddWithCarry64, Bool.false_eq_true,ite_false]
  rw [BitVec.msb_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_zero]
  omega

private theorem addStep (p : Program) (s : State) :
    p.evalInst (regOp .ADDS (r 16) (r 16) (r 1)) s =
      ((put s 16 (get s 16 + get s 1)).setPState
        (AddWithCarry64 (get s 16) (get s 1) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addWithCarry64_false_res]

def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.state.sp,[],none⟩

def events (e : Env) (a : Args) (route : Path) : List Event :=
  rd e 0 a.span :: rd e 1 (a.span+8) :: rd e 2 a.cap :: quiet e 3 :: quiet e 4 :: quiet e 5 ::
    match route with
    | .wrap => [quiet e 9]
    | .short => [quiet e 6,quiet e 7,quiet e 9]
    | .fits => [quiet e 6,quiet e 7,quiet e 8,quiet e 9]

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (path m a)

private theorem finish {e : Env} {s : State} (hi : Image e)
    (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running) (pc : s.pc = pcAt e 9)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j : Nat, 18 ≤ j → j ≤ 30 → get s j = get e.state j) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f [quiet e 9] ∧ machine.returned e f ∧
      get f 0 = get s 0 ∧ f.mem = s.mem := by
  let f := s.setPC (ret e)
  have go : e.prog.evalInst instrs[9]! s = f := by
    change e.prog.evalInst retInst s = _
    rw [retStep,saved 30 (by decide) (by decide)]; rfl
  have hw := DWalk.last (s := s) (prog := e.prog) (mkEv := e.mkEvent) hr
    (fetch (i := ⟨9,by decide⟩) hi hc pc) (by rfl) (by rw [go]; exact hr)
  have ev : e.mkEvent instrs[9]! s = quiet e 9 := by
    rw [hi.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩
  rw [go,ev] at hw
  refine ⟨f,hw,⟨⟨rfl,sp,?_,?_⟩,fp⟩,rfl,rfl⟩
  · intro i lo up
    exact saved i (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) ∧ machine.returned e f ∧
      (get f 0).toNat = ref m a ∧ f.mem = e.state.mem := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have capArg : get s0 0 = addr a.cap := h.argRegs 0 (by simp [argsList])
  have spanArg : get s0 1 = addr a.span := h.argRegs 1 (by simp [argsList])
  let x := pos m a
  let y := len m a
  let z := bound m a
  let s1 := (put s0 16 x).advancePC
  let s2 := (put s1 1 y).advancePC
  let s3 := (put s2 17 z).advancePC
  let s4 := (put s3 0 1).advancePC
  let s5 := ((put s4 16 (x+y)).setPState (AddWithCarry64 x y false).2).advancePC
  let s6 := s5.advancePC
  let s7 := (s6.setPState (AddWithCarry64 z (~~~(x+y)) true).2).advancePC
  let s8 := s7.advancePC
  let s9 := (put s8 0 0).advancePC
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have at8 : s8.pc = pcAt e 8 := advancePcAt at7
  have at9 : s9.pc = pcAt e 9 := advancePcAt at8
  have in0 : get s0 1 + 0 = addr (a.span) := by
    simp (config := {decide := true}) only [getNext,getPutOther,spanArg]
    exact BitVec.add_zero _
  have got0 : e.prog.evalInst instrs[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 1 + 0) 8 = true := by
      rw [in0]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr
        (addr_within_sub he.spanFits (by decide : 0+8 ≤ 16) hj)))
    change e.prog.evalInst (readField 16 1 0) s0 = _
    rw [loadField _ _ _ _ _ perm,in0,show s0.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f0 : Fragment e s0 (s1) (rd e 0 (a.span)) :=
    one (s := s0) (i := ⟨0,by decide⟩) hi h.loaded h.running at0 rfl rfl got0
      (Event.mk.injEq .. |>.mpr ⟨at0,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in0,rfl⟩)
  have in1 : get s1 1 + 8 = addr (a.span+8) := by
    simp (config := {decide := true}) only [s1,getNext,getPutOther,spanArg]
    exact (BitVec.ofNat_add ..).symm
  have got1 : e.prog.evalInst instrs[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 1 + 8) 8 = true := by
      rw [in1]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr
        (addr_within_sub he.spanFits (by decide : 8+8 ≤ 16) hj)))
    change e.prog.evalInst (readField 1 1 8) s1 = _
    rw [loadField _ _ _ _ _ perm,in1,show s1.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f1 : Fragment e s1 (s2) (rd e 1 (a.span+8)) :=
    one (s := s1) (i := ⟨1,by decide⟩) hi h.loaded h.running at1 rfl rfl got1
      (Event.mk.injEq .. |>.mpr ⟨at1,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in1,rfl⟩)
  have in2 : get s2 0 + 0 = addr (a.cap) := by
    simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,capArg]
    exact BitVec.add_zero _
  have got2 : e.prog.evalInst instrs[2]! s2 = s3 := by
    have perm : s2.mem.canRead (get s2 0 + 0) 8 = true := by
      rw [in2]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.capFit (by decide : 0+8 ≤ 8) hj)))
    change e.prog.evalInst (readField 17 0 0) s2 = _
    rw [loadField _ _ _ _ _ perm,in2,show s2.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f2 : Fragment e s2 (s3) (rd e 2 (a.cap)) :=
    one (s := s2) (i := ⟨2,by decide⟩) hi h.loaded h.running at2 rfl rfl got2
      (Event.mk.injEq .. |>.mpr ⟨at2,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in2,rfl⟩)
  have f3 : Fragment e s3 (s4) (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) hi h.loaded h.running at3 rfl rfl (movZStep e.prog s3 0 1)
      (Event.mk.injEq .. |>.mpr ⟨at3,rfl,rfl,rfl⟩)
  have got4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    change e.prog.evalInst (regOp .ADDS (r 16) (r 16) (r 1)) s4 = _
    rw [addStep]
    simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPutSame,getPutOther]
  have f4 : Fragment e s4 (s5) (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) hi h.loaded h.running at4 rfl rfl got4
      (Event.mk.injEq .. |>.mpr ⟨at4,rfl,rfl,rfl⟩)
  have got5 : e.prog.evalInst instrs[5]! s5 =
      if x+y < y then s5.setPC (s5.pc+16) else s6 := by
    change (if ConditionHolds .CS (AddWithCarry64 x y false).2 then _ else _) = _
    simp only [carry, decide_eq_true_eq] <;> rfl
  have f5 : Fragment e s5 (if x+y < y then s5.setPC (s5.pc+16) else s6) (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) hi h.loaded h.running at5 rfl rfl got5
      (Event.mk.injEq .. |>.mpr ⟨at5,rfl,rfl,rfl⟩)
  have got6 : e.prog.evalInst instrs[6]! s6 = s7 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 17) (r 16)) s6 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,getPS,getNext,getPutSame,getPutOther]
  have f6 : Fragment e s6 (s7) (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) hi h.loaded h.running at6 rfl rfl got6
      (Event.mk.injEq .. |>.mpr ⟨at6,rfl,rfl,rfl⟩)
  have got7 : e.prog.evalInst instrs[7]! s7 =
      if z < x+y then s7.setPC (s7.pc+8) else s8 := by
    change (if ConditionHolds .CC (AddWithCarry64 z (~~~(x+y)) true).2 then _ else _) = _
    simp only [condCC, decide_eq_true_eq] <;> rfl
  have f7 : Fragment e s7 (if z < x+y then s7.setPC (s7.pc+8) else s8) (quiet e 7) :=
    one (s := s7) (i := ⟨7,by decide⟩) hi h.loaded h.running at7 rfl rfl got7
      (Event.mk.injEq .. |>.mpr ⟨at7,rfl,rfl,rfl⟩)
  have f8 : Fragment e s8 (s9) (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) hi h.loaded h.running at8 rfl rfl (movZStep e.prog s8 0 0)
      (Event.mk.injEq .. |>.mpr ⟨at8,rfl,rfl,rfl⟩)
  have save5 (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get s5 j = get e.state j := by
    simp only [s5,s4,s3,s2,s1,s0,getNext,getPS,
      getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 1 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 16 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 17 < 18))]
  have save7 (j : Nat) : get s7 j = get s5 j := by
    simp only [s7,s6,getNext,getPS]
  have save9 (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get s9 j = get e.state j := by
    simp only [s9,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    simp only [s8,getNext,save7,save5 j lo up]
  have status : get s5 0 = 1 := by
    simp (config := {decide := true}) only [s5,s4,getNext,getPS,getPutOther,getPutSame]
  rw [status_eq]
  unfold footprint path
  by_cases wrap : x+y < y
  · rw [ite_eq_left wrap] at f5 ⊢
    obtain ⟨f,hw,retOk,val,mem⟩ := finish (s := s5.setPC (s5.pc+16)) hi h.loaded h.running (pcForward at5 16 rfl) rfl rfl (fun j lo up => by rw [getPc]; exact save5 j lo up)
    refine ⟨f,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ hw)))))),retOk,?_,mem⟩
    rw [val]
    rw [getPc,status]; rfl
  rw [ite_eq_right wrap] at f5 ⊢
  by_cases short : z < x+y
  · rw [ite_eq_left short] at f7 ⊢
    obtain ⟨f,hw,retOk,val,mem⟩ := finish (s := s7.setPC (s7.pc+8)) hi h.loaded h.running (pcForward at7 8 rfl) rfl rfl (fun j lo up => by rw [getPc,save7]; exact save5 j lo up)
    refine ⟨f,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ hw)))))))),retOk,?_,mem⟩
    rw [val]
    rw [getPc,save7,status]; rfl
  · rw [ite_eq_right short] at f7 ⊢
    obtain ⟨f,hw,retOk,val,mem⟩ := finish (s := s9) hi h.loaded h.running at9 rfl rfl save9
    refine ⟨f,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ hw))))))))),retOk,?_,mem⟩
    rw [val]
    simp only [s9,getNext,getPutSame _ 0 _ (by decide)]
    rfl

attribute [local irreducible] footprint

private structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  reads : l.flatMap Event.accesses = [⟨false,addr a.span,8⟩,⟨false,addr (a.span+8),8⟩,⟨false,addr a.cap,8⟩]
  steps : l.length ≤ 10

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    Safe e a (footprint e m a) := by
  unfold footprint
  cases path m a <;> refine ⟨?_,rfl,rfl,by simp [events]⟩ <;> intro ev hv <;>
    simp only [events,List.mem_cons,List.not_mem_nil,or_false] at hv <;>
    repeat' first | rfl | rcases hv with rfl | hv

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    w = false ∧ spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [(safety e m a).reads] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  · exact ⟨(beq_iff_eq.mp hw).symm,Or.inr (addr_within_sub he.spanFits (by decide : 0+8 ≤ 16) (List.mem_range.mp hj))⟩
  · exact ⟨(beq_iff_eq.mp hw).symm,Or.inr (addr_within_sub he.spanFits (by decide : 8+8 ≤ 16) (List.mem_range.mp hj))⟩
  · exact ⟨(beq_iff_eq.mp hw).symm,Or.inl (addr_within_sub he.capFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t,walk,retOk,status,mem⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e m a), footprint e m a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  have kept : f.mem.read8 = m := by rw [mem]; exact funext ha.2.memory
  have safeRun := safety e m a
  refine ⟨⟨⟨status,kept⟩, ?_, ?_, fun q _ _ _ => congrFun kept q,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, safeRun.steps, rfl⟩, retOk⟩
  · intro q hq
    exact Bool.noConfusion (access (e := e) he true q hq).1
  · intro q hq
    exact Or.inl (access (e := e) he false q hq).2
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    rw [safeRun.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ safeRun.sp)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  unfold footprint
  rw [samePath he hm]
  cases path m₂ a <;> simp only [events,rd,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,(safety e₁ m₁ a).silent.trans (safety e₂ m₂ a).silent.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.ProduceRoom.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 40 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.cap)).write 1 (addr sampleArgs.span)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 40
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 40 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 40),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 40 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 40 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 40))]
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
    · exact fun _ h => h.elim
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 8 q ∨ Within 0x2100000 16 q at hq
      unfold Within at hq
      exact (samplePerm q (by omega)).1
    · exact fun _ h => h.elim

end Lantern.ARM64.ProduceRoom
