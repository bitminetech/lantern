import LanternReference.GetMaxPayloadGasLimit
import LanternReference.RecordRoom
import LanternModels.ARM64.lantern_record_roomImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.RecordRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RecordRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 8*a.count+11

abbrev words := lantern_record_room.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

def instrs : Array Instr :=
  #[movZ 9 0, movZ 10 0, field 11 1 0, regOp .SUBS .xzr (r 9) (r 11), .bCond .EQ 24,
    field 11 0 0, regOp .ADD (r 0) (r 0) (r 11), regOp .ADD (r 10) (r 10) (r 11),
    immOp .ADD 9 9 1, .b (-28), field 11 1 8, movZ 0 1, regOp .SUBS .xzr (r 11) (r 10),
    .bCond .CC 8, movZ 0 0, retInst]

theorem decoded (i : Fin 16) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 64
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 16} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 16}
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


private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 1 = addr a.query
  out : get s 2 = get e.state 2
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  ⟨pcAt e 10,e.state.sp,[⟨false,addr (a.query+8),8⟩],none⟩ :: quiet e 11 :: quiet e 12 ::
    quiet e 13 :: (if a.cap < a.bytes then [quiet e 15] else [quiet e 14,quiet e 15])

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = status a ∧ f.mem.read8 = m

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]


private theorem leave {e : Env} {s : State} (hi : Image e)
    (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running) (pc : s.pc = pcAt e 15)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j : Nat, 18 ≤ j → j ≤ 30 → get s j = get e.state j) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f [quiet e 15] ∧ machine.returned e f ∧
      get f 0 = get s 0 ∧ f.mem = s.mem := by
  let f := s.setPC (ret e)
  have go : e.prog.evalInst instrs[15]! s = f := by
    change e.prog.evalInst retInst s = _
    rw [retStep,saved 30 (by decide) (by decide)]; rfl
  have hw := DWalk.last (s := s) (prog := e.prog) (mkEv := e.mkEvent) hr
    (fetch (i := ⟨15,by decide⟩) hi hc pc) (by rfl) (by rw [go]; exact hr)
  have ev : e.mkEvent instrs[15]! s = quiet e 15 := by
    rw [hi.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩
  rw [go,ev] at hw
  refine ⟨f,hw,⟨⟨rfl,sp,?_,?_⟩,fp⟩,rfl,rfl⟩
  · intro i lo up
    exact saved i (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 11)
    (hi : i < 16) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b ∧
      get b dst = addr (u64At m p) ∧ get b 9 = get s 9 ∧ get b 0 = get s 0 ∧ get b 10 = get s 10 := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · rcases small with rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · rcases small with rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]
    all_goals rcases small with rfl <;> simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]



private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 10 s)
    (pos : get s 10 = addr a.bytes) : Runs e m a s (finishLog e a) := by
  let b := (put s 11 (addr (u64At m (a.query+8)))).advancePC
  obtain ⟨read,B,v,_,_,p⟩ := readStep ha h 11 1 8 (a.query+8) rfl
    (by decide) rfl (by rw [h.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 16) hj))
  change get b 10 = _ at p
  change get b 11 = _ at v
  let c := (put b 0 1).advancePC
  let d := (c.setPState (AddWithCarry64 (addr a.cap) (~~~addr a.bytes) true).2).advancePC
  let u := d.advancePC
  let w := (put u 0 0).advancePC
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have pc : c.pc = pcAt e 12 := advancePcAt (s := put b 0 _) B.pc
  have pd : d.pc = pcAt e 13 := advancePcAt (s := c.setPState _) pc
  have pu : u.pc = pcAt e 14 := advancePcAt (s := d) pd
  have pw : w.pc = pcAt e 15 := advancePcAt (s := put u 0 _) pu
  have w11 : Fragment e b c (quiet e 11) :=
    one (s := b) (i := ⟨11,by decide⟩) ha.1 loaded h.running B.pc rfl rfl (movZStep e.prog b 0 1)
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 11) (r 10)) c = d := by
    rw [cmpStep]
    simp (config := {decide := true}) only [d,c,getNext,getPutOther,p,pos,v,he.capEq]
  have w12 : Fragment e c d (quiet e 12) :=
    one (s := c) (i := ⟨12,by decide⟩) ha.1 loaded h.running pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .CC 8) d =
      if a.cap < a.bytes then d.setPC (d.pc+8) else u := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr a.cap) (~~~addr a.bytes) true).2 then _ else _) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt he.bytesBound,Nat.mod_eq_of_lt (capBound he)] <;> rfl
  have w13 : Fragment e d (if a.cap < a.bytes then d.setPC (d.pc+8) else u) (quiet e 13) :=
    one (s := d) (i := ⟨13,by decide⟩) ha.1 loaded h.running pd rfl rfl branch
      (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
  have w14 : Fragment e u w (quiet e 14) :=
    one (s := u) (i := ⟨14,by decide⟩) ha.1 loaded h.running pu rfl rfl (movZStep e.prog u 0 0)
      (Event.mk.injEq .. |>.mpr ⟨pu,h.sp,rfl,rfl⟩)
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    simp only [d,c,b,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),h.saved j lo up]
  unfold finishLog Runs status
  by_cases short : a.cap < a.bytes
  · rw [ite_eq_left short] at w13 ⊢
    rw [ite_eq_left short]
    obtain ⟨f,hw,retOk,val,mem⟩ := leave (s := d.setPC (d.pc+8)) ha.1 loaded h.running
      (pcForward pd 8 rfl) h.sp h.fp (fun j lo up => by rw [getPc]; exact saved j lo up)
    refine ⟨f,read _ _ (w11 _ _ (w12 _ _ (w13 _ _ hw))),retOk,?_,?_⟩
    · rw [val,getPc];simp only [d,c,getNext,getPS,getPutSame _ 0 _ (by decide)];rfl
    · rw [mem];exact h.mem.symm ▸ (funext ha.2.memory : e.state.mem.read8 = m)
  · rw [ite_eq_right short] at w13 ⊢
    rw [ite_eq_right short]
    obtain ⟨f,hw,retOk,val,mem⟩ := leave (s := w) ha.1 loaded h.running pw h.sp h.fp
      (fun j lo up => by simp only [w,u,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),saved j lo up])
    refine ⟨f,read _ _ (w11 _ _ (w12 _ _ (w13 _ _ (w14 _ _ hw)))),retOk,?_,?_⟩
    · rw [val];simp only [w,getNext,getPutSame _ 0 _ (by decide)];rfl
    · rw [mem];exact h.mem.symm ▸ (funext ha.2.memory : e.state.mem.read8 = m)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 2 a.query :: quiet e 3 :: quiet e 4 :: finishLog e a
  | i, n+1 => readLog e 2 a.query :: quiet e 3 :: quiet e 4 ::
    readLog e 5 (atIndex m a i) :: quiet e 6 :: quiet e 7 :: quiet e 8 :: quiet e 9 ::
    scan e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 1 :: scan e m a 0 a.count

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ s, Ready e a 2 s → get s 9 = addr i → get s 0 = addr (atIndex m a i) →
    get s 10 = addr (position m a i) → Runs e m a s (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (nextRun : Chain e m a (i+1) n)
    (s5 : State) (h5 : Ready e a 5 s5) (ix : get s5 9 = addr i)
    (row : get s5 0 = addr (atIndex m a i)) (pos : get s5 10 = addr (position m a i)) :
    Runs e m a s5 (readLog e 5 (atIndex m a i) :: quiet e 6 :: quiet e 7 ::
      quiet e 8 :: quiet e 9 :: scan e m a (i+1) n) := by
  let s6 := (put s5 11 (addr (u64At m (atIndex m a i)))).advancePC
  obtain ⟨w5,h6,val,ix6,row6,pos6⟩ := readStep ha h5 11 0 0 (atIndex m a i) rfl
    (by decide) rfl (by rw [row];exact BitVec.add_zero _)
    (fun _ hj => Or.inl (addr_within_sub he.tableFit (he.prefix.fit lt) hj))
  change Ready e a 6 s6 at h6
  change get s6 11 = _ at val
  change get s6 0 = _ at row6
  change get s6 10 = _ at pos6
  change get s6 9 = _ at ix6
  let s7 := (put s6 0 (addr (atIndex m a (i+1)))).advancePC
  have add6 : e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 11)) s6 = s7 := by
    rw [addRegStep,row6,row,val,← BitVec.ofNat_add,nextIndex]
  have p7 : s7.pc = pcAt e 7 := advancePcAt (s := put s6 0 _) h6.pc
  let s8 := (put s7 10 (addr (position m a (i+1)))).advancePC
  have add7 : e.prog.evalInst (regOp .ADD (r 10) (r 10) (r 11)) s7 = s8 := by
    have p : get s7 10 = addr (position m a i) := by
      simp (config := {decide := true}) only [s7,getNext,getPutOther,pos6,pos]
    have v : get s7 11 = addr (u64At m (atIndex m a i)) := by
      simp (config := {decide := true}) only [s7,getNext,getPutOther,val]
    rw [addRegStep,p,v,← BitVec.ofNat_add,← Lantern.Reference.RecordRoom.next]
  have p8 : s8.pc = pcAt e 8 := advancePcAt (s := put s7 10 _) p7
  let s9 := (put s8 9 (addr (i+1))).advancePC
  have add8 : e.prog.evalInst (immOp .ADD 9 9 1) s8 = s9 := by
    have x : get s8 9 = addr i := by
      simp (config := {decide := true}) only [s8,s7,getNext,getPutOther,ix6,ix]
    rw [bump,x,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
  have p9 : s9.pc = pcAt e 9 := advancePcAt (s := put s8 9 _) p8
  let t := s9.setPC (s9.pc + (-28))
  have loaded : e.prog.CodeLoaded s6.mem := h6.mem.symm ▸ ha.2.loaded
  have w6 : Fragment e s6 s7 (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) ha.1 loaded h6.running h6.pc rfl rfl add6
      (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have w7 : Fragment e s7 s8 (quiet e 7) :=
    one (s := s7) (i := ⟨7,by decide⟩) ha.1 loaded h6.running p7 rfl rfl add7
      (Event.mk.injEq .. |>.mpr ⟨p7,h6.sp,rfl,rfl⟩)
  have w8 : Fragment e s8 s9 (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 loaded h6.running p8 rfl rfl add8
      (Event.mk.injEq .. |>.mpr ⟨p8,h6.sp,rfl,rfl⟩)
  have w9 : Fragment e s9 t (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 loaded h6.running p9 rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨p9,h6.sp,rfl,rfl⟩)
  have T : Ready e a 2 t := by
    refine ⟨pcForward p9 (-28) (by decide),h6.running,h6.mem,h6.sp,h6.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [t,s9,s8,s7,getPc,getNext,getPutOther,h6.right]
    · simp (config := {decide := true}) only [t,s9,s8,s7,getPc,getNext,getPutOther,h6.out]
    · intro j lo up
      simp only [t,s9,s8,s7,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h6.saved j lo up]
  obtain ⟨f,walk,post⟩ := nextRun t T
    (by simp (config := {decide := true}) only [t,s9,getPc,getNext,getPutSame])
    (by simp (config := {decide := true}) only [t,s9,s8,s7,getPc,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [t,s9,s8,getPc,getNext,getPutSame,getPutOther])
  exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ walk)))),post⟩

private theorem check {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (fit : i+n = a.count)
    (nextRun : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro s h ix row pos
  let s3 := (put s 11 (addr (u64At m a.query))).advancePC
  obtain ⟨w2,h3,val,ix3,row3,pos3⟩ := readStep ha h 11 1 0 a.query rfl
    (by decide) rfl (by rw [h.right];exact BitVec.add_zero _)
    (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 16) hj))
  change Ready e a 3 s3 at h3
  change get s3 11 = _ at val
  change get s3 9 = _ at ix3
  let s4 := (s3.setPState (AddWithCarry64 (addr i) (~~~addr a.count) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 11)) s3 = s4 := by
    rw [cmpStep,ix3,ix,val,he.countEq]
  have p4 : s4.pc = pcAt e 4 := advancePcAt (s := s3.setPState _) h3.pc
  have loaded : e.prog.CodeLoaded s3.mem := h3.mem.symm ▸ ha.2.loaded
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 loaded h3.running h3.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have w4 : Fragment e s4 (e.prog.evalInst (.bCond .EQ 24) s4) (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 loaded h3.running p4 rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨p4,h3.sp,rfl,rfl⟩)
  have bound := countBound he
  have pre := he.prefix
  have eq : addr i = addr a.count ↔ i = a.count := by
    have : i ≤ a.count := by omega
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt bound]
  have branch : e.prog.evalInst (.bCond .EQ 24) s4 =
      if i = a.count then s4.setPC (s4.pc+24) else s4.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr i) (~~~addr a.count) true).2 then _ else _) = _
    simp only [condEQ,decide_eq_true_eq,eq]
  rw [branch] at w4
  cases n with
  | zero =>
    have last : i = a.count := by omega
    rw [ite_eq_left (show i = a.count from last)] at w4
    have ready : Ready e a 10 (s4.setPC (s4.pc+24)) :=
      ⟨pcForward p4 24 (by decide),h3.running,h3.mem,h3.sp,h3.fp,h3.right,h3.out,h3.saved⟩
    have endPos : get (s4.setPC (s4.pc+24)) 10 = addr a.bytes := by
      rw [getPc]
      change get s3 10 = _
      rw [pos3,pos,last,pre.last]
    obtain ⟨f,walk,post⟩ := finish he ha _ ready endPos
    rw [scan]
    exact ⟨f,w2 _ _ (w3 _ _ (w4 _ _ walk)),post⟩
  | succ k =>
    have lt : i < a.count := by omega
    have ne : i ≠ a.count := by omega
    rw [ite_eq_right ne] at w4
    have ready : Ready e a 5 s4.advancePC :=
      ⟨advancePcAt p4,h3.running,h3.mem,h3.sp,h3.fp,h3.right,h3.out,h3.saved⟩
    obtain ⟨f,walk,post⟩ := advance he ha i k lt (nextRun k rfl) _ ready
      (ix3.trans ix) (row3.trans row) (pos3.trans pos)
    rw [scan]
    exact ⟨f,w2 _ _ (w3 _ _ (w4 _ _ walk)),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (fit : i+n = a.count) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check he ha i 0 fit (by intro k hk;omega)
  | succ k ih =>
    apply check he ha i (k+1) fit
    intro j eq
    have : j = k := by omega
    subst j
    exact ih (i+1) (by omega)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s := (put e.state 9 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 9 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 9 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 9#5)]
      exact ha.2.argRegs 1 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (2#5) ≠ 9#5)]

    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
  let b := (put s 10 0).advancePC
  have second : Fragment e s b (quiet e 1) :=
    one (s := s) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded ha.2.running ready.pc rfl rfl
      (movZStep e.prog s 10 0) (Event.mk.injEq .. |>.mpr ⟨ready.pc,rfl,rfl,rfl⟩)
  have B : Ready e a 2 b := by
    refine ⟨advancePcAt (s := put s 10 0) ready.pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,ready.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,ready.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),ready.saved j lo up]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) b B
    (by simp (config := {decide := true}) only [b,s,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther]; simp only [atIndex,position,Nat.add_zero]; exact ha.2.argRegs 0 (by simp [argsList]))
    (by simp (config := {decide := true}) only [b,getNext,getPutSame]; rfl)
  exact ⟨f,first _ _ (second _ _ walk),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ a.bytes ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ a.bytes ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩) :
    Safe e a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)


private theorem Safe.query {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 16) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.bytes) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 6 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  unfold finishLog
  split
  · have f := ((((nil.skip 15).skip 13).skip 12).skip 11).query 10 8 (by decide)
    exact ⟨f.sp,f.silent,f.accesses,Nat.le_trans f.steps (by decide)⟩
  · exact (((((nil.skip 15).skip 14).skip 13).skip 12).skip 11).query 10 8 (by decide)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have aux (n i : Nat) (fit : i+n = a.count) :
      Safe e a (scan e m a i n) (8*n+9) := by
    induction n generalizing i with
    | zero =>
      rw [scan]
      exact (((safeFinish e a).skip 4).skip 3).query 2 0 (by decide)
    | succ n ih =>
      have tail := ih (i+1) (by omega)
      rw [scan,show 8*(n+1)+9 = 8*n+9+8 by omega]
      exact (((((((tail.skip 9).skip 8).skip 7).skip 6).row 5 (position m a i)
        (he.prefix.fit (by omega))).skip 4).skip 3).query 2 0 (by decide)
  have done := ((aux a.count 0 (by omega)).skip 1).skip 0
  exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by unfold stepBound;have := he.prefix.le;omega)⟩

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,rc,mem⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨rc.trans (ref_eq he).symm,mem⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q _ _ _ => congrFun mem q,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have same := positionsAgree he (m' := m₂) (fun p h => hm p (Or.inl h) (fun h => h))
  have aux (n i : Nat) (fit : i+n = a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have eq := same i (by omega)
      have tail := ih (i+1) (by omega)
      simp only [scan,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,eq,tail]
  have all := aux (a.count) 0 (by omega)
  simp only [footprint,all,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.RecordRoom.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 64 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query))
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 64
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 64 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 64),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 64 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | exact ⟨rfl,by intro i hi;change i < 0 at hi;omega⟩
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
    · intro q hq;exact False.elim hq
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq;exact False.elim hq

end Lantern.ARM64.RecordRoom
