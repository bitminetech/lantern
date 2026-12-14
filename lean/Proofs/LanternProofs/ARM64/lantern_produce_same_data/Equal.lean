import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProduceSameData
import LanternModels.ARM64.lantern_produce_same_dataImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_produce_same_data

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSameData
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 117

abbrev words := lantern_produce_same_data.words0

private def field (dst base : Nat) : Instr :=
  .ldr .W64 .X64 false (r dst) (.RegOffset (r base) (r 11) .UXTX 0)

private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)
private def limit : Instr := .addSubImm .W64 .SUBS .xzr (r 11) 128 false

def instrs : Array Instr :=
  #[movZ 11 0, field 9 0, field 10 1, regOp .SUBS .xzr (r 9) (r 10),
    .bCond .NE 32, immOp .ADD 11 11 8, limit, .bCond .CC (-24),
    movZ 9 1, publish, movZ 0 0, retInst, movZ 9 0, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 16) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 64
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 16} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl


private theorem loadField (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base + get s 11) 8 = true) :
    p.evalInst (field dst base) s =
      (put s dst (s.mem.read64 (get s base + get s 11))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + s.readReg64 (.gpr 11#5)) 8 = true at hc
  have ext (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by simp [extendVal]
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, ext, hc]
  <;> rfl

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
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
  have hsize : e.prog.code.length = 64 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 64 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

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
  left : get s 0 = addr a.left
  right : get s 1 = addr a.right
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩

def finishLog (e : Env) (a : Args) (i : Nat) :=
  [quiet e i, ⟨pcAt e (i+1),e.state.sp,[⟨true,addr a.out,8⟩],none⟩,
    quiet e (i+2),quiet e (i+3)]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 11 11 8) s = (put s 11 (get s 11 + 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]

private theorem testLimit (p : Program) (s : State) :
    p.evalInst limit s = (s.setPState (AddWithCarry64 (get s 11) (~~~128) true).2).advancePC := by
  rfl


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat}
    (he : Entry m a) (ha : admitted e m a)
    (v : BitVec 16) (steps : i+3 < 16)
    (op : instrs[i]! = movZ 9 v) (op1 : instrs[i+1]! = publish)
    (op2 : instrs[i+2]! = movZ 0 0) (op3 : instrs[i+3]! = retInst)
    (s : State) (h : Ready e a i s) : Runs e m a s v.toNat (finishLog e a i) := by
  let val := v.zeroExtend 64
  let b := (put s 9 val).advancePC
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb : b.pc = pcAt e (i+1) := advancePcAt (s := put s 9 val) h.pc
  have pc : c.pc = pcAt e (i+2) :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e (i+3) := advancePcAt (s := put c 0 0) pc
  have out : get b 2 = addr a.out := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      show get b 9 = val by simp only [b,getNext,getPutSame _ 9 _ (by decide)]]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),h.saved k lo up]
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨i+3,steps⟩) ha.1 loaded' pd
  change _ = some instrs[i+3]! at hit
  rw [op3] at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (i+3) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done
  have first : Fragment e s b (quiet e i) := by
    apply one (i := ⟨i,by omega⟩) ha.1 loaded h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact movZStep e.prog s 9 v
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have second : Fragment e b c ⟨pcAt e (i+1),e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨i+1,by omega⟩) ha.1 loaded h.running pb
    all_goals simp only [op1]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e (i+2)) := by
    apply one (i := ⟨i+2,by omega⟩) ha.1 loaded' h.running pc
    all_goals simp only [op2]
    · rfl
    · rfl
    · exact movZStep e.prog c 0 0
    · exact Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩
  refine ⟨f,first _ _ (second _ _ (third _ _ done)),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = v.toNat := by
      simp only [val,BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
    rw [← value]
    exact ⟨val.isLt,readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro q hq
    change (e.state.mem.write64 (addr a.out) val).read8 q = _
    rw [read8_write64_outside _ _ he.outFits _ _ hq,ha.2.memory]

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (s : State) (h : Ready e a 5 s)
    (d q : Nat) (tail : List Event) (fits : d+8 ≤ 128) (index : get s 11 = addr d)
    (next : ∀ f, Ready e a (if d+8 < 128 then 1 else 8) f → get f 11 = addr (d+8) →
      Runs e m a f q tail) :
    Runs e m a s q (quiet e 5 :: quiet e 6 :: quiet e 7 :: tail) := by
  let u := (put s 11 (addr (d+8))).advancePC
  let v := (u.setPState (AddWithCarry64 (addr (d+8)) (~~~128) true).2).advancePC
  let t := if d+8 < 128 then v.setPC (v.pc+(-24)) else v.advancePC
  have pu : u.pc = pcAt e 6 := advancePcAt (s := put s 11 (addr (d+8))) h.pc
  have pv : v.pc = pcAt e 7 :=
    advancePcAt (s := u.setPState (AddWithCarry64 (addr (d+8)) (~~~128) true).2) pu
  have step : e.prog.evalInst (immOp .ADD 11 11 8) s = u := by
    rw [bump,index,show addr d + 8 = addr (d+8) from (BitVec.ofNat_add ..).symm]
  have counted : get u 11 = addr (d+8) := by
    simp only [u,getNext,getPutSame _ 11 _ (by decide)]
  have step2 : e.prog.evalInst limit u = v := by rw [testLimit,counted]
  have step3 : e.prog.evalInst (.bCond .CC (-24)) v = t := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (d+8)) (~~~128) true).2 then
      v.setPC (v.pc+(-24)) else v.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d+8 < 2^64)]
    rfl
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have first : Fragment e s u (quiet e 5) :=
    one (s := s) (i := ⟨5,by decide⟩) ha.1 loaded h.running h.pc rfl rfl step
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have second : Fragment e u v (quiet e 6) :=
    one (s := u) (i := ⟨6,by decide⟩) ha.1 loaded h.running pu rfl rfl step2
      (Event.mk.injEq .. |>.mpr ⟨pu,h.sp,rfl,rfl⟩)
  have third : Fragment e v t (quiet e 7) :=
    one (s := v) (i := ⟨7,by decide⟩) ha.1 loaded h.running pv rfl rfl step3
      (Event.mk.injEq .. |>.mpr ⟨pv,h.sp,rfl,rfl⟩)
  have pt : t.pc = pcAt e (if d+8 < 128 then 1 else 8) := by
    unfold t
    split
    · exact pcForward pv (-24) (by decide)
    · exact advancePcAt pv
  have reg (k : Nat) : get t k = get u k := by
    unfold t
    split <;> simp only [v,getPc,getNext,getPS]
  have ready : Ready e a (if d+8 < 128 then 1 else 8) t := by
    refine ⟨pt,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold t; split <;> exact h.running
    · unfold t; split <;> exact h.mem
    · unfold t; split <;> exact h.sp
    · unfold t; split <;> exact h.fp
    · simp (config := {decide := true}) only [reg,u,getNext,getPutOther,h.left]
    · simp (config := {decide := true}) only [reg,u,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [reg,u,getNext,getPutOther,h.out]
    · intro k lo up
      simp only [reg,u,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),h.saved k lo up]
  obtain ⟨f,walk,post⟩ := next t ready ((reg 11).trans counted)
  exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => finishLog e a 8
  | d, k+1 =>
    ⟨pcAt e 1,e.state.sp,[⟨false,addr (a.left+d),8⟩],none⟩ ::
    ⟨pcAt e 2,e.state.sp,[⟨false,addr (a.right+d),8⟩],none⟩ ::
    quiet e 3 :: quiet e 4 ::
    (if u64At m (a.left+d) = u64At m (a.right+d) then
      quiet e 5 :: quiet e 6 :: quiet e 7 :: scan e m a (d+8) k
    else finishLog e a 12)


private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (k d : Nat) (fits : d+8*k = 128)
    (s : State) (h : Ready e a (if d < 128 then 1 else 8) s)
    (index : get s 11 = addr d) :
    Runs e m a s (if ConsensusEquality.words m (a.left+d) (a.right+d) k then 1 else 0)
      (scan e m a d k) := by
  induction k generalizing d s with
  | zero =>
    rw [ite_eq_right (by omega : ¬d < 128)] at h
    exact finish he ha 1 (by decide : 8+3 < 16) rfl rfl rfl rfl s h
  | succ k ih =>
    rw [ite_eq_left (by omega : d < 128)] at h
    have fit : d+8 ≤ 128 := by omega
    let x := addr (u64At m (a.left+d))
    let y := addr (u64At m (a.right+d))
    let b := (put s 9 x).advancePC
    let c := (put b 10 y).advancePC
    let t := (c.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have loc : get s 0 + get s 11 = addr (a.left+d) := by
      rw [h.left,index]; exact (BitVec.ofNat_add ..).symm
    have loc' : get b 1 + get b 11 = addr (a.right+d) := by
      simp (config := {decide := true}) only [b,getNext,getPutOther,h.right,index]
      exact (BitVec.ofNat_add ..).symm
    have readL : e.prog.evalInst (field 9 0) s = b := by
      have perm : s.mem.canRead (get s 0 + get s 11) 8 = true := by
        rw [loc,h.mem]
        exact canRead8_of_canRead1 _ _ (fun _ hj =>
          ha.2.readPerm _ (Or.inl (addr_within_sub he.leftFit fit hj)))
      rw [loadField _ _ _ _ perm,loc,h.mem,uintRead e ha]
    have readR : e.prog.evalInst (field 10 1) b = c := by
      have perm : b.mem.canRead (get b 1 + get b 11) 8 = true := by
        rw [loc',show b.mem = e.state.mem from h.mem]
        exact canRead8_of_canRead1 _ _ (fun _ hj =>
          ha.2.readPerm _ (Or.inr (addr_within_sub he.rightFit fit hj)))
      rw [loadField _ _ _ _ perm,loc',show b.mem = e.state.mem from h.mem,uintRead e ha]
    have pb : b.pc = pcAt e 2 := advancePcAt (s := put s 9 x) h.pc
    have pc : c.pc = pcAt e 3 := advancePcAt (s := put b 10 y) pb
    have pt : t.pc = pcAt e 4 :=
      advancePcAt (s := c.setPState (AddWithCarry64 x (~~~y) true).2) pc
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) c = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,c,b,getNext,getPutOther,getPutSame]
    have first : Fragment e s b ⟨pcAt e 1,e.state.sp,[⟨false,addr (a.left+d),8⟩],none⟩ := by
      apply one (s := s) (i := ⟨1,by decide⟩) ha.1 loaded h.running h.pc rfl rfl readL
      refine Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ?_,rfl⟩
      change get s 0 + extendVal .W64 (get s 11) .UXTX 0 = _
      simpa [extendVal] using loc
    have second : Fragment e b c ⟨pcAt e 2,e.state.sp,[⟨false,addr (a.right+d),8⟩],none⟩ := by
      apply one (s := b) (i := ⟨2,by decide⟩) ha.1 loaded h.running pb rfl rfl readR
      refine Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ?_,rfl⟩
      change get b 1 + extendVal .W64 (get b 11) .UXTX 0 = _
      simpa [extendVal] using loc'
    have third : Fragment e c t (quiet e 3) :=
      one (s := c) (i := ⟨3,by decide⟩) ha.1 loaded h.running pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
    have fourth : Fragment e t (e.prog.evalInst (.bCond .NE 32) t) (quiet e 4) :=
      one (s := t) (i := ⟨4,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have cond : ConditionHolds .NE t.pstate =
        !decide (u64At m (a.left+d) = u64At m (a.right+d)) := by
      change (!ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2) = _
      have hx : x.toNat = u64At m (a.left+d) := Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
      have hy : y.toNat = u64At m (a.right+d) := Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
      simp only [condEQ,← hx,← hy,BitVec.toNat_inj]
    have branch : e.prog.evalInst (.bCond .NE 32) t =
        if u64At m (a.left+d) = u64At m (a.right+d) then t.advancePC else t.setPC (t.pc+32) := by
      change (if ConditionHolds .NE t.pstate then t.setPC (t.pc+32) else t.advancePC) = _
      simp only [cond,Bool.not_eq_true',decide_eq_false_iff_not,ite_not]
    have left : get t 0 = addr a.left := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,h.left]
    have right : get t 1 = addr a.right := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,h.right]
    have out : get t 2 = addr a.out := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,h.out]
    have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get t j = get e.state j := by
      simp only [t,c,b,getPS,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h.saved j lo up]
    rw [branch] at fourth
    rw [scan,ConsensusEquality.words]
    by_cases same : u64At m (a.left+d) = u64At m (a.right+d)
    · rw [ite_eq_left same] at fourth
      rw [ite_eq_left same,decide_eq_true same,Bool.true_and,Nat.add_assoc,Nat.add_assoc]
      have ix : get t.advancePC 11 = addr d := by
        simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,index]
      have ready : Ready e a 5 t.advancePC :=
        ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,left,right,out,saved⟩
      obtain ⟨f,walk,post⟩ := increment ha _ ready d _ _ fit ix (ih (d+8) (by omega))
      exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩
    · rw [ite_eq_right same] at fourth
      rw [ite_eq_right same,decide_eq_false same,Bool.false_and]
      have ready : Ready e a 12 (t.setPC (t.pc+32)) :=
        ⟨pcForward pt 32 (by decide),h.running,h.mem,h.sp,h.fp,left,right,out,saved⟩
      obtain ⟨f,walk,post⟩ := finish he ha 0 (by decide : 12+3 < 16) rfl rfl rfl rfl _ ready
      exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: scan e m a 0 16


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := (put e.state 11 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 11 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 11 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (0#5) ≠ 11#5)]
      exact ha.2.argRegs 0 (by simp [argsList,ConsensusEquality.argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 11#5)]
      exact ha.2.argRegs 1 (by simp [argsList,ConsensusEquality.argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (2#5) ≠ 11#5)]
      exact ha.2.argRegs 2 (by simp [argsList,ConsensusEquality.argsList])
    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
  obtain ⟨f,walk,post⟩ := loop he ha 16 0 rfl s ready
    (by simp only [s,getNext,getPutSame _ 11 _ (by decide)]; rfl)
  rw [ref_eq]
  exact ⟨f,first _ _ walk,post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ ∃ d, d+8 ≤ 128 ∧
      (x = ⟨false,addr (a.left+d),8⟩ ∨ x = ⟨false,addr (a.right+d),8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ ∃ d, d+8 ≤ 128 ∧
      (x = ⟨false,addr (a.left+d),8⟩ ∨ x = ⟨false,addr (a.right+d),8⟩)) :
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

private theorem safeFinish (e : Env) (a : Args) (i : Nat) :
    Safe e a (finishLog e a i) 4 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip (i+3)).skip (i+2)
  exact (tail.add (i+1) [⟨true,addr a.out,8⟩] (by simp)).skip i

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (d k : Nat) (fit : d+8*k ≤ 128) :
    Safe e a (scan e m a d k) (7*k+4) := by
  induction k generalizing d with
  | zero => rw [scan]; exact safeFinish e a 8
  | succ k ih =>
    have tail := ih (d+8) (by omega)
    have extend {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      ((((h.skip 4).skip 3).add 2 [⟨false,addr (a.right+d),8⟩]
        (by intro x hx; rw [List.mem_singleton.mp hx]; exact Or.inr ⟨d,by omega,Or.inr rfl⟩)).add
          1 [⟨false,addr (a.left+d),8⟩]
            (by intro x hx; rw [List.mem_singleton.mp hx]; exact Or.inr ⟨d,by omega,Or.inl rfl⟩))
    rw [scan]
    split
    · rw [show 7*(k+1)+4 = 7*k+4+7 by omega]
      exact extend (((tail.skip 7).skip 6).skip 5)
    · have done := extend (safeFinish e a 12)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (safe e m a 0 16 (by decide)).skip 0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl | rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.leftFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.rightFit hd (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨status,out⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (k d : Nat) (fit : d+8*k ≤ 128) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [scan,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have hl : u64At m₁ (a.left+d) = u64At m₂ (a.left+d) := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        apply hm _ _ (fun h => h)
        rw [show addr (a.left+d+j) = addr (a.left+d) + addr j from BitVec.ofNat_add ..]
        exact Or.inl (addr_within_sub he.leftFit (by omega : d+8 ≤ 128) hj)
      have hr : u64At m₁ (a.right+d) = u64At m₂ (a.right+d) := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        apply hm _ _ (fun h => h)
        rw [show addr (a.right+d+j) = addr (a.right+d) + addr j from BitVec.ofNat_add ..]
        exact Or.inr (addr_within_sub he.rightFit (by omega : d+8 ≤ 128) hj)
      simp only [scan,hl,hr,ih (d+8) (by omega),quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,aux 16 0 (by decide),quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hs := (safety e₁ m₁ a).silent
  have ht := (safety e₂ m₂ a).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.ProduceSameData.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, .gloas, 0x2000038, 0x2010000, 0x2100000⟩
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
    regs := ((RegFile.empty.write 0 (addr sampleArgs.left)).write 1 (addr sampleArgs.right)).write 2 (addr sampleArgs.out)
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 128) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 128) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_produce_same_data
