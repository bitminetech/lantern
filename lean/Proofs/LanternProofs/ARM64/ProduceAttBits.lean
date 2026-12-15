import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProduceAttBits
import LanternModels.ARM64.lantern_produce_att_bitsImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProduceAttBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceAttBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 121*a.count+8

abbrev words := lantern_produce_att_bits.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 15) (.Offset (r 3) 0)

private def indexed (dst base : Nat) : Instr :=
  .ldr .W64 .X64 false (r dst) (.RegOffset (r base) (r 17) .UXTX 0)

private def limit : Instr := .addSubImm .W64 .SUBS .xzr (r 17) 128 false

def instrs : Array Instr :=
  #[movZ 13 0, movZ 15 0, field 14 2 0, regOp .SUBS .xzr (r 13) (r 14), .bCond .CS 56,
    movZ 17 0, indexed 14 0, indexed 16 1, regOp .SUBS .xzr (r 14) (r 16),
    .bCond .NE 24, immOp .ADD 17 17 8, limit, .bCond .CC (-24),
    field 14 0 136, regOp .ADD (r 15) (r 15) (r 14),
    immOp .ADD 0 0 504, immOp .ADD 13 13 1, .b (-60), publish, movZ 0 0, retInst]

theorem decoded (i : Fin 21) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 84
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 21} (pc : s.pc = pcAt e i.val) :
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

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 3) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 15))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 3#5)) 8 = true at hc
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
  have hsize : e.prog.code.length = 84 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 84 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 21}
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
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 18,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 19, quiet e 20]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 13 13 1) s = (put s 13 (get s 13 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 18 b)
    (n : Nat) (bound : n < 2^64) (index : get b 15 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 19 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 20 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 3) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨20,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 20 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 18,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨18,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 3)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 19) :=
    one (s := c) (i := ⟨19,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = n := Nat.mod_eq_of_lt bound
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

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 14 ∨ dst = 15)
    (hi : i < 21) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b ∧
      get b dst = addr (u64At m p) ∧ get b 13 = get s 13 ∧ get b 0 = get s 0 := by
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
  · refine ⟨⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩,?_,?_,?_⟩
    · rcases small with rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · rcases small with rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]
    all_goals rcases small with rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]


private theorem loadIndexed (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base + get s 17) 8 = true) :
    p.evalInst (indexed dst base) s =
      (put s dst (s.mem.read64 (get s base + get s 17))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + s.readReg64 (.gpr 17#5)) 8 = true at hc
  have ext (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by simp [extendVal]
  simp [Program.evalInst, execInstWithSvc, indexed, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, ext, hc]
  <;> rfl

private theorem bumpOffset (p : Program) (s : State) :
    p.evalInst (immOp .ADD 17 17 8) s = (put s 17 (get s 17 + 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]

private theorem testLimit (p : Program) (s : State) :
    p.evalInst limit s = (s.setPState (AddWithCarry64 (get s 17) (~~~128) true).2).advancePC := by
  rfl


private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


def innerLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat)
    (tail : List Event) : Nat → Nat → List Event
  | _, 0 => readLog e 13 (atIndex a i+136) :: quiet e 14 :: tail
  | d, k+1 =>
    readLog e 6 (atIndex a i+d) :: readLog e 7 (a.query+d) :: quiet e 8 :: quiet e 9 ::
    (if u64At m (atIndex a i+d) = u64At m (a.query+d) then
      quiet e 10 :: quiet e 11 :: quiet e 12 :: innerLog e m a i tail (d+8) k
    else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 2 a.size :: quiet e 3 :: quiet e 4 :: finishLog e a
  | i, n+1 =>
    readLog e 2 a.size :: quiet e 3 :: quiet e 4 :: quiet e 5 ::
      innerLog e m a i (quiet e 15 :: quiet e 16 :: quiet e 17 :: scan e m a (i+1) n) 0 16

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) (i n counted : Nat)
    (next : ∀ t, Ready e a 2 t → get t 13 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) → get t 2 = addr a.size → get t 15 = addr counted →
      Runs e m a t (counted + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 15 s) (ix : get s 13 = addr i) (row : get s 0 = addr (atIndex a i)) (sz : get s 2 = addr a.size) (acc : get s 15 = addr counted) :
    Runs e m a s (counted + search m a (i+1) n)
      (quiet e 15 :: quiet e 16 :: quiet e 17 :: scan e m a (i+1) n) := by
  let c := (put s 0 (addr (atIndex a (i+1)))).advancePC
  let d := (put c 13 (addr (i+1))).advancePC
  let t := d.setPC (d.pc + (-60))
  have add : e.prog.evalInst (immOp .ADD 0 0 504) s = c := by
    have eq : e.prog.evalInst (immOp .ADD 0 0 504) s =
        (put s 0 (get s 0 + 504)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
        State.readReg, addWithCarry64_false_res]
    rw [eq,row,show (504 : BitVec 64) = addr a.stride from rfl,← BitVec.ofNat_add,nextIndex]
  have inc : e.prog.evalInst (immOp .ADD 13 13 1) c = d := by
    have x : get c 13 = addr i := by
      simp only [c,getNext,getPutOther _ _ _ _ (by decide : 13#5 ≠ 0#5)]
      exact ix
    rw [bump,x,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
  have pc : c.pc = pcAt e 16 := advancePcAt (s := put s 0 _) h.pc
  have pd : d.pc = pcAt e 17 := advancePcAt (s := put c 13 _) pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e s c (quiet e 15) :=
    one (s := s) (i := ⟨15,by decide⟩) ha.1 loaded h.running h.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e c d (quiet e 16) :=
    one (s := c) (i := ⟨16,by decide⟩) ha.1 loaded h.running pc rfl rfl inc
      (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e d t (quiet e 17) :=
    one (s := d) (t := t) (i := ⟨17,by decide⟩) ha.1 loaded h.running pd rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
  have T : Ready e a 2 t := by
    refine ⟨pcForward pd (-60) (by decide),h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [t,d,c,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 13 < 18)),
        h.saved j lo up]
  obtain ⟨f,walk,post⟩ := next t T
    (by simp (config := {decide := true}) only [t,d,getPc,getNext,getPutSame])
    (by simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,sz])
    (by simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,acc])
  exact ⟨f,second _ _ (third _ _ (fourth _ _ walk)),post⟩

private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (s : State) (h : Ready e a 10 s)
    (d q : Nat) (tail : List Event) (fits : d+8 ≤ 128) (index : get s 17 = addr d)
    (next : ∀ f, Ready e a (if d+8 < 128 then 6 else 13) f → get f 17 = addr (d+8) →
      (∀ j : Nat, j < 17 → get f j = get s j) →
      Runs e m a f q tail) :
    Runs e m a s q (quiet e 10 :: quiet e 11 :: quiet e 12 :: tail) := by
  let u := (put s 17 (addr (d+8))).advancePC
  let v := (u.setPState (AddWithCarry64 (addr (d+8)) (~~~128) true).2).advancePC
  let t := if d+8 < 128 then v.setPC (v.pc+(-24)) else v.advancePC
  have pu : u.pc = pcAt e 11 := advancePcAt (s := put s 17 (addr (d+8))) h.pc
  have pv : v.pc = pcAt e 12 :=
    advancePcAt (s := u.setPState (AddWithCarry64 (addr (d+8)) (~~~128) true).2) pu
  have step : e.prog.evalInst (immOp .ADD 17 17 8) s = u := by
    rw [bumpOffset,index,show addr d + 8 = addr (d+8) from (BitVec.ofNat_add ..).symm]
  have counted : get u 17 = addr (d+8) := by
    simp only [u,getNext,getPutSame _ 17 _ (by decide)]
  have step2 : e.prog.evalInst limit u = v := by rw [testLimit,counted]
  have step3 : e.prog.evalInst (.bCond .CC (-24)) v = t := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (d+8)) (~~~128) true).2 then
      v.setPC (v.pc+(-24)) else v.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d+8 < 2^64)]
    rfl
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have first : Fragment e s u (quiet e 10) :=
    one (s := s) (i := ⟨10,by decide⟩) ha.1 loaded h.running h.pc rfl rfl step
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have second : Fragment e u v (quiet e 11) :=
    one (s := u) (i := ⟨11,by decide⟩) ha.1 loaded h.running pu rfl rfl step2
      (Event.mk.injEq .. |>.mpr ⟨pu,h.sp,rfl,rfl⟩)
  have third : Fragment e v t (quiet e 12) :=
    one (s := v) (i := ⟨12,by decide⟩) ha.1 loaded h.running pv rfl rfl step3
      (Event.mk.injEq .. |>.mpr ⟨pv,h.sp,rfl,rfl⟩)
  have pt : t.pc = pcAt e (if d+8 < 128 then 6 else 13) := by
    unfold t
    split
    · exact pcForward pv (-24) (by decide)
    · exact advancePcAt pv
  have reg (k : Nat) : get t k = get u k := by
    unfold t
    split <;> simp only [v,getPc,getNext,getPS]
  have ready : Ready e a (if d+8 < 128 then 6 else 13) t := by
    refine ⟨pt,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold t; split <;> exact h.running
    · unfold t; split <;> exact h.mem
    · unfold t; split <;> exact h.sp
    · unfold t; split <;> exact h.fp
    · simp (config := {decide := true}) only [reg,u,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [reg,u,getNext,getPutOther,h.out]
    · intro k lo up
      simp only [reg,u,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 17 < 18)),h.saved k lo up]
  have keep (j : Nat) (lt : j < 17) : get t j = get s j := by
    have ne : BitVec.ofNat 5 j ≠ 17#5 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp only [reg,u,getNext,getPutOther _ _ _ _ ne]
  obtain ⟨f,walk,post⟩ := next t ready ((reg 17).trans counted) keep
  exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩

private theorem collectLength {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i*2048) (lt : i < a.count)
    (next : ∀ v, v ≤ (i+1)*2048 → ∀ t, Ready e a 2 t → get t 13 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr a.size → get t 15 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 13 s) (ix : get s 13 = addr i) (row : get s 0 = addr (atIndex a i))
    (sz : get s 2 = addr a.size) (acc : get s 15 = addr counted) :
    Runs e m a s ((counted+lengthAt m a i) + search m a (i+1) n)
      (readLog e 13 (atIndex a i+136) :: quiet e 14 ::
       quiet e 15 :: quiet e 16 :: quiet e 17 :: scan e m a (i+1) n) := by
  let b := (put s 14 (addr (lengthAt m a i))).advancePC
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 14 0 136 (atIndex a i+136) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add])
    (by
      intro j hj
      apply Or.inl
      unfold atIndex
      rw [Nat.add_assoc]
      exact addr_within_sub he.tableFit (fitAt he lt) hj)
  let c := (put b 15 (addr (counted+lengthAt m a i))).advancePC
  have add : e.prog.evalInst (regOp .ADD (r 15) (r 15) (r 14)) b = c := by
    have total : get b 15 = addr counted := by
      simp (config := {decide := true}) only [b,getNext,getPutOther,acc]
    rw [addRegStep,total,show get b 14 = addr (lengthAt m a i) from v,← BitVec.ofNat_add]
  have second : Fragment e b c (quiet e 14) :=
    one (s := b) (i := ⟨14,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running B.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have C : Ready e a 15 c := by
    refine ⟨advancePcAt (s := put b 15 _) B.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [c,b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [c,b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [c,b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 15 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 14 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := advance he ha i n (counted+lengthAt m a i)
    (next _ (by have := lengthBound he lt;omega)) c C
    (by simp (config := {decide := true}) only [c,b,getNext,getPutOther,ix])
    (by simp (config := {decide := true}) only [c,b,getNext,getPutOther,row])
    (by simp (config := {decide := true}) only [c,b,getNext,getPutOther,sz])
    (by simp (config := {decide := true}) only [c,getNext,getPutSame])
  exact ⟨f,first _ _ (second _ _ walk),post⟩

private theorem compareRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i*2048) (lt : i < a.count)
    (next : ∀ v, v ≤ (i+1)*2048 → ∀ t, Ready e a 2 t → get t 13 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr a.size → get t 15 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (k d : Nat) (fits : d+8*k = 128) (s : State) (h : Ready e a (if d < 128 then 6 else 13) s) (ix : get s 13 = addr i) (row : get s 0 = addr (atIndex a i))
    (sz : get s 2 = addr a.size) (acc : get s 15 = addr counted) (index : get s 17 = addr d) :
    Runs e m a s ((if same m a i d k then counted+lengthAt m a i else counted) + search m a (i+1) n)
      (innerLog e m a i (quiet e 15 :: quiet e 16 :: quiet e 17 :: scan e m a (i+1) n) d k) := by
  induction k generalizing d s with
  | zero =>
    rw [ite_eq_right (by omega : ¬d < 128)] at h
    exact collectLength he ha i n counted le lt next s h ix row sz acc
  | succ k ih =>
    rw [ite_eq_left (by omega : d < 128)] at h
    have fit : d+8 ≤ 128 := by omega
    let x := addr (u64At m (atIndex a i+d))
    let y := addr (u64At m (a.query+d))
    let b := (put s 14 x).advancePC
    let c := (put b 16 y).advancePC
    let t := (c.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have loc : get s 0 + get s 17 = addr (atIndex a i+d) := by
      rw [row,index]; exact (BitVec.ofNat_add ..).symm
    have loc' : get b 1 + get b 17 = addr (a.query+d) := by
      simp (config := {decide := true}) only [b,getNext,getPutOther,h.right,index]
      exact (BitVec.ofNat_add ..).symm
    have readL : e.prog.evalInst (indexed 14 0) s = b := by
      have perm : s.mem.canRead (get s 0 + get s 17) 8 = true := by
        rw [loc,h.mem]
        exact canRead8_of_canRead1 _ _ (fun _ hj =>
          ha.2.readPerm _ (Or.inl (by
            unfold atIndex
            rw [Nat.add_assoc]
            exact addr_within_sub he.tableFit (by have := fitAt he lt; omega : i*a.stride+d+8 ≤ a.count*a.stride) hj)))
      rw [loadIndexed _ _ _ _ perm,loc,h.mem,uintRead e ha]
    have readR : e.prog.evalInst (indexed 16 1) b = c := by
      have perm : b.mem.canRead (get b 1 + get b 17) 8 = true := by
        rw [loc',show b.mem = e.state.mem from h.mem]
        exact canRead8_of_canRead1 _ _ (fun _ hj =>
          ha.2.readPerm _ (Or.inr (Or.inl (addr_within_sub he.queryFit fit hj))))
      rw [loadIndexed _ _ _ _ perm,loc',show b.mem = e.state.mem from h.mem,uintRead e ha]
    have pb : b.pc = pcAt e 7 := advancePcAt (s := put s 14 x) h.pc
    have pc : c.pc = pcAt e 8 := advancePcAt (s := put b 16 y) pb
    have pt : t.pc = pcAt e 9 :=
      advancePcAt (s := c.setPState (AddWithCarry64 x (~~~y) true).2) pc
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 16)) c = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,c,b,getNext,getPutOther,getPutSame]
    have first : Fragment e s b ⟨pcAt e 6,e.state.sp,[⟨false,addr (atIndex a i+d),8⟩],none⟩ := by
      apply one (s := s) (i := ⟨6,by decide⟩) ha.1 loaded h.running h.pc rfl rfl readL
      refine Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ?_,rfl⟩
      change get s 0 + extendVal .W64 (get s 17) .UXTX 0 = _
      simpa [extendVal] using loc
    have second : Fragment e b c ⟨pcAt e 7,e.state.sp,[⟨false,addr (a.query+d),8⟩],none⟩ := by
      apply one (s := b) (i := ⟨7,by decide⟩) ha.1 loaded h.running pb rfl rfl readR
      refine Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ?_,rfl⟩
      change get b 1 + extendVal .W64 (get b 17) .UXTX 0 = _
      simpa [extendVal] using loc'
    have third : Fragment e c t (quiet e 8) :=
      one (s := c) (i := ⟨8,by decide⟩) ha.1 loaded h.running pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
    have fourth : Fragment e t (e.prog.evalInst (.bCond .NE 24) t) (quiet e 9) :=
      one (s := t) (i := ⟨9,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have cond : ConditionHolds .NE t.pstate =
        !decide (u64At m (atIndex a i+d) = u64At m (a.query+d)) := by
      change (!ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2) = _
      have hx : x.toNat = u64At m (atIndex a i+d) := Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
      have hy : y.toNat = u64At m (a.query+d) := Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
      simp only [condEQ,← hx,← hy,BitVec.toNat_inj]
    have branch : e.prog.evalInst (.bCond .NE 24) t =
        if u64At m (atIndex a i+d) = u64At m (a.query+d) then t.advancePC else t.setPC (t.pc+24) := by
      change (if ConditionHolds .NE t.pstate then t.setPC (t.pc+24) else t.advancePC) = _
      simp only [cond,Bool.not_eq_true',decide_eq_false_iff_not,ite_not]
    have left : get t 0 = addr (atIndex a i) := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,row]
    have right : get t 1 = addr a.query := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,h.right]
    have out : get t 3 = addr a.out := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,h.out]
    have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get t j = get e.state j := by
      simp only [t,c,b,getPS,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 14 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 16 < 18)),h.saved j lo up]
    rw [branch] at fourth
    have ixT : get t 13 = addr i := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,ix]
    have szT : get t 2 = addr a.size := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,sz]
    have accT : get t 15 = addr counted := by
      simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,acc]
    rw [innerLog,sameStep]
    by_cases sameWord : u64At m (atIndex a i+d) = u64At m (a.query+d)
    · rw [ite_eq_left sameWord] at fourth
      rw [ite_eq_left sameWord,decide_eq_true sameWord,Bool.true_and]
      have ix : get t.advancePC 17 = addr d := by
        simp (config := {decide := true}) only [t,c,b,getPS,getNext,getPutOther,index]
      have ready : Ready e a 10 t.advancePC :=
        ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,right,out,saved⟩
      obtain ⟨f,walk,post⟩ := increment ha _ ready d _ _ fit ix
        (fun u hu off keep => ih (d+8) (by omega) u hu
          ((keep 13 (by decide)).trans ixT) ((keep 0 (by decide)).trans left)
          ((keep 2 (by decide)).trans szT) ((keep 15 (by decide)).trans accT) off)
      exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩
    · rw [ite_eq_right sameWord] at fourth
      rw [ite_eq_right sameWord,decide_eq_false sameWord,Bool.false_and]
      have ready : Ready e a 15 (t.setPC (t.pc+24)) :=
        ⟨pcForward pt 24 (by decide),h.running,h.mem,h.sp,h.fp,right,out,saved⟩
      obtain ⟨f,walk,post⟩ := advance he ha i n counted (next _ (by omega)) _ ready ixT left szT accT
      exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩

private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i*2048) (lt : i < a.count)
    (next : ∀ v, v ≤ (i+1)*2048 → ∀ t, Ready e a 2 t → get t 13 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr a.size → get t 15 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 5 s) (ix : get s 13 = addr i) (row : get s 0 = addr (atIndex a i))
    (sz : get s 2 = addr a.size) (acc : get s 15 = addr counted) :
    Runs e m a s (counted + search m a i (n+1))
      (quiet e 5 :: innerLog e m a i (quiet e 15 :: quiet e 16 :: quiet e 17 :: scan e m a (i+1) n) 0 16) := by
  let b := (put s 17 0).advancePC
  have first : Fragment e s b (quiet e 5) :=
    one (s := s) (i := ⟨5,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl
      (movZStep e.prog s 17 0) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 6 b := by
    refine ⟨advancePcAt (s := put s 17 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 17 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := compareRow he ha i n counted le lt next 16 0 (by decide) b
    (by rw [ite_eq_left (by decide : 0 < 128)];exact B)
    (by simp (config := {decide := true}) only [b,getNext,getPutOther,ix])
    (by simp (config := {decide := true}) only [b,getNext,getPutOther,row])
    (by simp (config := {decide := true}) only [b,getNext,getPutOther,sz])
    (by simp (config := {decide := true}) only [b,getNext,getPutOther,acc])
    (getPutSame s 17 _ (by decide))
  rw [more]
  exact ⟨f,first _ _ walk,post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (counted : Nat) (le : counted ≤ i*2048) (s : State) (h : Ready e a 2 s) (ix : get s 13 = addr i) (row : get s 0 = addr (atIndex a i)) (sz : get s 2 = addr a.size) (acc : get s 15 = addr counted) :
    Runs e m a s (counted + search m a i n) (scan e m a i n) := by
  induction n generalizing i counted s with
  | _ =>
    let x := addr i
    let y := addr (u64At m a.size)
    let b := (put s 14 y).advancePC
    let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 14 2 0 a.size (by decide) (by decide) rfl
      (by rw [sz,← BitVec.ofNat_add,Nat.add_zero]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.sizeFit (by decide : 0+8 ≤ 8) hj)))
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 13) (r 14)) b = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
    have pt : t.pc = pcAt e 4 := advancePcAt (s := b.setPState _) B.pc
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have second : Fragment e b t (quiet e 3) :=
      one (s := b) (i := ⟨3,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
    have third : Fragment e t (e.prog.evalInst (.bCond .CS 56) t) (quiet e 4) :=
      one (s := t) (i := ⟨4,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have branch : e.prog.evalInst (.bCond .CS 56) t =
        if i < a.count then t.advancePC else t.setPC (t.pc+56) := by
      change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+56) else t.advancePC) = _
      have bound := countBound he
      have xx : x.toNat = i := Nat.mod_eq_of_lt (by omega)
      have yy : y.toNat = a.count := (ProduceAttBits.word _ _).trans he.countEq
      rw [subC]
      simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
    rw [branch] at third
    have accB : get b 15 = addr counted := by
      simp (config := {decide := true}) only [b,getNext,getPutOther,acc]
    rw [scan]
    first
    | (have no : ¬i < a.count := by omega
       rw [ite_eq_right no] at third
       have T : Ready e a 18 (t.setPC (t.pc+56)) :=
         ⟨pcForward pt 56 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       rw [empty,Nat.add_zero]
       obtain ⟨f,walk,post⟩ := finish he ha _ T counted (by have := countLimit he;omega) accB
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)
    | (rename_i k ih
       have lt : i < a.count := by omega
       rw [ite_eq_left lt] at third
       have T : Ready e a 5 t.advancePC :=
         ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := inspectRow he ha i k counted le lt (ih (i+1) (by omega)) _ T
         (ixB.trans ix) (rowB.trans row)
         (by change get b 2 = _;simp (config := {decide := true}) only [b,getNext,getPutOther,sz]) accB
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 1 :: scan e m a 0 a.count

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := (put e.state 13 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 13 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 13 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 13#5)]
      exact ha.2.argRegs 1 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (3#5) ≠ 13#5)]
      exact ha.2.argRegs 3 (by simp [argsList])
    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 13 < 18))]
  let b := (put s 15 0).advancePC
  have second : Fragment e s b (quiet e 1) :=
    one (s := s) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded ha.2.running ready.pc rfl rfl
      (movZStep e.prog s 15 0) (Event.mk.injEq .. |>.mpr ⟨ready.pc,rfl,rfl,rfl⟩)
  have B : Ready e a 2 b := by
    refine ⟨advancePcAt (s := put s 15 _) ready.pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,ready.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,ready.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 15 < 18)),ready.saved j lo up]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) 0 (by decide) b B
    (by simp (config := {decide := true}) only [b,s,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther,atIndex,Nat.zero_mul,Nat.add_zero]
        exact ha.2.argRegs 0 (by simp [argsList]))
    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther]
        exact ha.2.argRegs 2 (by simp [argsList]))
    (getPutSame s 15 _ (by decide))
  rw [ref_eq,← Nat.zero_add (search m a 0 a.count)]
  exact ⟨f,first _ _ (second _ _ walk),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d w, d+w ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),w⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.size+d),8⟩) ∨
      ∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d w, d+w ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),w⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.size+d),8⟩) ∨
      ∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 128) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.epoch {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,8,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.amount {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.size+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 20).skip 19
  exact tail.add 18 [⟨true,addr a.out,8⟩] (by simp)

private theorem safeInner {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (i : Nat) (lt : i < a.count) {tail : List Event} {fuel : Nat} (h : Safe e a tail fuel)
    (k d : Nat) (fits : d+8*k = 128) :
    Safe e a (innerLog e m a i tail d k) (fuel+2+7*k) := by
  have bound := fitAt he lt
  induction k generalizing d with
  | zero =>
    rw [innerLog,atIndex,Nat.add_assoc a.table]
    exact (h.skip 14).epoch 13 (i*a.stride+136) bound
  | succ k ih =>
    have extend {xs : List Event} {n : Nat} (z : Safe e a xs n) :=
      (((z.skip 9).skip 8).query 7 d (by omega)).epoch 6 (i*a.stride+d) (by omega)
    rw [innerLog]
    split
    · have t := extend ((((ih (d+8) (by omega)).skip 12).skip 11).skip 10)
      rw [show atIndex a i+d = a.table+(i*a.stride+d) by simp [atIndex,Nat.add_assoc]]
      exact ⟨t.sp,t.silent,t.accesses,Nat.le_trans t.steps (by omega)⟩
    · have t := extend h
      rw [show atIndex a i+d = a.table+(i*a.stride+d) by simp [atIndex,Nat.add_assoc]]
      exact ⟨t.sp,t.silent,t.accesses,Nat.le_trans t.steps (by omega)⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e m a d k) (121*k+6) := by
  induction k generalizing d with
  | zero =>
    rw [scan]
    exact (((safeFinish e a).skip 4).skip 3).amount 2 0 (by decide)
  | succ k ih =>
    rw [scan]
    have adv := (((ih (d+1) (by omega)).skip 17).skip 16).skip 15
    have comp := safeInner he d (by omega) adv 16 0 (by decide)
    have done := (((comp.skip 5).skip 4).skip 3).amount 2 0 (by decide)
    exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  ((safe e m a he 0 a.count (by omega)).skip 1).skip 0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,w,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · have h0 : j < w := List.mem_range.mp hj
    have fit := he.tableFit
    unfold Fits at fit
    apply Or.inl
    rw [← BitVec.ofNat_add]
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Or.inr (Or.inr (addr_within_sub he.sizeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inl (addr_within_sub he.queryFit hd (List.mem_range.mp hj)))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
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
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have innerEq (i : Nat) (lt : i < a.count) (tail : List Event) (k d : Nat)
      (fits : d+8*k = 128) :
      innerLog e₁ m₁ a i tail d k = innerLog e₂ m₂ a i tail d k := by
    induction k generalizing d with
    | zero => simp only [innerLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      obtain ⟨l,r⟩ := rowAgree he (fun q h => hm q h fun t => t) i lt d (by omega)
      simp only [innerLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,l,r,ih (d+8) (by omega)]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [scan,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have eq := ih (d+1) (by omega)
      simp only [scan,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,eq,
        fun tail => innerEq d (by omega) tail 16 0 (by decide)]
  have all := aux a.count 0 (by omega)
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

abbrev ControlTrace := Lantern.Reference.ProduceAttBits.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 84 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.size)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 84
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 84 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 84),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 84 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 84 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 84))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (intro i lt; change i < 0 at lt; omega) | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 84 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 128) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.ProduceAttBits
