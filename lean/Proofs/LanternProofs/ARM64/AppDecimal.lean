import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppDecimal
import LanternModels.ARM64.lantern_app_decimalImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppDecimal

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDecimal
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 14*a.count+8

abbrev words := lantern_app_decimal.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)
private abbrev testLen : Instr := .addSubImm .W64 .SUBS .xzr (r 1) 0 false

def instrs : Array Instr :=
  #[field 1 1 0, testLen, .bCond .EQ 80, movZ 9 0, movZ 11 10,
    octet 10 0, immOp .SUB 10 10 48, .addSubImm .W64 .SUBS .xzr (r 10) 9 false,
    .bCond .HI 56, .dataProc3 .W64 .UMULH (r 12) (r 9) (r 11) .xzr,
    .addSubImm .W64 .SUBS .xzr (r 12) 0 false, .bCond .NE 44,
    .dataProc3 .W64 .MADD (r 9) (r 9) (r 11) .xzr,
    regOp .ADDS (r 9) (r 9) (r 10), .bCond .CS 32,
    immOp .ADD 0 0 1, immOp .SUB 1 1 1, testLen, .bCond .NE (-52),
    publish, movZ 0 0, retInst, movZ 0 61, retInst]

theorem decoded (i : Fin 24) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 96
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 24} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 96 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 96 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 24}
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
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 19,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 20, quiet e 21]

private def Post (a : Args) (n : Option Nat) (status : Nat) (mem : Lantern.Reference.Memory) : Prop :=
  match n with
  | none => status = invalid
  | some v => status = Status.OK ∧ HoldsU64 mem a.out v

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Option Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    Post a n (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 19 b)
    (n : Nat) (bound : n < 2^64) (index : get b 9 = addr n) :
    Runs e m a b (some n) (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 20 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 21 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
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
  have hit := fetch (s := d) (i := ⟨21,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 21 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 19,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨19,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 20) :=
    one (s := c) (i := ⟨20,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,⟨?_,?_⟩,?_⟩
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

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

private theorem Ready.update {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (j : Nat) (v : BitVec 64) (small : j < 18) (ne : 2#5 ≠ BitVec.ofNat 5 j) :
    Ready e a (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
  · rw [getNext,getPutOther _ _ _ _ ne,h.out]
  · intro k lo hi
    rw [getNext,getPutOther _ _ _ _ (apartReg lo hi small),h.saved k lo hi]

private theorem Ready.jump {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (j : Nat) (off : BitVec 64) (ok : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc+off)) :=
  ⟨pcForward h.pc off ok,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base) 1 = true) :
    p.evalInst (octet dst base) s =
      (put s dst ((s.mem.read8 (get s base)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base))) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

private theorem testStep (p : Program) (s : State) :
    p.evalInst testLen s = (s.setPState (AddWithCarry64 (get s 1) (~~~0#64) true).2).advancePC := by
  rfl

private theorem incStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (immOp .ADD j j 1) s = (put s j (get s j + 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
    State.readReg,addWithCarry64_false_res]

private theorem decStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 1 1 1) s = (put s 1 (get s 1 - 1)).advancePC := by
  change (put s 1 (AddWithCarry64 (get s 1) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  rw [← condEQ]
  rfl

private theorem byteWithin {p n i : Nat} (h : Fits p n) (hi : i+1 ≤ n) :
    Within p n (addr (p+i)) := by
  unfold Fits at h
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


def failLog (e : Env) := [quiet e 22, quiet e 23]

private theorem fail {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (b : State) (h : Ready e a 22 b) :
    Runs e m a b none (failLog e) := by
  let d := (put b 0 61).advancePC
  have hd : Ready e a 23 d := h.update 0 61 (by decide) (by decide)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have w : Fragment e b d (quiet e 22) :=
    one (s := b) (i := ⟨22,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog b 0 61) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let f := d.setPC (ret e)
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,hd.saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨23,by decide⟩) ha.1 loaded hd.pc
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) hd.running
    hit (by rfl) (by rw [last]; exact hd.running)
  have obs : e.mkEvent retInst d = quiet e 23 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩
  rw [last,obs] at done
  refine ⟨f,w _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_⟩
  · intro j lo up
    exact hd.saved j (by omega) (by omega)
  · exact hd.saved 18 (by decide) (by decide)
  · change (get f 0).toNat = invalid
    simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · intro p _
    change b.mem.read8 p = _
    rw [h.mem,ha.2.memory]

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]

private theorem highStep (p : Program) (s : State) :
    p.evalInst (instrs[9]!) s =
      (put s 12 (addr (((get s 9).toNat * (get s 11).toNat) / 2^64))).advancePC := by
  change p.evalInst (.dataProc3 .W64 .UMULH (r 12) (r 9) (r 11) .xzr) s = _
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, umulh_val]

private theorem lowStep (p : Program) (s : State) :
    p.evalInst (instrs[12]!) s = (put s 9 (get s 9 * get s 11)).advancePC := by
  change p.evalInst (.dataProc3 .W64 .MADD (r 9) (r 9) (r 11) .xzr) s = _
  have hz : s.readReg64 .xzr = 0#64 := rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, hz, BitVec.zero_add]

private theorem plusStep (p : Program) (s : State) :
    p.evalInst (instrs[13]!) s =
      ((put s 9 (get s 9 + get s 10)).setPState (AddWithCarry64 (get s 9) (get s 10) false).2).advancePC := by
  change p.evalInst (.addSubShift .W64 .ADDS (r 9) (r 9) (r 10) .LSL 0) s = _
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64,
    evalAddSub, State.writeReg, State.readReg, addWithCarry64_false_res]

private theorem sub48 (p : Program) (s : State) :
    p.evalInst (instrs[6]!) s = (put s 10 (get s 10 - 48)).advancePC := by
  rw [← subResult]
  rfl

private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem condCS (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x y false).2 = decide (2^64 ≤ x.toNat + y.toNat) := by
  simp only [ConditionHolds, AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  apply decide_eq_decide.mpr
  omega


def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i v : Nat) : Nat → List Event
  | 0 => finishLog e a
  | n+1 =>
    let b := digit m a i
    byteLog e 5 (a.left+i) :: quiet e 6 :: quiet e 7 :: quiet e 8 ::
    if 48 ≤ b ∧ b ≤ 57 then
      quiet e 9 :: quiet e 10 :: quiet e 11 ::
      if 10*v < 2^64 then
        let w := 10*v+(b-48)
        quiet e 12 :: quiet e 13 :: quiet e 14 ::
        if w < 2^64 then
          quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: path e m a (i+1) w n
        else failLog e
      else failLog e
    else failLog e

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: quiet e 1 :: quiet e 2 ::
    if a.count = 0 then failLog e
    else quiet e 3 :: quiet e 4 :: path e m a 0 0 a.count

private theorem Ready.next {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s) :
    Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (ps : PState) : Ready e a (i+1) (s.setPState ps).advancePC :=
  ⟨advancePcAt (s := s.setPState ps) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem digitBound (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    digit m a i < 256 := (m (addr (a.left+i))).isLt

private theorem castDigit (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    (m (addr (a.left+i))).zeroExtend 64 = addr (digit m a i) := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rfl

private theorem underflow (b : Nat) (hb : b < 256) :
    9 < (addr b - 48).toNat ↔ ¬(48 ≤ b ∧ b ≤ 57) := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (48 : BitVec 64).toNat = 48 from rfl]
  omega

set_option maxHeartbeats 2800000 in
private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i v : Nat) (fit : i+n = a.count)
    (bound : v < 2^64) (s5 : State) (h5 : Ready e a (if n = 0 then 19 else 5) s5)
    (l : get s5 0 = addr (a.left+i)) (cnt : get s5 1 = addr n)
    (val : get s5 9 = addr v) (ten : get s5 11 = 10) :
    Runs e m a s5 (scan m a i v n) (path e m a i v n) := by
  induction n generalizing i v s5 with
  | zero => exact finish he ha s5 h5 v bound val
  | succ n ih =>
    change Ready e a 5 s5 at h5
    rw [scan, path]
    dsimp only
    let b := digit m a i
    have hb : b < 256 := digitBound m a i
    let s6 := (put s5 10 (addr b)).advancePC
    have loc5 : get s5 0 + 0#64 = addr (a.left+i) := by rw [BitVec.add_zero,l]
    have can5 : s5.mem.canRead (get s5 0) 1 = true := by
      rw [l,h5.mem]
      exact ha.2.readPerm _ (Or.inl (byteWithin he.leftFit (by omega : i+1 ≤ a.count)))
    have read5 : e.prog.evalInst (octet 10 0) s5 = s6 := by
      unfold s6 b
      rw [loadOctet _ _ _ _ can5,l,h5.mem,ha.2.memory,castDigit]
    have w5 : Fragment e s5 s6 (byteLog e 5 (a.left+i)) :=
      one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc rfl rfl
        read5 (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc5,rfl⟩)
    have h6 : Ready e a 6 s6 := h5.update 10 _ (by decide) (by decide)
    have x6_10 : get s6 10 = addr b := by
      simp (config := {decide := true}) only [s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s7 := (put s6 10 (addr b - 48)).advancePC
    have op6 : e.prog.evalInst instrs[6]! s6 = s7 := by
      unfold s7; rw [sub48,x6_10]
    have w6 : Fragment e s6 s7 (quiet e 6) :=
      one (s := s6) (i := ⟨6,by decide⟩) ha.1 (h6.mem.symm ▸ ha.2.loaded) h6.running h6.pc rfl rfl
        op6 (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
    have h7 : Ready e a 7 s7 := h6.update 10 _ (by decide) (by decide)
    have x7_10 : get s7 10 = addr b - 48 := by
      simp (config := {decide := true}) only [s7,s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s8 := (s7.setPState ((AddWithCarry64 (addr b - 48) (~~~9#64) true).2)).advancePC
    have op7 : e.prog.evalInst instrs[7]! s7 = s8 := by
      unfold s8
      rw [← x7_10]
      rfl
    have w7 : Fragment e s7 s8 (quiet e 7) :=
      one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded) h7.running h7.pc rfl rfl
        op7 (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
    have h8 : Ready e a 8 s8 := h7.flags ((AddWithCarry64 (addr b - 48) (~~~9#64) true).2)
    have w8 : Fragment e s8 (if ¬(48 ≤ b ∧ b ≤ 57) then s8.setPC (s8.pc+(56)) else s8.advancePC) (quiet e 8) := by
      apply one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc rfl rfl
      · change (if ConditionHolds .HI s8.pstate then s8.setPC (s8.pc+(56)) else s8.advancePC) = _
        unfold s8
        change (if ConditionHolds .HI (AddWithCarry64 (addr b - 48) (~~~9#64) true).2 then _ else _) = _
        rw [condHI]
        simp only [decide_eq_true_eq, show (9#64).toNat = 9 from rfl, underflow b hb]
      · exact Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩
    by_cases valid : 48 ≤ b ∧ b ≤ 57
    case neg =>
      rw [ite_eq_right valid, ite_eq_right valid]
      rw [ite_eq_left valid] at w8
      obtain ⟨f,walk,post⟩ := fail ha _ (h8.jump 22 56 (by decide))
      exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (walk)))),post⟩
    rw [ite_eq_left valid,ite_eq_left valid]
    rw [ite_eq_right (not_not_intro valid)] at w8
    let s9 := s8.advancePC
    have h9 : Ready e a 9 s9 := h8.next
    have save9_0 : get s9 0 = addr (a.left+i) := by
      simp (config := {decide := true}) only [s9,s8,s7,s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save9_1 : get s9 1 = addr (n+1) := by
      simp (config := {decide := true}) only [s9,s8,s7,s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save9_9 : get s9 9 = addr v := by
      simp (config := {decide := true}) only [s9,s8,s7,s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save9_11 : get s9 11 = 10 := by
      simp (config := {decide := true}) only [s9,s8,s7,s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save9_10 : get s9 10 = addr b - 48 := by
      simp (config := {decide := true}) only [s9,s8,s7,s6,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    change Fragment e s8 s9 (quiet e 8) at w8
    clear_value s9
    have x9_9 : get s9 9 = addr v := by
      simp (config := {decide := true}) only [save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have x9_11 : get s9 11 = 10 := by
      simp (config := {decide := true}) only [save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s10 := (put s9 12 (addr (10*v/2^64))).advancePC
    have op9 : e.prog.evalInst instrs[9]! s9 = s10 := by
      unfold s10
      rw [highStep,x9_9,x9_11,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound, Nat.mul_comm]
      rfl
    have w9 : Fragment e s9 s10 (quiet e 9) :=
      one (s := s9) (i := ⟨9,by decide⟩) ha.1 (h9.mem.symm ▸ ha.2.loaded) h9.running h9.pc rfl rfl
        op9 (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
    have h10 : Ready e a 10 s10 := h9.update 12 _ (by decide) (by decide)
    have x10_12 : get s10 12 = addr (10*v/2^64) := by
      simp (config := {decide := true}) only [s10,save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s11 := (s10.setPState ((AddWithCarry64 (addr (10*v/2^64)) (~~~0#64) true).2)).advancePC
    have op10 : e.prog.evalInst instrs[10]! s10 = s11 := by
      unfold s11
      rw [← x10_12]
      rfl
    have w10 : Fragment e s10 s11 (quiet e 10) :=
      one (s := s10) (i := ⟨10,by decide⟩) ha.1 (h10.mem.symm ▸ ha.2.loaded) h10.running h10.pc rfl rfl
        op10 (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
    have h11 : Ready e a 11 s11 := h10.flags ((AddWithCarry64 (addr (10*v/2^64)) (~~~0#64) true).2)
    have w11 : Fragment e s11 (if ¬(10*v < 2^64) then s11.setPC (s11.pc+(44)) else s11.advancePC) (quiet e 11) := by
      apply one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc rfl rfl
      · change (if ConditionHolds .NE s11.pstate then s11.setPC (s11.pc+(44)) else s11.advancePC) = _
        change (if ConditionHolds .NE (AddWithCarry64 (addr (10*v/2^64)) (~~~0#64) true).2 then _ else _) = _
        have h : addr (10*v/2^64) = 0#64 ↔ 10*v < 2^64 := by
          rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_zero,
            Nat.mod_eq_of_lt (by omega : 10*v/2^64 < 2^64)]
          omega
        rw [condNE]
        simp [h]
      · exact Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩
    by_cases prod : 10*v < 2^64
    case neg =>
      rw [ite_eq_right prod, ite_eq_right prod]
      rw [ite_eq_left prod] at w11
      obtain ⟨f,walk,post⟩ := fail ha _ (h11.jump 22 44 (by decide))
      exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (walk))))))),post⟩
    rw [ite_eq_left prod,ite_eq_left prod]
    rw [ite_eq_right (not_not_intro prod)] at w11
    let s12 := s11.advancePC
    have h12 : Ready e a 12 s12 := h11.next
    have save12_0 : get s12 0 = addr (a.left+i) := by
      simp (config := {decide := true}) only [s12,s11,s10,save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save12_1 : get s12 1 = addr (n+1) := by
      simp (config := {decide := true}) only [s12,s11,s10,save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save12_9 : get s12 9 = addr v := by
      simp (config := {decide := true}) only [s12,s11,s10,save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save12_11 : get s12 11 = 10 := by
      simp (config := {decide := true}) only [s12,s11,s10,save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save12_10 : get s12 10 = addr b - 48 := by
      simp (config := {decide := true}) only [s12,s11,s10,save9_0,save9_1,save9_9,save9_11,save9_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    change Fragment e s11 s12 (quiet e 11) at w11
    clear_value s12
    have x12_9 : get s12 9 = addr v := by
      simp (config := {decide := true}) only [save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have x12_11 : get s12 11 = 10 := by
      simp (config := {decide := true}) only [save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s13 := (put s12 9 (addr (10*v))).advancePC
    have op12 : e.prog.evalInst instrs[12]! s12 = s13 := by
      unfold s13
      rw [lowStep,x12_9,x12_11,Nat.mul_comm]
      unfold addr
      rw [BitVec.ofNat_mul]
      rfl
    have w12 : Fragment e s12 s13 (quiet e 12) :=
      one (s := s12) (i := ⟨12,by decide⟩) ha.1 (h12.mem.symm ▸ ha.2.loaded) h12.running h12.pc rfl rfl
        op12 (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
    have h13 : Ready e a 13 s13 := h12.update 9 _ (by decide) (by decide)
    have x13_9 : get s13 9 = addr (10*v) := by
      simp (config := {decide := true}) only [s13,save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have x13_10 : get s13 10 = addr b - 48 := by
      simp (config := {decide := true}) only [s13,save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]

    have off : addr b - 48 = addr (b-48) := by
      rw [← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      have : (48 : BitVec 64).toNat = 48 := rfl
      omega
    have db : get s13 10 = addr (b-48) := x13_10.trans off
    let s14 := ((put s13 9 (addr (10*v+(b-48)))).setPState ((AddWithCarry64 (addr (10*v)) (addr (b-48)) false).2)).advancePC
    have op13 : e.prog.evalInst instrs[13]! s13 = s14 := by
      unfold s14
      rw [plusStep,x13_9,db]
      unfold addr
      rw [BitVec.ofNat_add]
    have w13 : Fragment e s13 s14 (quiet e 13) :=
      one (s := s13) (i := ⟨13,by decide⟩) ha.1 (h13.mem.symm ▸ ha.2.loaded) h13.running h13.pc rfl rfl
        op13 (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
    have h14 : Ready e a 14 s14 := by
      have hx := h13.update 9 (addr (10*v+(b-48))) (by decide) (by decide)
      exact ⟨hx.pc,hx.running,hx.mem,hx.sp,hx.fp,hx.out,hx.saved⟩
    have w14 : Fragment e s14 (if ¬(10*v+(b-48) < 2^64) then s14.setPC (s14.pc+(32)) else s14.advancePC) (quiet e 14) := by
      apply one (s := s14) (i := ⟨14,by decide⟩) ha.1 (h14.mem.symm ▸ ha.2.loaded) h14.running h14.pc rfl rfl
      · change (if ConditionHolds .CS s14.pstate then s14.setPC (s14.pc+(32)) else s14.advancePC) = _
        change (if ConditionHolds .CS (AddWithCarry64 (addr (10*v)) (addr (b-48)) false).2 then _ else _) = _
        rw [condCS,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt prod,
          Nat.mod_eq_of_lt (by omega : b-48 < 2^64)]
        simp only [decide_eq_true_eq,Nat.not_lt]
      · exact Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩
    by_cases ok : 10*v+(b-48) < 2^64
    case neg =>
      rw [ite_eq_right ok, ite_eq_right ok]
      rw [ite_eq_left ok] at w14
      obtain ⟨f,walk,post⟩ := fail ha _ (h14.jump 22 32 (by decide))
      exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (w13 _ _ (w14 _ _ (walk)))))))))),post⟩
    rw [ite_eq_left ok,ite_eq_left ok]
    rw [ite_eq_right (not_not_intro ok)] at w14
    let s15 := s14.advancePC
    have h15 : Ready e a 15 s15 := h14.next
    have save15_0 : get s15 0 = addr (a.left+i) := by
      simp (config := {decide := true}) only [s15,s14,s13,save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save15_1 : get s15 1 = addr (n+1) := by
      simp (config := {decide := true}) only [s15,s14,s13,save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save15_9 : get s15 9 = addr (10*v+(b-48)) := by
      simp (config := {decide := true}) only [s15,s14,s13,save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have save15_11 : get s15 11 = 10 := by
      simp (config := {decide := true}) only [s15,s14,s13,save12_0,save12_1,save12_9,save12_11,save12_10,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    change Fragment e s14 s15 (quiet e 14) at w14
    clear_value s15
    have x15_0 : get s15 0 = addr (a.left+i) := by
      simp (config := {decide := true}) only [save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s16 := (put s15 0 (addr (a.left+(i+1)))).advancePC
    have op15 : e.prog.evalInst instrs[15]! s15 = s16 := by
      unfold s16
      change e.prog.evalInst (immOp .ADD 0 0 1) _ = _
      rw [incStep,x15_0,← Nat.add_assoc]
      unfold addr
      rw [BitVec.ofNat_add (a.left+i) 1]
      rfl
    have w15 : Fragment e s15 s16 (quiet e 15) :=
      one (s := s15) (i := ⟨15,by decide⟩) ha.1 (h15.mem.symm ▸ ha.2.loaded) h15.running h15.pc rfl rfl
        op15 (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
    have h16 : Ready e a 16 s16 := h15.update 0 _ (by decide) (by decide)
    have x16_1 : get s16 1 = addr (n+1) := by
      simp (config := {decide := true}) only [s16,save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s17 := (put s16 1 (addr n)).advancePC
    have op16 : e.prog.evalInst instrs[16]! s16 = s17 := by
      unfold s17
      change e.prog.evalInst (immOp .SUB 1 1 1) _ = _
      rw [decStep,x16_1]
      unfold addr
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = (1 : BitVec 64) from rfl, BitVec.add_sub_cancel]
    have w16 : Fragment e s16 s17 (quiet e 16) :=
      one (s := s16) (i := ⟨16,by decide⟩) ha.1 (h16.mem.symm ▸ ha.2.loaded) h16.running h16.pc rfl rfl
        op16 (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
    have h17 : Ready e a 17 s17 := h16.update 1 _ (by decide) (by decide)
    have x17_1 : get s17 1 = addr n := by
      simp (config := {decide := true}) only [s17,s16,save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    let s18 := (s17.setPState ((AddWithCarry64 (addr n) (~~~0#64) true).2)).advancePC
    have op17 : e.prog.evalInst instrs[17]! s17 = s18 := by
      unfold s18
      rw [← x17_1]
      rfl
    have w17 : Fragment e s17 s18 (quiet e 17) :=
      one (s := s17) (i := ⟨17,by decide⟩) ha.1 (h17.mem.symm ▸ ha.2.loaded) h17.running h17.pc rfl rfl
        op17 (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
    have h18 : Ready e a 18 s18 := h17.flags ((AddWithCarry64 (addr n) (~~~0#64) true).2)
    have w18 : Fragment e s18 (if n ≠ 0 then s18.setPC (s18.pc+(-52)) else s18.advancePC) (quiet e 18) := by
      apply one (s := s18) (i := ⟨18,by decide⟩) ha.1 (h18.mem.symm ▸ ha.2.loaded) h18.running h18.pc rfl rfl
      · change (if ConditionHolds .NE s18.pstate then s18.setPC (s18.pc+(-52)) else s18.advancePC) = _
        change (if ConditionHolds .NE (AddWithCarry64 (addr n) (~~~0#64) true).2 then _ else _) = _
        have h : addr n = 0#64 ↔ n = 0 := by
          have := countBound he
          rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_zero,Nat.mod_eq_of_lt (by omega)]
        rw [condNE]
        simp [h]
      · exact Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩
    have x18_0 : get s18 0 = addr (a.left+(i+1)) := by
      simp (config := {decide := true}) only [s18,s17,s16,save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have x18_1 : get s18 1 = addr n := by
      simp (config := {decide := true}) only [s18,s17,s16,save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have x18_9 : get s18 9 = addr (10*v+(b-48)) := by
      simp (config := {decide := true}) only [s18,s17,s16,save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]
    have x18_11 : get s18 11 = 10 := by
      simp (config := {decide := true}) only [s18,s17,s16,save15_0,save15_1,save15_9,save15_11,getNext,getPS,getPutSame,getPutOther,l,cnt,val,ten]

    let last := if n ≠ 0 then s18.setPC (s18.pc + (-52)) else s18.advancePC
    have hl : Ready e a (if n = 0 then 19 else 5) last := by
      by_cases hn : n = 0
      · simpa only [last, ite_eq_right (not_not_intro hn), ite_eq_left hn] using h18.next
      · simpa only [last, ite_eq_right hn, ite_eq_left hn] using h18.jump 5 (-52) (by decide)
    have eq (j : Nat) : get last j = get s18 j := by unfold last; split <;> simp only [getPc,getNext]
    obtain ⟨f,walk,post⟩ := ih (i+1) _ (by omega) ok last hl
      ((eq 0).trans x18_0) ((eq 1).trans x18_1) ((eq 9).trans x18_9) ((eq 11).trans x18_11)
    exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (w13 _ _ (w14 _ _ (w15 _ _ (w16 _ _ (w17 _ _ (w18 _ _ (walk)))))))))))))),post⟩


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  rw [ref_eq,footprint]
  let s0 := e.state
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  have q : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  have l : get s0 0 = addr a.left := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 1 (addr a.count)).advancePC
  have loc0 : get s0 1 + 0 = addr a.query := by rw [q];exact BitVec.add_zero _
  have can0 : s0.mem.canRead (get s0 1 + 0) 8 = true := by
    rw [loc0,h0.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 8) hj)))
  have read0 : e.prog.evalInst (field 1 1 0) s0 = s1 := by
    unfold s1
    rw [loadField _ _ _ _ _ can0,loc0,h0.mem,uintRead e ha,he.countEq]
  have w0 : Fragment e s0 s1 (readLog e 0 a.query) :=
    one (s := s0) (i := ⟨0,by decide⟩) ha.1 (h0.mem.symm ▸ ha.2.loaded) h0.running h0.pc rfl rfl
      read0 (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc0,rfl⟩)
  have h1 : Ready e a 1 s1 := h0.update 1 _ (by decide) (by decide)
  have x1_1 : get s1 1 = addr a.count := by simp (config := {decide := true}) only [s1,getNext,getPutSame]
  let s2 := (s1.setPState ((AddWithCarry64 (addr a.count) (~~~0#64) true).2)).advancePC
  have op1 : e.prog.evalInst instrs[1]! s1 = s2 := by
    unfold s2
    rw [← x1_1]
    rfl
  have w1 : Fragment e s1 s2 (quiet e 1) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 (h1.mem.symm ▸ ha.2.loaded) h1.running h1.pc rfl rfl
      op1 (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have h2 : Ready e a 2 s2 := h1.flags ((AddWithCarry64 (addr a.count) (~~~0#64) true).2)
  have w2 : Fragment e s2 (if a.count = 0 then s2.setPC (s2.pc+(80)) else s2.advancePC) (quiet e 2) := by
    apply one (s := s2) (i := ⟨2,by decide⟩) ha.1 (h2.mem.symm ▸ ha.2.loaded) h2.running h2.pc rfl rfl
    · change (if ConditionHolds .EQ s2.pstate then s2.setPC (s2.pc+(80)) else s2.advancePC) = _
      change (if ConditionHolds .EQ (AddWithCarry64 (addr a.count) (~~~0#64) true).2 then _ else _) = _
      have h : addr a.count = 0#64 ↔ a.count = 0 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_zero,Nat.mod_eq_of_lt (countBound he)]
      rw [condEQ]; simp only [decide_eq_true_eq,h]
    · exact Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩

  by_cases empty : a.count = 0
  · rw [ite_eq_left empty,ite_eq_left empty]
    rw [ite_eq_left empty] at w2
    obtain ⟨f,walk,post⟩ := fail ha _ (h2.jump 22 80 (by decide))
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ walk)),post⟩
  rw [ite_eq_right empty,ite_eq_right empty]
  rw [ite_eq_right empty] at w2
  let s3 := s2.advancePC
  have h3 : Ready e a 3 s3 := h2.next
  let s4 := (put s3 9 (0)).advancePC
  have op3 : e.prog.evalInst instrs[3]! s3 = s4 := by
    exact movZStep e.prog s3 9 0
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc rfl rfl
      op3 (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have h4 : Ready e a 4 s4 := h3.update 9 _ (by decide) (by decide)
  let s5 := (put s4 11 (10)).advancePC
  have op4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    exact movZStep e.prog s4 11 10
  have w4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
      op4 (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have h5 : Ready e a 5 s5 := h4.update 11 _ (by decide) (by decide)

  have start : Ready e a (if a.count = 0 then 19 else 5) s5 := by rw [ite_eq_right empty]; exact h5
  have rest := loop he ha a.count 0 0 (by omega) (by decide) s5 start
  have run : Runs e m a s5 (scan m a 0 0 a.count) (path e m a 0 0 a.count) := by
    apply rest <;> simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPS,
      getPutSame,getPutOther,Nat.add_zero,l]
  obtain ⟨f,walk,post⟩ := run
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ walk)))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+1 ≤ a.count ∧ x = ⟨false,addr (a.left+d),1⟩) ∨
      ∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+1 ≤ a.count ∧ x = ⟨false,addr (a.left+d),1⟩) ∨
      ∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))


private theorem Safe.weaken {e : Env} {a : Args} {l : List Event} {small large : Nat}
    (h : Safe e a l small) (le : small ≤ large) : Safe e a l large :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have miss : Safe e a (failLog e) 2 := (nil.skip 23).skip 22
  have aux (k d v : Nat) (fit : d+k ≤ a.count) :
      Safe e a (path e m a d v k) (14*k+3) := by
    induction k generalizing d v with
    | zero =>
      exact ((nil.skip 21).skip 20).add 19 [⟨true,addr a.out,8⟩] (by simp)
    | succ k ih =>
      rw [path]
      dsimp only
      have readByte {l : List Event} {f : Nat} (h : Safe e a l f) :
          Safe e a (byteLog e 5 (a.left+d) :: l) (f+1) :=
        h.add 5 _ (fun _ hx => Or.inr (Or.inl ⟨d,by omega,List.mem_singleton.mp hx⟩))
      apply Safe.weaken (small := 14*k+3+14) _ (by omega)
      apply readByte
      apply Safe.skip
      apply Safe.skip
      apply Safe.skip
      split
      case isFalse => exact miss.weaken (by omega)
      apply Safe.skip
      apply Safe.skip
      apply Safe.skip
      split
      case isFalse => exact miss.weaken (by omega)
      apply Safe.skip
      apply Safe.skip
      apply Safe.skip
      split
      case isFalse => exact miss.weaken (by omega)
      exact ((((ih (d+1) _ (by omega)).skip 18).skip 17).skip 16).skip 15
  unfold footprint stepBound
  split
  · exact (((miss.skip 2).skip 1).query 0 0 (by decide)).weaken (by omega)
  · exact (((((aux a.count 0 0 (by omega)).skip 4).skip 3).skip 2).skip 1).query 0 0 (by decide)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · have : j = 0 := by have := List.mem_range.mp hj; change j < 1 at this; omega
    subst j
    exact Or.inl (by simpa [addr] using byteWithin he.leftFit hd)
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,post,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨post, fun q hq => Or.inl (access (e := e) he hs true q hq),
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


  have agree (i : Nat) (lt : i < a.count) : digit m₁ a i = digit m₂ a i := by
    unfold digit byteAt
    rw [hm _ (Or.inl (byteWithin he.leftFit (by omega : i+1 ≤ a.count))) (fun h => h)]
  have aux (k d v : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d v k = path e₂ m₂ a d v k := by
    induction k generalizing d v with
    | zero => simp [path,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same (x : Nat) := ih (d+1) x (by omega)
      have eq := agree d (by omega)
      simp only [path,byteLog,failLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,eq,same]
  have all := aux a.count 0 0 (by omega)
  simp only [footprint,all,readLog,failLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.AppDecimal.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 96 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.left)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 96
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 96 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 96),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 96 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.AppDecimal
