import LanternReference.GetMaxPayloadGasLimit
import LanternReference.CommitteeFraction
import LanternModels.ARM64.lantern_committee_fractionImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.CommitteeFraction

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CommitteeFraction
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_committee_fraction.words0
  | .minimal => lantern_committee_fraction.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 3) (.Offset (r 2) 0)

private abbrev shift (p : Preset) : Instr :=
  .bitfield .W64 .UBFM (r 3) (r 3) (if p = .mainnet then 5 else 3) 63

private abbrev high : Instr := .dataProc3 .W64 .UMULH (r 5) (r 3) (r 4) .xzr
private abbrev low : Instr := .dataProc3 .W64 .MADD (r 3) (r 3) (r 4) .xzr
private abbrev divide : Instr := .dataProc2 .W64 .UDIV (r 3) (r 3) (r 4)

def instrs (p : Preset) : Array Instr :=
  #[field 3 0 0, shift p, field 4 1 0, high, .addSubImm .W64 .SUBS .xzr (r 5) 0 false,
    .bCond .NE 28, low, movZ 4 100, divide, publish, movZ 0 0, retInst, movZ 0 4, retInst]

theorem decoded (p : Preset) (i : Fin 14) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by cases p <;> decide +revert

def program (p : Preset) (e : Env) : Program := .ofWords e.base (words p).toList

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 56
  prog : e.prog = program p e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Preset} (h : Image p e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 14} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases p <;> exact i.isLt⟩]
  have ix : i.val < (words p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 3))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Preset} (h : Image p e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 56 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 56 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 14}
    {p : Preset} (hi : Image p e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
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
  [⟨pcAt e 9,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 10, quiet e 11]

private def Post (a : Args) (n : Option Nat) (status : Nat) (mem : Lantern.Reference.Memory) : Prop :=
  match n with
  | none => status = Status.INVALID_OVERFLOW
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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 9 b)
    (n : Nat) (bound : n < 2^64) (index : get b 3 = addr n) :
    Runs e m a b (some n) (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 10 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 11 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨11,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 11 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 9,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨9,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 10) :=
    one (s := c) (i := ⟨10,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  rw [← condEQ]
  rfl

def failLog (e : Env) := [quiet e 12, quiet e 13]

private theorem fail {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (b : State) (h : Ready e a 12 b) :
    Runs e m a b none (failLog e) := by
  let d := (put b 0 4).advancePC
  have hd : Ready e a 13 d := h.update 0 4 (by decide) (by decide)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have w : Fragment e b d (quiet e 12) :=
    one (s := b) (i := ⟨12,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog b 0 4) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let f := d.setPC (ret e)
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,hd.saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨13,by decide⟩) ha.1 loaded hd.pc
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) hd.running
    hit (by rfl) (by rw [last]; exact hd.running)
  have obs : e.mkEvent retInst d = quiet e 13 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩
  rw [last,obs] at done
  refine ⟨f,w _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_⟩
  · intro j lo up
    exact hd.saved j (by omega) (by omega)
  · exact hd.saved 18 (by decide) (by decide)
  · change (get f 0).toNat = Status.INVALID_OVERFLOW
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
    p.evalInst high s =
      (put s 5 (addr (((get s 3).toNat * (get s 4).toNat) / 2^64))).advancePC := by
  change p.evalInst (.dataProc3 .W64 .UMULH (r 5) (r 3) (r 4) .xzr) s = _
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, umulh_val]

private theorem lowStep (p : Program) (s : State) :
    p.evalInst low s = (put s 3 (get s 3 * get s 4)).advancePC := by
  change p.evalInst (.dataProc3 .W64 .MADD (r 3) (r 3) (r 4) .xzr) s = _
  have hz : s.readReg64 .xzr = 0#64 := rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, hz, BitVec.zero_add]

private theorem Ready.next {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s) :
    Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (ps : PState) : Ready e a (i+1) (s.setPState ps).advancePC :=
  ⟨advancePcAt (s := s.setPState ps) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩


private theorem shiftStep (p : Preset) (prog : Program) (s : State) :
    prog.evalInst (shift p) s =
      (put s 3 (get s 3 >>> ComputeEpochAtSlot.log2SlotsPerEpoch p)).advancePC := by
  have h : evalBitfield .W64 .UBFM (s.readReg .W64 (r 3)) (s.readReg .W64 (r 3))
      (if p = .mainnet then 5 else 3) 63 =
      get s 3 >>> ComputeEpochAtSlot.log2SlotsPerEpoch p := by
    cases p <;> simp [evalBitfield, State.readReg, State.readReg64, r, Lantern.Proofs.ARM64.lantern_app_store_slot.get, ComputeEpochAtSlot.log2SlotsPerEpoch,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  simp only [Program.evalInst,shift,execInstWithSvc,execBitfield,h,State.writeReg]

private theorem divideStep (prog : Program) (s : State) (h : get s 4 = 100) :
    prog.evalInst divide s = (put s 3 (get s 3 / 100)).advancePC := by
  change (put s 3 (if get s 4 == 0#64 then 0#64 else get s 3 / get s 4)).advancePC = _
  rw [h]; rfl

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 a.total :: quiet e 1 :: readLog e 2 a.percent :: quiet e 3 ::
    quiet e 4 :: quiet e 5 :: if product m a < 2^64 then
      quiet e 6 :: quiet e 7 :: quiet e 8 :: finishLog e a
    else failLog e

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  rw [ref_eq,footprint]
  let s0 := e.state
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩

  have total : get s0 0 = addr a.total := ha.2.argRegs 0 (by simp [argsList])
  have percent : get s0 1 = addr a.percent := ha.2.argRegs 1 (by simp [argsList])
  have hw := weight_lt m a
  have hb := SeenSize.u64At_lt m a.percent
  have lim : product m a < 2^64 * 2^64 := by
    unfold product
    have h : weight m a * u64At m a.percent ≤ (2^64-1)*(2^64-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have loc0 : get s0 0 + 0 = addr a.total := by rw [total];exact BitVec.add_zero _
  have can0 : s0.mem.canRead (get s0 0 + 0) 8 = true := by
    rw [loc0,h0.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (Or.inl (addr_within_sub he.totalFit (by decide : 0+8 ≤ 8) hj)))
  let s1 := (put s0 3 (addr (u64At m a.total))).advancePC
  have op0 : e.prog.evalInst (instrs a.preset)[0]! s0 = s1 := by
    change e.prog.evalInst (field 3 0 0) s0 = _
    rw [loadField _ _ _ _ _ can0,loc0,h0.mem,uintRead e ha]
  have w0 : Fragment e s0 s1 (readLog e 0 a.total) :=
    one (s := s0) (i := ⟨0,by decide⟩) ha.1 (h0.mem.symm ▸ ha.2.loaded) h0.running h0.pc rfl rfl
      (op0) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc0,rfl⟩)
  have h1 : Ready e a 1 s1 := h0.update 3 _ (by decide) (by decide)
  have x1 : get s1 3 = addr (u64At m a.total) := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))
  let s2 := (put s1 3 (addr (weight m a))).advancePC
  have op1 : e.prog.evalInst (instrs a.preset)[1]! s1 = s2 := by
    change e.prog.evalInst (shift a.preset) s1 = _
    rw [shiftStep,x1]
    have eq : addr (u64At m a.total) >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (weight m a) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
      rfl
    rw [eq]
  have w1 : Fragment e s1 s2 (quiet e 1) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 (h1.mem.symm ▸ ha.2.loaded) h1.running h1.pc rfl rfl
      (op1) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have h2 : Ready e a 2 s2 := h1.update 3 _ (by decide) (by decide)
  have x2 : get s2 3 = addr (weight m a) := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))
  have b2 : get s2 1 = addr a.percent := by
    simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,percent]
  have loc2 : get s2 1 + 0 = addr a.percent := by rw [b2];exact BitVec.add_zero _
  have can2 : s2.mem.canRead (get s2 1 + 0) 8 = true := by
    rw [loc2,h2.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (Or.inr (addr_within_sub he.percentFit (by decide : 0+8 ≤ 8) hj)))
  let s3 := (put s2 4 (addr (u64At m a.percent))).advancePC
  have op2 : e.prog.evalInst (instrs a.preset)[2]! s2 = s3 := by
    change e.prog.evalInst (field 4 1 0) s2 = _
    rw [loadField _ _ _ _ _ can2,loc2,h2.mem,uintRead e ha]
  have w2 : Fragment e s2 s3 (readLog e 2 a.percent) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 (h2.mem.symm ▸ ha.2.loaded) h2.running h2.pc rfl rfl
      (op2) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc2,rfl⟩)
  have h3 : Ready e a 3 s3 := h2.update 4 _ (by decide) (by decide)
  have x3 : get s3 4 = addr (u64At m a.percent) := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))
  have t3 : get s3 3 = addr (weight m a) := by
    simp (config := {decide := true}) only [s3,getNext,getPutOther,x2]
  let s4 := (put s3 5 (addr (product m a / 2^64))).advancePC
  have op3 : e.prog.evalInst (instrs a.preset)[3]! s3 = s4 := by
    change e.prog.evalInst high s3 = _
    rw [highStep,x3,t3,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hb]
    rfl
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc rfl rfl
      (op3) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have h4 : Ready e a 4 s4 := h3.update 5 _ (by decide) (by decide)
  have x4 : get s4 5 = addr (product m a / 2^64) := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))

  let ps := (AddWithCarry64 (addr (product m a / 2^64)) (~~~0#64) true).2
  let s5 := (s4.setPState ps).advancePC
  have op4 : e.prog.evalInst (instrs a.preset)[4]! s4 = s5 := by
    unfold s5 ps
    rw [← x4]
    rfl
  have w4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
      (op4) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)

  have h5 : Ready e a 5 s5 := h4.flags ps
  have w5 : Fragment e s5 (if ¬product m a < 2^64 then s5.setPC (s5.pc+28) else s5.advancePC) (quiet e 5) := by
    apply one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc rfl rfl
    · change (if ConditionHolds .NE ps then s5.setPC (s5.pc+28) else s5.advancePC) = _
      have h : addr (product m a/2^64) = 0#64 ↔ product m a < 2^64 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_zero,
          Nat.mod_eq_of_lt (by omega : product m a/2^64 < 2^64)]
        omega
      unfold ps
      rw [condNE]
      simp [h]
    · exact Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩
  by_cases fits : product m a < 2^64
  case neg =>
    rw [ite_eq_right fits,ite_eq_right fits]
    rw [ite_eq_left fits] at w5
    obtain ⟨f,walk,post⟩ := fail ha _ (h5.jump 12 28 (by decide))
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (walk)))))),post⟩
  rw [ite_eq_left fits,ite_eq_left fits]
  rw [ite_eq_right (not_not_intro fits)] at w5
  let s6 := s5.advancePC
  have h6 : Ready e a 6 s6 := h5.next
  have t6 : get s6 3 = addr (weight m a) := by
    simp (config := {decide := true}) only [s6,s5,s4,getNext,getPS,getPutOther,t3]
  have b6 : get s6 4 = addr (u64At m a.percent) := by
    simp (config := {decide := true}) only [s6,s5,s4,getNext,getPS,getPutOther,x3]
  let s7 := (put s6 3 (addr (product m a))).advancePC
  have op6 : e.prog.evalInst (instrs a.preset)[6]! s6 = s7 := by
    change e.prog.evalInst low s6 = _
    rw [lowStep,t6,b6,← BitVec.ofNat_mul]
    rfl
  have w6 : Fragment e s6 s7 (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) ha.1 (h6.mem.symm ▸ ha.2.loaded) h6.running h6.pc rfl rfl
      (op6) (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have h7 : Ready e a 7 s7 := h6.update 3 _ (by decide) (by decide)
  have x7 : get s7 3 = addr (product m a) := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))
  let s8 := (put s7 4 (100)).advancePC
  have op7 : e.prog.evalInst (instrs a.preset)[7]! s7 = s8 := by
    exact movZStep e.prog s7 4 100
  have w7 : Fragment e s7 s8 (quiet e 7) :=
    one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded) h7.running h7.pc rfl rfl
      (op7) (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have h8 : Ready e a 8 s8 := h7.update 4 _ (by decide) (by decide)
  have x8 : get s8 4 = 100 := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))
  have t8 : get s8 3 = addr (product m a) := by
    simp (config := {decide := true}) only [s8,getNext,getPutOther,x7]
  let s9 := (put s8 3 (addr (product m a / 100))).advancePC
  have op8 : e.prog.evalInst (instrs a.preset)[8]! s8 = s9 := by
    change e.prog.evalInst divide s8 = _
    rw [divideStep _ _ x8,t8]
    have hv : addr (product m a) / 100 = addr (product m a / 100) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt (by omega : product m a / 100 < 2^64)]
      rfl
    rw [hv]
  have w8 : Fragment e s8 s9 (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc rfl rfl
      (op8) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have h9 : Ready e a 9 s9 := h8.update 3 _ (by decide) (by decide)
  have x9 : get s9 3 = addr (product m a / 100) := getNext _ _ |>.trans (getPutSame _ _ _ (by decide))
  obtain ⟨f,walk,post⟩ := finish he ha _ h9 _ (by omega : product m a / 100 < 2^64) x9
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (walk))))))))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses, x = ⟨true,addr a.out,8⟩ ∨
    x = ⟨false,addr a.total,8⟩ ∨ x = ⟨false,addr a.percent,8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_ : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint
  split <;> refine ⟨?_,rfl,?_,by simp [stepBound,finishLog,failLog]⟩
  all_goals
    intro x hx
    simp [finishLog,failLog,readLog,quiet] at hx
    repeat' first | (solve | simp) | (subst x; simp [readLog,quiet]) | rcases hx with rfl|hx

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl|rfl|rfl
  · exact addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.totalFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.percentFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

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
  unfold footprint
  rw [sameProduct he hm]
  simp only [readLog,quiet,finishLog,failLog,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.CommitteeFraction.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .mainnet).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 56 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.total)).write 1 (addr sampleArgs.percent)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 56
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 56 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 56),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]; exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 56 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 56 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 56))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 56 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.CommitteeFraction
