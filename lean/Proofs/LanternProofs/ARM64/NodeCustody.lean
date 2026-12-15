import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeCustody
import LanternModels.ARM64.lantern_node_custodyImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeCustody

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeCustody
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 15*a.count+26

def words (p : Preset) := match p with
  | .mainnet => lantern_node_custody.words0
  | .minimal => lantern_node_custody.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 14) (.Offset (r 3) 0)

private abbrev page (p : Preset) : Instr :=
  .addSubImm .W64 .ADD (r 12) (r 0) (if p == .mainnet then 128 else 1) true
private abbrev address : Instr := .addSubShift .W64 .ADD (r 15) (r 12) (r 15) .LSL 7
private abbrev divide : Instr := .dataProc2 .W64 .UDIV (r 16) (r 14) (r 9)
private abbrev lower : Instr := .condSelect .W64 .CSEL (r 16) (r 9) (r 16) .CC
private abbrev upper : Instr := .condSelect .W64 .CSEL (r 14) (r 15) (r 16) .HI

def instrs (p : Preset) : Array Instr :=
  #[field 9 2 0, field 10 1 4240, field 11 1 4248,
    regOp .ADD (r 10) (r 1) (r 10), page p, field 13 12 304,
    field 12 12 296, regOp .ADD (r 12) (r 0) (r 12), movZ 14 0,
    movZ 17 0, .cbz .W64 false (r 11) 60, field 15 10 8,
    regOp .SUBS .xzr (r 15) (r 9), .bCond .LS 36, movZ 17 1,
    field 15 10 0, regOp .SUBS .xzr (r 15) (r 13), .bCond .CS 20,
    address, field 15 15 80, regOp .ADDS (r 14) (r 14) (r 15),
    .bCond .CS 76, immOp .ADD 10 10 136, immOp .SUB 11 11 1,
    .b (-56), .cbz .W64 false (r 17) 44, field 9 1 1112,
    field 15 1 1024, .cbz .W64 false (r 9) 56, divide,
    field 9 1 1104, regOp .SUBS .xzr (r 16) (r 9), lower,
    regOp .SUBS .xzr (r 16) (r 15), upper, .b 8,
    movZ 14 0, publish, movZ 0 0,
    retInst, movZ 0 4, retInst,
    movZ 0 60, retInst]

theorem decoded (p : Preset) (i : Fin 44) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 176
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Preset} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 44} (pc : s.pc = pcAt e i.val) :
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
    (hc : s.mem.canWrite (get s 3) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 14))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 3#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 176 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 176 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 44}
    {p : Preset} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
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
  right : get s 1 = addr a.node
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 37,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 38, quiet e 39]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (ans : Answer) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    outcome ans m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 10 10 136) s = (put s 10 (get s 10 + 136)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem publishResult {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 37 b)
    (n : Nat) (bound : n < 2^64) (index : get b 14 = addr n) :
    Runs e m a b (.ok n) (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 38 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 39 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨39,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 39 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 37,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨37,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 3)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 38) :=
    one (s := c) (i := ⟨38,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : 9 ≤ dst ∧ dst < 18)
    (hi : i < 44) (op : (instrs a.preset)[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b := by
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : 9 ≤ dst ∧ dst < 18)
    (hi : i < 44) (op : Instr) (hw : (instrs a.preset)[i]! = op)
    (heval : e.prog.evalInst op s = (put s dst v).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := (put s dst v).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [hw]
    · exact hx
    · exact hy
    · exact heval
    · exact hQuiet
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩


private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega

private theorem subtractStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1#64)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1#64) true).1).advancePC = _
  rw [subResult]

def overflowLog (e : Env) := [quiet e 40,quiet e 41]
def invalidLog (e : Env) := [quiet e 42,quiet e 43]


def endLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Bool) :=
  quiet e 25 :: (if l then readLog e 26 (a.node+1112) :: readLog e 27 (a.node+1024) :: quiet e 28 ::
      (if divisor m a = 0 then invalidLog e
    else quiet e 29 :: readLog e 30 (a.node+1104) :: quiet e 31 ::
      quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: finishLog e a) else quiet e 36 :: finishLog e a)

def advanceLog (e : Env) (tail : List Event) := quiet e 22 :: quiet e 23 :: quiet e 24 ::
      tail

def bodyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i b : Nat)
    (next : List Event) (live : List Event) (inc : List Event) :=
  readLog e 11 (proposer a i+8) :: quiet e 12 :: quiet e 13 ::
      (if active m a i then
    quiet e 14 :: readLog e 15 (proposer a i+0) :: quiet e 16 ::
      quiet e 17 :: (if index m a i < a.size then
      quiet e 18 :: readLog e 19 (row a (index m a i)+80) :: quiet e 20 ::
      quiet e 21 :: (if b+balance m a (index m a i) < 2^64 then inc else overflowLog e)
      else live)
    else next)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → Bool → List Event
  | _, 0, _, l => quiet e 10 :: endLog e m a l
  | i, n+1, b, l => quiet e 10 :: bodyLog e m a i b
      (advanceLog e (walkLog e m a (i+1) n b l))
      (advanceLog e (walkLog e m a (i+1) n b true))
      (advanceLog e (walkLog e m a (i+1) n (b+balance m a (index m a i)) true))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.epoch) :: readLog e 1 (a.node+4240) :: readLog e 2 (a.node+4248) ::
      quiet e 3 :: quiet e 4 :: readLog e 5 (a.state+(validatorsOffset a.preset+8)) ::
      readLog e 6 (a.state+validatorsOffset a.preset) :: quiet e 7 :: quiet e 8 ::
      quiet e 9 :: walkLog e m a 0 a.count 0 false

private theorem overflowExit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (b : State) (h : Ready e a 40 b) :
    Runs e m a b .overflow (overflowLog e) := by
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have pd : d.pc = pcAt e 41 := advancePcAt (s := put b 0 4) h.pc
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved j lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨41,by decide⟩) ha.1 loaded pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 41 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have step : Fragment e b d (quiet e 40) :=
    one (s := b) (i := ⟨40,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog b 0 4) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have mem (p : Lantern.Reference.Address) : f.mem.read8 p = m p := by
    change b.mem.read8 p = _
    rw [h.mem,ha.2.memory]
  refine ⟨f,step _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,⟨?_,mem⟩,fun p _ => mem p⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl

private theorem invalidExit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (b : State) (h : Ready e a 42 b) :
    Runs e m a b .invalid (invalidLog e) := by
  let d := (put b 0 60).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have pd : d.pc = pcAt e 43 := advancePcAt (s := put b 0 60) h.pc
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved j lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨43,by decide⟩) ha.1 loaded pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 43 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have step : Fragment e b d (quiet e 42) :=
    one (s := b) (i := ⟨42,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog b 0 60) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have mem (p : Lantern.Reference.Address) : f.mem.read8 p = m p := by
    change b.mem.read8 p = _
    rw [h.mem,ha.2.memory]
  refine ⟨f,step _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,⟨?_,mem⟩,fun p _ => mem p⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl


private theorem addressStep (p : Program) (s : State) :
    p.evalInst address s = (put s 15 (get s 12 + (get s 15 <<< (7 : Nat)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.writeReg,
    State.readReg, addWithCarry64_false_res]
  <;> rfl

private theorem pageStep (p : Program) (s : State) (pr : Preset) :
    p.evalInst (page pr) s = (put s 12 (get s 0 + addr (validatorsOffset pr - 296))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

private theorem divideStep (p : Program) (s : State) :
    p.evalInst divide s = (put s 16 (if get s 9 == 0#64 then 0#64 else get s 14 / get s 9)).advancePC := by rfl

private theorem plusStep (p : Program) (s : State) :
    p.evalInst (regOp .ADDS (r 14) (r 14) (r 15)) s =
      ((put s 14 (get s 14 + get s 15)).setPState
        (AddWithCarry64 (get s 14) (get s 15) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    evalAddSub, addWithCarry64_false_res]
  <;> rfl

private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds,subC,subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem lowerStep (p : Program) (s : State) :
    p.evalInst lower s =
      (put s 16 (if ConditionHolds .CC s.pstate then get s 9 else get s 16)).advancePC := by
  rfl

private theorem upperStep (p : Program) (s : State) :
    p.evalInst upper s =
      (put s 14 (if ConditionHolds .HI s.pstate then get s 15 else get s 16)).advancePC := by
  rfl


private theorem cbZero (p : Program) (s : State) (d : Nat) (off : BitVec 64) :
    p.evalInst (.cbz .W64 false (r d) off) s =
      if get s d == 0#64 then s.setPC (s.pc+off) else s.advancePC := by rfl

set_option maxHeartbeats 950000 in
private theorem clampExit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : Nat) (bound : b < 2^64)
    (s26 : State) (H26 : Ready e a 26 s26) (total : get s26 14 = addr b) :
    Runs e m a s26 (if divisor m a = 0 then .invalid else .ok (clamp m a b))
      (readLog e 26 (a.node+1112) :: readLog e 27 (a.node+1024) :: quiet e 28 ::
      (if divisor m a = 0 then invalidLog e else quiet e 29 :: readLog e 30 (a.node+1104) :: quiet e 31 ::
      quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: finishLog e a)) := by
  have small : (addr b).toNat = b := Nat.mod_eq_of_lt bound
  let s27 := (put s26 9 (addr (u64At m (a.node+1112)))).advancePC
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 9 1 1112 (a.node+1112)
    (by decide) (by decide) rfl (by rw [H26.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (show 1112+8 ≤ a.nodeBytes by have := he.pHeader;have := he.pRoom;omega) hj)))
  let s28 := (put s27 15 (addr (u64At m (a.node+1024)))).advancePC
  obtain ⟨step27,H28⟩ := readStep ha (s := s27) H27 15 1 1024 (a.node+1024)
    (by decide) (by decide) rfl (by rw [H27.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (show 1024+8 ≤ a.nodeBytes by have := he.pHeader;have := he.pRoom;omega) hj)))
  have den : get s28 9 = addr (divisor m a) := by simp (config := {decide := true}) only [s28, s27, getPc, getPS, getNext, getPutSame, getPutOther, divisor]
  have limit : get s28 15 = addr (groups m a) := by simp (config := {decide := true}) only [s28, s27, getPc, getPS, getNext, getPutSame, getPutOther, groups]
  have exactD : (addr (divisor m a)).toNat = divisor m a := word ..
  have exactG : (addr (groups m a)).toNat = groups m a := word ..
  have exactL : (addr (least m a)).toNat = least m a := word ..
  have zero : addr (divisor m a) = 0#64 ↔ divisor m a = 0 := by rw [← BitVec.toNat_inj,exactD];rfl
  have step28 : Fragment e s28 (e.prog.evalInst (.cbz .W64 false (r 9) 56) s28) (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 (H28.mem.symm ▸ ha.2.loaded) H28.running H28.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have br28 : e.prog.evalInst (.cbz .W64 false (r 9) 56) s28 =
      if divisor m a = 0 then s28.setPC (s28.pc+56) else s28.advancePC := by
    rw [cbZero]
    simp only [beq_iff_eq,den,zero]
  rw [br28] at step28
  by_cases z : divisor m a = 0
  · rw [ite_eq_left z] at step28
    simp only [ite_eq_left z]
    obtain ⟨f,walk,post⟩ := invalidExit ha _ (H28.jump 56 (j := 42) (by decide))
    exact ⟨f,step26 _ _ (step27 _ _ (step28 _ _ (walk))),post⟩

  rw [ite_eq_right z] at step28
  simp only [ite_eq_right z]
  let s29 := s28.advancePC
  have H29 := H28.follow
  have ratio : addr b / addr (divisor m a) = addr (b / divisor m a) := by
    rw [BitVec.udiv_def,small,exactD]
  have smallQ : (addr (b/divisor m a)).toNat = b/divisor m a :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) bound)
  have sumb : get s28 14 = addr b := by simp (config := {decide := true}) only [s28, s27, getPc, getPS, getNext, getPutSame, getPutOther, total]
  let s30 := (put s29 16 (addr (b/divisor m a))).advancePC
  have eval29 : e.prog.evalInst (divide) s29 = s30 := by
    rw [divideStep]
    simp (config := {decide := true}) only [s29, getPc, getPS, getNext, getPutSame, getPutOther, s30, sumb, den, beq_iff_eq, zero, z, ite_false, ratio]
    <;> rfl
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 16 (addr (b/divisor m a))
    (by decide) (by decide) (divide) rfl eval29 (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  let s31 := (put s30 9 (addr (u64At m (a.node+1104)))).advancePC
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 9 1 1104 (a.node+1104)
    (by decide) (by decide) rfl (by rw [H30.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (show 1104+8 ≤ a.nodeBytes by have := he.pHeader;have := he.pRoom;omega) hj)))
  have q : get s31 16 = addr (b/divisor m a) := by simp (config := {decide := true}) only [s31, s30, getPc, getPS, getNext, getPutSame, getPutOther]
  have lo : get s31 9 = addr (least m a) := by simp (config := {decide := true}) only [s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, least]
  have hi : get s31 15 = addr (groups m a) := by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, limit]
  let t := max (b / divisor m a) (least m a)
  have smallT : (addr t).toNat = t := Nat.mod_eq_of_lt (by
    have h := SeenSize.u64At_lt m (a.node+1104)
    have u := Nat.div_le_self b (divisor m a)
    unfold t least
    omega)
  let s32 := (s31.setPState (AddWithCarry64 (addr (b/divisor m a)) (~~~(addr (least m a))) true).2).advancePC
  have cmp31 : e.prog.evalInst (regOp .SUBS .xzr (r 16) (r 9)) s31 = s32 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s32, q, lo]
    <;> rfl
  have step31 : Fragment e s31 s32 (quiet e 31) :=
    one (s := s31) (i := ⟨31,by decide⟩) ha.1 (H31.mem.symm ▸ ha.2.loaded) H31.running H31.pc
      rfl rfl cmp31 (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  have H32 : Ready e a 32 s32 :=
    H31.flags _
  have selectLo : ConditionHolds .CC s32.pstate = decide (b/divisor m a < least m a) := by
    change ConditionHolds .CC (AddWithCarry64 (addr (b/divisor m a)) (~~~(addr (least m a))) true).2 = _
    rw [condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,smallQ,exactL]
  let s33 := (put s32 16 (addr t)).advancePC
  have eval32 : e.prog.evalInst (lower) s32 = s33 := by
    rw [lowerStep,selectLo]
    simp only [decide_eq_true_eq]
    have hl : get s32 9 = addr (least m a) := by simp only [s32,getNext,getPS,lo]
    have hq : get s32 16 = addr (b/divisor m a) := by simp only [s32,getNext,getPS,q]
    rw [hl,hq]
    change _ = (put s32 16 (addr t)).advancePC
    split
    next lt => rw [show t = least m a from Nat.max_eq_right (by omega)]
    next lt => rw [show t = b/divisor m a from Nat.max_eq_left (by omega)]
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 16 (addr t)
    (by decide) (by decide) (lower) rfl eval32 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  have mid : get s33 16 = addr t := by simp (config := {decide := true}) only [s33, s32, getPc, getPS, getNext, getPutSame, getPutOther]
  have high : get s33 15 = addr (groups m a) := by simp (config := {decide := true}) only [s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, hi]
  let s34 := (s33.setPState (AddWithCarry64 (addr t) (~~~(addr (groups m a))) true).2).advancePC
  have cmp33 : e.prog.evalInst (regOp .SUBS .xzr (r 16) (r 15)) s33 = s34 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s34, mid, high]
    <;> rfl
  have step33 : Fragment e s33 s34 (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 (H33.mem.symm ▸ ha.2.loaded) H33.running H33.pc
      rfl rfl cmp33 (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have H34 : Ready e a 34 s34 :=
    H33.flags _
  have selectHi : ConditionHolds .HI s34.pstate = decide (groups m a < t) := by
    change ConditionHolds .HI (AddWithCarry64 (addr t) (~~~(addr (groups m a))) true).2 = _
    simp only [condHI,smallT,exactG]
  let s35 := (put s34 14 (addr (min t (groups m a)))).advancePC
  have eval34 : e.prog.evalInst (upper) s34 = s35 := by
    rw [upperStep,selectHi]
    simp only [decide_eq_true_eq]
    have hg : get s34 15 = addr (groups m a) := by simp only [s34,getNext,getPS,high]
    have ht : get s34 16 = addr t := by simp only [s34,getNext,getPS,mid]
    rw [hg,ht]
    change _ = (put s34 14 (addr (min t (groups m a)))).advancePC
    split
    next lt => rw [Nat.min_eq_right (by omega : groups m a ≤ t)]
    next lt => rw [Nat.min_eq_left (by omega : t ≤ groups m a)]
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 14 (addr (min t (groups m a)))
    (by decide) (by decide) (upper) rfl eval34 (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  let s37 := s35.setPC (s35.pc + (8))
  have step35 : Fragment e s35 s37 (quiet e 35) :=
    one (s := s35) (i := ⟨35,by decide⟩) ha.1 (H35.mem.symm ▸ ha.2.loaded) H35.running H35.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have H37 : Ready e a 37 s37 := H35.jump (8) (by decide)
  obtain ⟨f,walk,post⟩ := publishResult he ha _ H37 (clamp m a b) (clampBound ..)
    (by simp (config := {decide := true}) only [s35, s34, getPc, getPS, getNext, getPutSame, getPutOther, s37, clamp, t])
  exact ⟨f,step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (walk)))))))))),post⟩


private def bit (l : Bool) : BitVec 64 := if l then 1 else 0

private theorem doneScan {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : Nat) (bound : b < 2^64) (l : Bool)
    (s25 : State) (H25 : Ready e a 25 s25) (total : get s25 14 = addr b) (flag : get s25 17 = bit l) :
    Runs e m a s25 (finish m a b l) (endLog e m a l) := by
  have step25 : Fragment e s25 (e.prog.evalInst (.cbz .W64 false (r 17) 44) s25) (quiet e 25) :=
    one (s := s25) (i := ⟨25,by decide⟩) ha.1 (H25.mem.symm ▸ ha.2.loaded) H25.running H25.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have br25 : e.prog.evalInst (.cbz .W64 false (r 17) 44) s25 =
      if l = false then s25.setPC (s25.pc+44) else s25.advancePC := by
    rw [cbZero]
    rw [flag];cases l <;> rfl
  rw [br25] at step25
  unfold endLog finish
  cases l
  · rw [ite_eq_left rfl] at step25
    let s36 := s25.setPC (s25.pc+44)
    have H36 : Ready e a 36 s36 := H25.jump 44 (by decide)
    let s37 := (put s36 14 (0)).advancePC
    have eval36 : e.prog.evalInst (movZ 14 0) s36 = s37 := by
      exact movZStep _ _ 14 0
    obtain ⟨step36,H37⟩ := logicalStep ha (s := s36) H36 14 (0)
      (by decide) (by decide) (movZ 14 0) rfl eval36 (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩) rfl rfl
    obtain ⟨f,walk,post⟩ := publishResult he ha _ H37 0 (by decide) (by simp (config := {decide := true}) only [s37, getPc, getPS, getNext, getPutSame, getPutOther] <;> rfl)
    exact ⟨f,step25 _ _ (step36 _ _ walk),post⟩
  · rw [ite_eq_right (by decide : true ≠ false)] at step25
    obtain ⟨f,walk,post⟩ := clampExit he ha b bound _ H25.follow total
    exact ⟨f,step25 _ _ walk,post⟩

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n b : Nat) (l : Bool) :=
  ∀ s, Ready e a 10 s → get s 9 = addr (u64At m a.epoch) → get s 10 = addr (proposer a i) →
    get s 11 = addr n → get s 12 = addr (a.state+a.validators) → get s 13 = addr a.size →
    get s 14 = addr b → get s 17 = bit l →
    Runs e m a s (scan m a i n b l) (walkLog e m a i n b l)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) (i n b : Nat) (l : Bool)
    (next : Chain e m a (i+1) n b l)
    (s22 : State) (H22 : Ready e a 22 s22)
    (epoch : get s22 9 = addr (u64At m a.epoch)) (prop : get s22 10 = addr (proposer a i))
    (left : get s22 11 = addr (n+1)) (rows : get s22 12 = addr (a.state+a.validators))
    (size : get s22 13 = addr a.size) (total : get s22 14 = addr b) (flag : get s22 17 = bit l) :
    Runs e m a s22 (scan m a (i+1) n b l) (advanceLog e (walkLog e m a (i+1) n b l)) := by
  have bumpEq : get s22 10 + 136 = addr (proposer a (i+1)) := by
    rw [prop,show proposer a (i+1) = proposer a i+136 by unfold proposer;omega]
    exact (BitVec.ofNat_add ..).symm
  let s23 := (put s22 10 (addr (proposer a (i+1)))).advancePC
  have eval22 : e.prog.evalInst (immOp .ADD 10 10 136) s22 = s23 := by
    rw [bump]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s23, bumpEq]
    <;> rfl
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 10 (addr (proposer a (i+1)))
    (by decide) (by decide) (immOp .ADD 10 10 136) rfl eval22 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  let s24 := (put s23 11 (addr n)).advancePC
  have eval23 : e.prog.evalInst (immOp .SUB 11 11 1) s23 = s24 := by
    rw [subtractStep]
    simp (config := {decide := true}) only [s23, getPc, getPS, getNext, getPutSame, getPutOther, s24, left, BitVec.ofNat_add]
    <;> rw [show addr n + addr 1 - 1#64 = addr n by change addr n + 1#64 - 1#64 = addr n;bv_omega]
    <;> rfl
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 11 (addr n)
    (by decide) (by decide) (immOp .SUB 11 11 1) rfl eval23 (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s10 := s24.setPC (s24.pc + (-56))
  have step24 : Fragment e s24 s10 (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (H24.mem.symm ▸ ha.2.loaded) H24.running H24.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have H10 : Ready e a 10 s10 := H24.jump (-56) (by decide)
  obtain ⟨f,walk,post⟩ := next _ H10
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, left] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, size] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, total] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, getPc, getPS, getNext, getPutSame, getPutOther, s10, flag] <;> rfl)
  exact ⟨f,step22 _ _ (step23 _ _ (step24 _ _ (walk))),post⟩

private theorem includeBalance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n b : Nat)
    (_lt : i < a.count) (bound : b < 2^64)
    (next : ∀ v, v < 2^64 → ∀ l, Chain e m a (i+1) n v l)
    (s18 : State) (H18 : Ready e a 18 s18)
    (epoch : get s18 9 = addr (u64At m a.epoch)) (prop : get s18 10 = addr (proposer a i))
    (left : get s18 11 = addr (n+1)) (rows : get s18 12 = addr (a.state+a.validators))
    (size : get s18 13 = addr a.size) (total : get s18 14 = addr b) (flag : get s18 17 = bit true)
    (idreg : get s18 15 = addr (index m a i)) (inside : index m a i < a.size) :
    Runs e m a s18 (if b+balance m a (index m a i) < 2^64 then
        scan m a (i+1) n (b+balance m a (index m a i)) true else .overflow)
      (quiet e 18 :: readLog e 19 (row a (index m a i)+80) :: quiet e 20 ::
      quiet e 21 :: (if b+balance m a (index m a i) < 2^64 then
        advanceLog e (walkLog e m a (i+1) n (b+balance m a (index m a i)) true)
        else overflowLog e)) := by
  have scaled : addr (index m a i) <<< (7 : Nat) = addr (index m a i*128) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul ..).symm
  let s19 := (put s18 15 (addr (row a (index m a i)))).advancePC
  have eval18 : e.prog.evalInst (address) s18 = s19 := by
    rw [addressStep]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s19, rows, idreg, scaled, row, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 15 (addr (row a (index m a i)))
    (by decide) (by decide) (address) rfl eval18 (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  have rowAddr : get s19 15 = addr (row a (index m a i)) := by simp (config := {decide := true}) only [s19, getPc, getPS, getNext, getPutSame, getPutOther]
  let s20 := (put s19 15 (addr (u64At m (row a (index m a i)+80)))).advancePC
  obtain ⟨step19,H20⟩ := readStep ha (s := s19) H19 15 15 80 (row a (index m a i)+80)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, rowAddr, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [row,Nat.add_assoc a.state a.validators,Nat.add_assoc a.state]
      exact Or.inl (addr_within_sub he.stateFit
        (show a.validators+index m a i*128+80+8 ≤ a.stateBytes by have := he.vRoom;omega) hj))
  let v := balance m a (index m a i)
  have small : v < 2^64 := SeenSize.u64At_lt _ _
  have bal : get s20 15 = addr v := by simp (config := {decide := true}) only [s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, v, balance]
  have old : get s20 14 = addr b := by simp (config := {decide := true}) only [s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, total]
  let s21 := ((put s20 14 (addr (b+v))).setPState (AddWithCarry64 (addr b) (addr v) false).2).advancePC
  have plus : e.prog.evalInst (regOp .ADDS (r 14) (r 14) (r 15)) s20 = s21 := by
    rw [plusStep,bal,old,← BitVec.ofNat_add]
  have step20 : Fragment e s20 s21 (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl plus (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have H21 : Ready e a 21 s21 := by
    refine ⟨advancePcAt (s := (put s20 14 _).setPState _) H20.pc,H20.running,H20.mem,H20.sp,H20.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther]
      exact H20.right
    · simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther]
      exact H20.out
    · intro k lo up
      simp only [s21,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up (by decide : 14 < 18))]
      exact H20.saved k lo up
  have step21 : Fragment e s21 (e.prog.evalInst (.bCond .CS 76) s21) (quiet e 21) :=
    one (s := s21) (i := ⟨21,by decide⟩) ha.1 (H21.mem.symm ▸ ha.2.loaded) H21.running H21.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .CS 76) s21 =
      if b+v < 2^64 then s21.advancePC else s21.setPC (s21.pc+76) := by
    change (if (AddWithCarry64 (addr b) (addr v) false).2.c then s21.setPC (s21.pc+76)
      else s21.advancePC) = _
    rw [Lantern.Proofs.ARM64.lantern_seen_size.sumCarryOfNat bound small]
    simp only [decide_eq_true_eq,
      ← Nat.not_lt,ite_not]
  rw [branch] at step21
  by_cases ok : b+balance m a (index m a i) < 2^64
  · rw [ite_eq_left (show b+v < 2^64 from ok)] at step21
    simp only [ite_eq_left ok]
    let s22 := s21.advancePC
    obtain ⟨f,walk,post⟩ := advance he ha i n (b+v) true (next _ ok true) _ H21.follow
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, size] <;> rfl)
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, total] <;> rfl)
      (by simp (config := {decide := true}) only [s22, s21, s20, s19, getPc, getPS, getNext, getPutSame, getPutOther, flag] <;> rfl)
    exact ⟨f,step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (walk)))),post⟩

  rw [ite_eq_right (show ¬b+v < 2^64 from ok)] at step21
  simp only [ite_eq_right ok]
  obtain ⟨f,walk,post⟩ := overflowExit ha _ (H21.jump 76 (j := 40) (by decide))
  exact ⟨f,step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (walk)))),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n b : Nat)
    (lt : i < a.count) (bound : b < 2^64)
    (next : ∀ v, v < 2^64 → ∀ l, Chain e m a (i+1) n v l)
    (l : Bool)
    (s11 : State) (H11 : Ready e a 11 s11)
    (epoch : get s11 9 = addr (u64At m a.epoch)) (prop : get s11 10 = addr (proposer a i))
    (left : get s11 11 = addr (n+1)) (rows : get s11 12 = addr (a.state+a.validators))
    (size : get s11 13 = addr a.size) (total : get s11 14 = addr b) (flag : get s11 17 = bit l)
    : Runs e m a s11 (scan m a i (n+1) b l)
      (bodyLog e m a i b
        (advanceLog e (walkLog e m a (i+1) n b l))
        (advanceLog e (walkLog e m a (i+1) n b true))
        (advanceLog e (walkLog e m a (i+1) n (b+balance m a (index m a i)) true))) := by
  let s12 := (put s11 15 (addr (u64At m (proposer a i+8)))).advancePC
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 15 10 8 (proposer a i+8)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, prop, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [proposer,Nat.add_assoc a.node a.proposers,Nat.add_assoc a.node]
      exact Or.inr (Or.inl (addr_within_sub he.nodeFit
        (show a.proposers+i*136+8+8 ≤ a.nodeBytes by have := he.pRoom;omega) hj)))
  let s13 := (s12.setPState (AddWithCarry64 (addr (u64At m (proposer a i+8))) (~~~(addr (u64At m a.epoch))) true).2).advancePC
  have cmp12 : e.prog.evalInst (regOp .SUBS .xzr (r 15) (r 9)) s12 = s13 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s12, getPc, getPS, getNext, getPutSame, getPutOther, s13, epoch]
    <;> rfl
  have step12 : Fragment e s12 s13 (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 (H12.mem.symm ▸ ha.2.loaded) H12.running H12.pc
      rfl rfl cmp12 (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have H13 : Ready e a 13 s13 :=
    H12.flags _
  have step13 : Fragment e s13 (e.prog.evalInst (.bCond .LS 36) s13) (quiet e 13) :=
    one (s := s13) (i := ⟨13,by decide⟩) ha.1 (H13.mem.symm ▸ ha.2.loaded) H13.running H13.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .LS 36) s13 =
      if active m a i then s13.advancePC else s13.setPC (s13.pc+36) := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (u64At m (proposer a i+8))) (~~~(addr (u64At m a.epoch))) true).2 then s13.setPC (s13.pc+36) else s13.advancePC) = _
    rw [condLS]
    simp only [active,decide_eq_true_eq,word,← Nat.not_lt,ite_not]
  rw [branch] at step13
  rw [more m a i n b l bound,bodyLog]
  by_cases act : active m a i
  case neg =>
    rw [ite_eq_right act] at step13
    simp only [ite_eq_right act]
    let s14 := s13.setPC (s13.pc+36)
    have H14 : Ready e a 22 s14 := H13.jump 36 (by decide)
    obtain ⟨f,walk,post⟩ := advance he ha i n b l (next _ bound l) _ H14
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, size] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, total] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, flag] <;> rfl)
    exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (walk))),post⟩

  rw [ite_eq_left act] at step13
  simp only [ite_eq_left act]
  let s14 := s13.advancePC
  have H14 : Ready e a 14 s14 := H13.follow
  let s15 := (put s14 17 (1)).advancePC
  have eval14 : e.prog.evalInst (movZ 17 1) s14 = s15 := by
    exact movZStep _ _ 17 1
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 17 (1)
    (by decide) (by decide) (movZ 17 1) rfl eval14 (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 15 (addr (u64At m (proposer a i+0)))).advancePC
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 15 10 0 (proposer a i+0)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, prop, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [proposer,Nat.add_assoc a.node a.proposers,Nat.add_assoc a.node]
      exact Or.inr (Or.inl (addr_within_sub he.nodeFit
        (show a.proposers+i*136+0+8 ≤ a.nodeBytes by have := he.pRoom;omega) hj)))
  let s17 := (s16.setPState (AddWithCarry64 (addr (index m a i)) (~~~(addr a.size)) true).2).advancePC
  have cmp16 : e.prog.evalInst (regOp .SUBS .xzr (r 15) (r 13)) s16 = s17 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, s17, size, index]
    <;> rfl
  have step16 : Fragment e s16 s17 (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
      rfl rfl cmp16 (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have H17 : Ready e a 17 s17 :=
    H16.flags _
  have step17 : Fragment e s17 (e.prog.evalInst (.bCond .CS 20) s17) (quiet e 17) :=
    one (s := s17) (i := ⟨17,by decide⟩) ha.1 (H17.mem.symm ▸ ha.2.loaded) H17.running H17.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have sizeEq : (addr a.size).toNat = a.size := Nat.mod_eq_of_lt (by
    rw [← he.vSize];exact SeenSize.u64At_lt ..)
  have branch2 : e.prog.evalInst (.bCond .CS 20) s17 =
      if index m a i < a.size then s17.advancePC else s17.setPC (s17.pc+20) := by
    change (if (AddWithCarry64 (addr (index m a i)) (~~~(addr a.size)) true).2.c then s17.setPC (s17.pc+20) else s17.advancePC) = _
    rw [subC]
    simp only [decide_eq_true_eq,index,word,sizeEq,← Nat.not_lt,ite_not] <;> rfl
  rw [branch2] at step17
  by_cases inside : index m a i < a.size
  · rw [ite_eq_left inside] at step17
    simp only [ite_eq_left inside]
    let s18 := s17.advancePC
    have H18 : Ready e a 18 s18 := H17.follow
    obtain ⟨f,walk,post⟩ := includeBalance he ha i n b lt bound next _ H18
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, size] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, total] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, flag] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, index]) inside
    exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (walk))))))),post⟩

  rw [ite_eq_right inside] at step17
  simp only [ite_eq_right inside]
  let s18 := s17.setPC (s17.pc+20)
  have H18 : Ready e a 22 s18 := H17.jump 20 (by decide)
  obtain ⟨f,walk,post⟩ := advance he ha i n b true (next _ bound true) _ H18
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, size] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, total] <;> rfl)
      (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, flag] <;> rfl)
  exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (walk))))))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i b : Nat) (l : Bool)
    (fit : i+n ≤ a.count) (bound : b < 2^64) : Chain e m a i n b l := by
  induction n generalizing i b l with
  | zero =>
    intro s10 H10 epoch prop left rows size total flag
    have step10 : Fragment e s10 (e.prog.evalInst (.cbz .W64 false (r 11) 60) s10) (quiet e 10) :=
      one (s := s10) (i := ⟨10,by decide⟩) ha.1 (H10.mem.symm ▸ ha.2.loaded) H10.running H10.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
    rw [cbZero,left,ite_eq_left (by decide : (addr 0 == 0#64) = true)] at step10
    rw [empty _ _ _ _ _ bound,walkLog]
    obtain ⟨f,walk,post⟩ := doneScan he ha b bound l _ (H10.jump 60 (j := 25) (by decide)) total flag
    exact ⟨f,step10 _ _ walk,post⟩
  | succ n ih =>
    intro s10 H10 epoch prop left rows size total flag
    have step10 : Fragment e s10 (e.prog.evalInst (.cbz .W64 false (r 11) 60) s10) (quiet e 10) :=
      one (s := s10) (i := ⟨10,by decide⟩) ha.1 (H10.mem.symm ▸ ha.2.loaded) H10.running H10.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
    have small : (addr (n+1)).toNat = n+1 := Nat.mod_eq_of_lt (by have := countBound he;omega)
    have nz : addr (n+1) ≠ 0#64 := by rw [ne_eq,← BitVec.toNat_inj,small];simp
    simp only [cbZero,left,beq_iff_eq,ite_eq_right nz] at step10
    rw [walkLog]
    obtain ⟨f,walk,post⟩ := inspect he ha i n b (by omega) bound
      (fun v hv l => ih _ v l (by omega) hv) l _ H10.follow epoch prop left rows size total flag
    exact ⟨f,step10 _ _ walk,post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (decode (ref m a)) (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 1 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have epoch : get s0 2 = addr a.epoch := ha.2.argRegs 2 (by simp [argsList])
  let s1 := (put s0 9 (addr (u64At m (a.epoch)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 2 0 (a.epoch)
    (by decide) (by decide) rfl (by rw [epoch,BitVec.add_zero]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) hj)))
  let s2 := (put s1 10 (addr (u64At m (a.node+4240)))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 10 1 4240 (a.node+4240)
    (by decide) (by decide) rfl (by rw [H1.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (show 4240+8 ≤ a.nodeBytes by have := he.pHeader;have := he.pRoom;omega) hj)))
  let s3 := (put s2 11 (addr (u64At m (a.node+4248)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 11 1 4248 (a.node+4248)
    (by decide) (by decide) rfl (by rw [H2.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (show 4248+8 ≤ a.nodeBytes by have := he.pHeader;have := he.pRoom;omega) hj)))
  let s4 := (put s3 10 (addr (proposer a 0))).advancePC
  have eval3 : e.prog.evalInst (regOp .ADD (r 10) (r 1) (r 10)) s3 = s4 := by
    rw [addRegStep]
    simp (config := {decide := true}) only [s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s4, H0.right, he.pOffset, proposer, Nat.zero_mul, Nat.add_zero, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 10 (addr (proposer a 0))
    (by decide) (by decide) (regOp .ADD (r 10) (r 1) (r 10)) rfl eval3 (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 12 (addr (a.state+(validatorsOffset a.preset-296)))).advancePC
  have eval4 : e.prog.evalInst (page a.preset) s4 = s5 := by
    rw [pageStep]
    simp (config := {decide := true}) only [s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s5, base, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 12 (addr (a.state+(validatorsOffset a.preset-296)))
    (by decide) (by decide) (page a.preset) rfl eval4 (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 13 (addr (u64At m (a.state+(validatorsOffset a.preset+8))))).advancePC
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 13 12 304 (a.state+(validatorsOffset a.preset+8))
    (by decide) (by decide) rfl (by
      have h : get s5 12 = addr (a.state+(validatorsOffset a.preset-296)) := by simp (config := {decide := true}) only [s5, getPc, getPS, getNext, getPutSame, getPutOther]
      rw [h,← BitVec.ofNat_add,Nat.add_assoc]
      cases eq : a.preset <;> rfl) (fun _ hj => Or.inl (addr_within_sub he.stateFit (show (validatorsOffset a.preset+8)+8 ≤ a.stateBytes by have := he.vHeader;have := he.vRoom;omega) hj))
  let s7 := (put s6 12 (addr (u64At m (a.state+validatorsOffset a.preset)))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 12 12 296 (a.state+validatorsOffset a.preset)
    (by decide) (by decide) rfl (by
      have h : get s6 12 = addr (a.state+(validatorsOffset a.preset-296)) := by simp (config := {decide := true}) only [s6, s5, getPc, getPS, getNext, getPutSame, getPutOther]
      rw [h,← BitVec.ofNat_add,Nat.add_assoc]
      cases eq : a.preset <;> rfl) (fun _ hj => Or.inl (addr_within_sub he.stateFit (show validatorsOffset a.preset+8 ≤ a.stateBytes by have := he.vHeader;have := he.vRoom;omega) hj))
  let s8 := (put s7 12 (addr (a.state+a.validators))).advancePC
  have eval7 : e.prog.evalInst (regOp .ADD (r 12) (r 0) (r 12)) s7 = s8 := by
    rw [addRegStep]
    simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s8, base, he.vOffset, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 12 (addr (a.state+a.validators))
    (by decide) (by decide) (regOp .ADD (r 12) (r 0) (r 12)) rfl eval7 (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 14 (0)).advancePC
  have eval8 : e.prog.evalInst (movZ 14 0) s8 = s9 := by
    exact movZStep _ _ 14 0
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 14 (0)
    (by decide) (by decide) (movZ 14 0) rfl eval8 (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 17 (0)).advancePC
  have eval9 : e.prog.evalInst (movZ 17 0) s9 = s10 := by
    exact movZStep _ _ 17 0
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 17 (0)
    (by decide) (by decide) (movZ 17 0) rfl eval9 (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  rw [ref_eq,footprint]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 0 false (by omega) (by decide) _ H10
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.pCount, he.vSize, bit] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))))))))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.stateBytes ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ a.nodeBytes ∧ x = ⟨false,addr (a.node+d),8⟩) ∨ x = ⟨false,addr a.epoch,8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.stateBytes ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ a.nodeBytes ∧ x = ⟨false,addr (a.node+d),8⟩) ∨ x = ⟨false,addr a.epoch,8⟩) :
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


private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.nodeBytes) :
    Safe e a (readLog e i (a.node+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.state {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.stateBytes) :
    Safe e a (readLog e i (a.state+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.epoch {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (readLog e i a.epoch :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hx))))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 39).skip 38
  exact tail.add 37 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safeEnd (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (l : Bool) : Safe e a (endLog e m a l) 15 := by
  have := he.pRoom
  have := he.pHeader
  have ok := safeFinish e a
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  unfold endLog
  split
  · split
    · exact ((((((nil.skip 43).skip 42).skip 28).node 27 (1024) (by omega)).node 26 (1112) (by omega)).skip 25).raise (by omega)
    · exact (((((((((((ok.skip 35).skip 34).skip 33).skip 32).skip 31).node 30 (1104) (by omega)).skip 29).skip 28).node 27 (1024) (by omega)).node 26 (1112) (by omega)).skip 25).raise (by omega)
  · exact ((ok.skip 36).skip 25).raise (by omega)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (i n b : Nat) (l : Bool) (fit : i+n ≤ a.count) :
    Safe e a (walkLog e m a i n b l) (15*n+16) := by
  induction n generalizing i b l with
  | zero =>
    rw [walkLog]
    exact (safeEnd e m a he l).skip 10
  | succ n ih =>
    have := he.pRoom
    have := he.vRoom
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    rw [walkLog,bodyLog]
    unfold advanceLog
    rw [show proposer a i+8 = a.node+(a.proposers+i*136+8) by simp only [proposer,Nat.add_assoc]]
    split
    · rw [show proposer a i+0 = a.node+(a.proposers+i*136+0) by simp only [proposer,Nat.add_assoc]]
      split
      · rw [show row a (index m a i)+80 = a.state+(a.validators+index m a i*128+80) by simp only [row,Nat.add_assoc]]
        split
        · exact ((((((((((((((((ih (i+1) _ true (by omega)).skip 24).skip 23).skip 22).skip 21).skip 20).state 19 (a.validators+index m a i*128+80) (by omega)).skip 18).skip 17).skip 16).node 15 (a.proposers+i*136+0) (by omega)).skip 14).skip 13).skip 12).node 11 (a.proposers+i*136+8) (by omega)).skip 10).raise (by omega)
        · exact ((((((((((((((nil.skip 41).skip 40).skip 21).skip 20).state 19 (a.validators+index m a i*128+80) (by omega)).skip 18).skip 17).skip 16).node 15 (a.proposers+i*136+0) (by omega)).skip 14).skip 13).skip 12).node 11 (a.proposers+i*136+8) (by omega)).skip 10).raise (by omega)
      · exact ((((((((((((ih (i+1) b true (by omega)).skip 24).skip 23).skip 22).skip 17).skip 16).node 15 (a.proposers+i*136+0) (by omega)).skip 14).skip 13).skip 12).node 11 (a.proposers+i*136+8) (by omega)).skip 10).raise (by omega)
    · exact ((((((((ih (i+1) b l (by omega)).skip 24).skip 23).skip 22).skip 13).skip 12).node 11 (a.proposers+i*136+8) (by omega)).skip 10).raise (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have := he.pRoom
  have := he.pHeader
  have := he.vRoom
  have := he.vHeader
  have h := safe e m a he 0 a.count 0 false (by omega)
  exact ((((((((((h.skip 9).skip 8).skip 7).state 6 (validatorsOffset a.preset) (by omega)).state 5 ((validatorsOffset a.preset+8)) (by omega)).skip 4).skip 3).node 2 (4248) (by omega)).node 1 (4240) (by omega)).epoch 0)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | rfl
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.stateFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out, fun q hq => Or.inl (access (e := e) he hs true q hq),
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

  have hv (d : Nat) (hd : d+8 ≤ a.stateBytes) :
      u64At m₁ (a.state+d) = u64At m₂ (a.state+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.state+d+j) = addr (a.state+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.stateFit hd hj)
  have hn (d : Nat) (hd : d+8 ≤ a.nodeBytes) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd hj))
  have hepoch (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.epoch+d) = u64At m₂ (a.epoch+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+d+j) = addr (a.epoch+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (addr_within_sub he.epochFit hd hj))
  have := he.pHeader
  have := he.pRoom
  have := he.vRoom
  have heq := hepoch 0 (by decide)
  rw [Nat.add_zero] at heq
  have divEq : divisor m₁ a = divisor m₂ a := hn 1112 (by omega)
  have actEq (i : Nat) (lt : i < a.count) : active m₁ a i ↔ active m₂ a i := by
    unfold active proposer
    simp only [Nat.add_assoc]
    rw [heq,hn _ (by omega)]
  have idxEq (i : Nat) (lt : i < a.count) : index m₁ a i = index m₂ a i := by
    unfold index proposer
    simp only [Nat.add_assoc]
    exact hn _ (by omega)
  have balEq (j : Nat) (lt : j < a.size) : balance m₁ a j = balance m₂ a j := by
    unfold balance row
    simp only [Nat.add_assoc]
    exact hv _ (by omega)
  have ends (l : Bool) : endLog e₁ m₁ a l = endLog e₂ m₂ a l := by
    simp only [endLog,invalidLog,divEq,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have aux (i n b : Nat) (l : Bool) (fit : i+n ≤ a.count) :
      walkLog e₁ m₁ a i n b l = walkLog e₂ m₂ a i n b l := by
    induction n generalizing i b l with
    | zero => simp only [walkLog,ends,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have lt : i < a.count := by omega
      have same (b : Nat) (l : Bool) := ih (i+1) b l (by omega)
      rw [walkLog,walkLog,bodyLog,bodyLog]
      have idx := idxEq i lt
      by_cases inside : index m₂ a i < a.size
      · simp only [idx,actEq i lt,balEq _ inside,advanceLog,overflowLog,same,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
      · simp only [idx,actEq i lt,ite_eq_right inside,advanceLog,same,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,aux 0 a.count 0 false (by omega),readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeCustody.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 4408, 4256, 4408, 0, 4256, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2001160 then 0x38 else if q = 0x2001161 then 0x11
  else if q = 0x2011090 then 0xa0 else if q = 0x2011091 then 0x10 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 176 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.node)).write 2
      (addr sampleArgs.epoch)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 176
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 176 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 176),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 176 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 176 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 176))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 176 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 4408) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 4256) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeCustody
