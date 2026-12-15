import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppIpv4
import LanternModels.ARM64.lantern_app_ipv4Image
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppIpv4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppIpv4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 24*a.count+20

abbrev words := lantern_app_ipv4.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep lsl lslStep add addStep)

private abbrev cmpImm (k : Nat) (x : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r k) x false

def instrs : Array Instr :=
  #[field 1 1 0, movZ 9 0, movZ 10 0,
    movZ 11 0, movZ 12 0, .cbz .W64 false (r 1) 64,
    octet 13 0, cmpImm 13 46, .bCond .EQ 52,
    immOp .SUB 13 13 48, cmpImm 13 10, .bCond .CS 112,
    cmpImm 12 3, .bCond .CS 104, add 11 11 11 2,
    lsl 11 11 1, regOp .ADD (r 11) (r 11) (r 13), immOp .ADD 12 12 1,
    immOp .ADD 0 0 1, immOp .SUB 1 1 1, .b (-60),
    .cbz .W64 false (r 12) 72, cmpImm 11 256, .bCond .CS 64,
    lsr 9 9 8, lsl 11 11 24, regOp .ADD (r 9) (r 9) (r 11),
    .cbz .W64 false (r 1) 28, cmpImm 10 3, .bCond .CS 40,
    immOp .ADD 10 10 1, immOp .ADD 0 0 1, immOp .SUB 1 1 1,
    .b (-120), cmpImm 10 3, .bCond .NE 16,
    publish, movZ 0 0, retInst,
    movZ 0 61, retInst]

theorem decoded (i : Fin 41) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 164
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 41} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 164 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 164 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 41}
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
  [⟨pcAt e 36,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 37, quiet e 38]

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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 36 b)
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
  have pc : c.pc = pcAt e 37 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 38 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨38,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 38 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 36,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨36,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 37) :=
    one (s := c) (i := ⟨37,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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


def failLog (e : Env) := [quiet e 39, quiet e 40]

private theorem fail {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (b : State) (h : Ready e a 39 b) :
    Runs e m a b none (failLog e) := by
  let d := (put b 0 61).advancePC
  have hd : Ready e a 40 d := h.update 0 61 (by decide) (by decide)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have w : Fragment e b d (quiet e 39) :=
    one (s := b) (i := ⟨39,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog b 0 61) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let f := d.setPC (ret e)
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,hd.saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨40,by decide⟩) ha.1 loaded hd.pc
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) hd.running
    hit (by rfl) (by rw [last]; exact hd.running)
  have obs : e.mkEvent retInst d = quiet e 40 := by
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

private theorem sub48 (p : Program) (s : State) :
    p.evalInst (immOp .SUB 13 13 48) s = (put s 13 (get s 13 - 48)).advancePC := by
  rw [← subResult]
  rfl

private theorem decideEQ (p : Program) (s : State) (x y off : BitVec 64)
    (hp : s.pstate = (AddWithCarry64 x (~~~y) true).2) :
    p.evalInst (.bCond .EQ off) s = if x = y then s.setPC (s.pc+off) else s.advancePC := by
  change (if ConditionHolds .EQ s.pstate then s.setPC (s.pc+off) else s.advancePC) = _
  simp only [hp,condEQ,decide_eq_true_eq]

private theorem decideCS (p : Program) (s : State) (x y off : BitVec 64)
    (hp : s.pstate = (AddWithCarry64 x (~~~y) true).2) :
    p.evalInst (.bCond .CS off) s = if y.toNat ≤ x.toNat then s.setPC (s.pc+off) else s.advancePC := by
  change (if s.pstate.c then s.setPC (s.pc+off) else s.advancePC) = _
  simp only [hp,subC,decide_eq_true_eq]


private theorem decideNE (p : Program) (s : State) (x y off : BitVec 64)
    (hp : s.pstate = (AddWithCarry64 x (~~~y) true).2) :
    p.evalInst (.bCond .NE off) s = if x ≠ y then s.setPC (s.pc+off) else s.advancePC := by
  change (if ConditionHolds .NE s.pstate then s.setPC (s.pc+off) else s.advancePC) = _
  simp only [hp,condNE,Bool.not_eq_true',decide_eq_false_iff_not]

private theorem checkZero (p : Program) (s : State) (j : Nat) (off : BitVec 64) :
    p.evalInst (.cbz .W64 false (r j) off) s =
      if get s j = 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

private theorem natWord (v : Nat) (lt : v < 2^64) : (addr v).toNat = v := Nat.mod_eq_of_lt lt

private theorem subOne (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1 from rfl,BitVec.add_sub_cancel]

private theorem cmp7 (p : Program) (s : State) :
    p.evalInst (cmpImm 13 46) s = (s.setPState (AddWithCarry64 (get s 13) (~~~46#64) true).2).advancePC := by rfl

private theorem cmp10 (p : Program) (s : State) :
    p.evalInst (cmpImm 13 10) s = (s.setPState (AddWithCarry64 (get s 13) (~~~10#64) true).2).advancePC := by rfl

private theorem cmp12 (p : Program) (s : State) :
    p.evalInst (cmpImm 12 3) s = (s.setPState (AddWithCarry64 (get s 12) (~~~3#64) true).2).advancePC := by rfl

private theorem cmp22 (p : Program) (s : State) :
    p.evalInst (cmpImm 11 256) s = (s.setPState (AddWithCarry64 (get s 11) (~~~256#64) true).2).advancePC := by rfl

private theorem cmp28 (p : Program) (s : State) :
    p.evalInst (cmpImm 10 3) s = (s.setPState (AddWithCarry64 (get s 10) (~~~3#64) true).2).advancePC := by rfl

private theorem cmp34 (p : Program) (s : State) :
    p.evalInst (cmpImm 10 3) s = (s.setPState (AddWithCarry64 (get s 10) (~~~3#64) true).2).advancePC := by rfl

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → Nat → Nat → Nat → List Event
  | _, _, g, v, d, 0 =>
    quiet e 5 :: quiet e 21 :: (if d = 0 then failLog e else
        quiet e 22 :: quiet e 23 :: (if v < 256 then
          quiet e 24 :: quiet e 25 :: quiet e 26 :: quiet e 27 ::
        quiet e 34 :: quiet e 35 :: (if g = 3 then finishLog e a else failLog e)
        else failLog e))
  | i, p, g, v, d, n+1 =>
    let b := digit m a i
    quiet e 5 :: byteLog e 6 (a.left+i) :: quiet e 7 :: quiet e 8 ::
        (if b = 46 then
      quiet e 21 :: (if d = 0 then failLog e else
        quiet e 22 :: quiet e 23 :: (if v < 256 then
          quiet e 24 :: quiet e 25 :: quiet e 26 :: quiet e 27 ::
        quiet e 28 :: quiet e 29 :: (if g < 3 then
            quiet e 30 :: quiet e 31 :: quiet e 32 :: quiet e 33 ::
        quiet e 3 :: quiet e 4 :: path e m a (i+1) (pack p v) (g+1) 0 0 n
          else failLog e)
        else failLog e))
    else
      quiet e 9 :: quiet e 10 :: quiet e 11 :: (if 48 ≤ b ∧ b ≤ 57 then
        quiet e 12 :: quiet e 13 :: (if d < 3 then
          quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 ::
        quiet e 18 :: quiet e 19 :: quiet e 20 :: path e m a (i+1) p g (10*v+(b-48)) (d+1) n
        else failLog e)
      else failLog e))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+0) :: quiet e 1 :: quiet e 2 :: quiet e 3 ::
        quiet e 4 :: path e m a 0 0 0 0 0 a.count


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i p g v d n : Nat) : Prop :=
  ∀ s, Ready e a 5 s →
    get s 0 = addr (a.left+i) → get s 1 = addr n →
    get s 9 = addr p → get s 10 = addr g → get s 11 = addr v → get s 12 = addr d →
    Runs e m a s (scan m a i p g v d n) (path e m a i p g v d n)


private theorem extend {e : Env} {s t : State} {ev : Event} {m : Lantern.Reference.Memory}
    {a : Args} {n : Option Nat} {es : List Event} (h : Fragment e s t ev)
    (tail : Runs e m a t n es) : Runs e m a s n (ev :: es) := by
  obtain ⟨f,walk,post⟩ := tail
  exact ⟨f,h _ _ walk,post⟩


private theorem parseLast {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (i p g v d : Nat) (_total : i+0 = a.count) (bp : p < 2^32) (bg : g ≤ 3)
    (bv : v < 10^d) (bd : d ≤ 3)
    (s21 : State) (h21 : Ready e a 21 s21)
    (_ptr : get s21 0 = addr (a.left+i)) (rem : get s21 1 = addr 0)
    (acc : get s21 9 = addr p) (groups : get s21 10 = addr g)
    (num : get s21 11 = addr v) (digits : get s21 12 = addr d) :
    Runs e m a s21 (if d = 0 then none else if v < 256 then (if g = 3 then some (pack p v) else none) else none)
      (quiet e 21 :: (if d = 0 then failLog e else
        quiet e 22 :: quiet e 23 :: (if v < 256 then
          quiet e 24 :: quiet e 25 :: quiet e 26 :: quiet e 27 ::
        quiet e 34 :: quiet e 35 :: (if g = 3 then finishLog e a else failLog e)
        else failLog e))) := by
  have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
  have flag21 : get s21 12 = 0 ↔ d = 0 := by
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits]
    rw [← BitVec.toNat_inj,natWord d (by omega)];rfl
  have jump21 : e.prog.evalInst (.cbz .W64 false (r 12) 72) s21 = if d = 0 then
      s21.setPC (s21.pc + 72) else s21.advancePC := by
    rw [checkZero]
    simp only [flag21]
  by_cases empty : d = 0
  case pos =>
    simp only [ite_eq_left empty]
    let s22 := s21.setPC (s21.pc + (72))
    have op21 : e.prog.evalInst (.cbz .W64 false (r 12) 72) s21 = s22 := by
      rw [jump21,ite_eq_left empty]
    have w21 : Fragment e s21 s22 (quiet e 21) :=
      one (s := s21) (i := ⟨21,by decide⟩) ha.1 (h21.mem.symm ▸ ha.2.loaded) h21.running h21.pc
        rfl rfl op21 (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
    have h22 : Ready e a 39 s22 := h21.jump _ (72) (by decide)
    exact extend w21 (fail ha _ h22)
  simp only [ite_eq_right empty]
  let s22 := s21.advancePC
  have op21 : e.prog.evalInst (.cbz .W64 false (r 12) 72) s21 = s22 := by
    rw [jump21,ite_eq_right empty]
  have w21 : Fragment e s21 s22 (quiet e 21) :=
    one (s := s21) (i := ⟨21,by decide⟩) ha.1 (h21.mem.symm ▸ ha.2.loaded) h21.running h21.pc
      rfl rfl op21 (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have h22 : Ready e a 22 s22 := h21.next
  let s23 := (s22.setPState (AddWithCarry64 (addr v) (~~~256#64) true).2).advancePC
  have op22 : e.prog.evalInst (cmpImm 11 256) s22 = s23 := by
    rw [cmp22]
    simp (config := {decide := true}) only [s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits, s23]
    <;> rfl
  have w22 : Fragment e s22 s23 (quiet e 22) :=
    one (s := s22) (i := ⟨22,by decide⟩) ha.1 (h22.mem.symm ▸ ha.2.loaded) h22.running h22.pc
      rfl rfl op22 (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have h23 : Ready e a 23 s23 := h22.flags _
  have flag23 : (256#64).toNat ≤ (addr v).toNat ↔ ¬ v < 256 := by
    rw [natWord v (by omega),Nat.not_lt];rfl
  have jump23 : e.prog.evalInst (.bCond .CS 64) s23 = if ¬ v < 256 then
      s23.setPC (s23.pc + 64) else s23.advancePC := by
    rw [decideCS _ _ (addr v) 256#64 _ rfl]
    simp only [flag23]
  by_cases ok : v < 256
  case neg =>
    simp only [ite_eq_right ok]
    let s24 := s23.setPC (s23.pc + (64))
    have op23 : e.prog.evalInst (.bCond .CS 64) s23 = s24 := by
      rw [jump23,ite_eq_left ok]
    have w23 : Fragment e s23 s24 (quiet e 23) :=
      one (s := s23) (i := ⟨23,by decide⟩) ha.1 (h23.mem.symm ▸ ha.2.loaded) h23.running h23.pc
        rfl rfl op23 (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
    have h24 : Ready e a 39 s24 := h23.jump _ (64) (by decide)
    exact extend w21 (extend w22 (extend w23 (fail ha _ h24)))
  simp only [ite_eq_left ok]
  let s24 := s23.advancePC
  have op23 : e.prog.evalInst (.bCond .CS 64) s23 = s24 := by
    rw [jump23,ite_eq_right (not_not_intro ok)]
  have w23 : Fragment e s23 s24 (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 (h23.mem.symm ▸ ha.2.loaded) h23.running h23.pc
      rfl rfl op23 (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have h24 : Ready e a 24 s24 := h23.next
  let s25 := (put s24 9 (addr p >>> (8 : Nat))).advancePC
  have op24 : e.prog.evalInst (lsr 9 9 8) s24 = s25 := by
    unfold s25
    rw [lsrStep _ _ _ _ _ (by decide)]
    simp (config := {decide := true}) only [s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w24 : Fragment e s24 s25 (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (h24.mem.symm ▸ ha.2.loaded) h24.running h24.pc
      rfl rfl op24 (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have h25 : Ready e a 25 s25 := h24.update 9 _ (by decide) (by decide)
  let s26 := (put s25 11 (addr v <<< (24 : Nat))).advancePC
  have op25 : e.prog.evalInst (lsl 11 11 24) s25 = s26 := by
    unfold s26
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w25 : Fragment e s25 s26 (quiet e 25) :=
    one (s := s25) (i := ⟨25,by decide⟩) ha.1 (h25.mem.symm ▸ ha.2.loaded) h25.running h25.pc
      rfl rfl op25 (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have h26 : Ready e a 26 s26 := h25.update 11 _ (by decide) (by decide)
  let s27 := (put s26 9 (addr (pack p v))).advancePC
  have op26 : e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 11)) s26 = s27 := by
    unfold s27
    rw [addRegStep]
    simp (config := {decide := true}) only [s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [shiftPack bp]
    <;> rfl
  have w26 : Fragment e s26 s27 (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 (h26.mem.symm ▸ ha.2.loaded) h26.running h26.pc
      rfl rfl op26 (Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,rfl,rfl⟩)
  have h27 : Ready e a 27 s27 := h26.update 9 _ (by decide) (by decide)
  have flag27 : get s27 1 = 0 ↔ True := by
    simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits]
    <;> exact iff_true_intro rfl
  have jump27 : e.prog.evalInst (.cbz .W64 false (r 1) 28) s27 = if True then
      s27.setPC (s27.pc + 28) else s27.advancePC := by
    rw [checkZero]
    simp only [flag27]
  let s34 := s27.setPC (s27.pc + (28))
  have op27 : e.prog.evalInst (.cbz .W64 false (r 1) 28) s27 = s34 := by
    rw [jump27,ite_eq_left trivial]
  have w27 : Fragment e s27 s34 (quiet e 27) :=
    one (s := s27) (i := ⟨27,by decide⟩) ha.1 (h27.mem.symm ▸ ha.2.loaded) h27.running h27.pc
      rfl rfl op27 (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  have h34 : Ready e a 34 s34 := h27.jump _ (28) (by decide)
  let s35 := (s34.setPState (AddWithCarry64 (addr g) (~~~3#64) true).2).advancePC
  have op34 : e.prog.evalInst (cmpImm 10 3) s34 = s35 := by
    rw [cmp34]
    simp (config := {decide := true}) only [s34, s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits, s35]
    <;> rfl
  have w34 : Fragment e s34 s35 (quiet e 34) :=
    one (s := s34) (i := ⟨34,by decide⟩) ha.1 (h34.mem.symm ▸ ha.2.loaded) h34.running h34.pc
      rfl rfl op34 (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have h35 : Ready e a 35 s35 := h34.flags _
  have flag35 : addr g ≠ 3#64 ↔ ¬ g = 3 := by
    rw [ne_eq,← BitVec.toNat_inj,natWord g (by omega)];rfl
  have jump35 : e.prog.evalInst (.bCond .NE 16) s35 = if ¬ g = 3 then
      s35.setPC (s35.pc + 16) else s35.advancePC := by
    rw [decideNE _ _ (addr g) 3#64 _ rfl]
    simp only [flag35]
  by_cases last : g = 3
  case neg =>
    simp only [ite_eq_right last]
    let s36 := s35.setPC (s35.pc + (16))
    have op35 : e.prog.evalInst (.bCond .NE 16) s35 = s36 := by
      rw [jump35,ite_eq_left last]
    have w35 : Fragment e s35 s36 (quiet e 35) :=
      one (s := s35) (i := ⟨35,by decide⟩) ha.1 (h35.mem.symm ▸ ha.2.loaded) h35.running h35.pc
        rfl rfl op35 (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
    have h36 : Ready e a 39 s36 := h35.jump _ (16) (by decide)
    exact extend w21 (extend w22 (extend w23 (extend w24 (extend w25 (extend w26 (extend w27 (extend w34 (extend w35 (fail ha _ h36)))))))))
  simp only [ite_eq_left last]
  let s36 := s35.advancePC
  have op35 : e.prog.evalInst (.bCond .NE 16) s35 = s36 := by
    rw [jump35,ite_eq_right (not_not_intro last)]
  have w35 : Fragment e s35 s36 (quiet e 35) :=
    one (s := s35) (i := ⟨35,by decide⟩) ha.1 (h35.mem.symm ▸ ha.2.loaded) h35.running h35.pc
      rfl rfl op35 (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  have h36 : Ready e a 36 s36 := h35.next
  have tail := finish he ha _ h36 (pack p v) (by have := packBound bp ok;omega)
    (by simp (config := {decide := true}) only [s36, s35, s34, s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, _ptr, rem, acc, num, groups, digits] <;> rfl)
  exact extend w21 (extend w22 (extend w23 (extend w24 (extend w25 (extend w26 (extend w27 (extend w34 (extend w35 (tail)))))))))

private theorem restart {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (n i p g : Nat) (bg : g ≤ 3)
    (ih : g < 3 → Chain e m a (i+1) p (g+1) 0 0 n)
    (s28 : State) (h28 : Ready e a 28 s28) (ptr : get s28 0 = addr (a.left+i))
    (rem : get s28 1 = addr (n+1)) (acc : get s28 9 = addr p) (groups : get s28 10 = addr g) :
    Runs e m a s28 (if g < 3 then scan m a (i+1) p (g+1) 0 0 n else none)
      (quiet e 28 :: quiet e 29 :: (if g < 3 then
        quiet e 30 :: quiet e 31 :: quiet e 32 :: quiet e 33 ::
        quiet e 3 :: quiet e 4 :: path e m a (i+1) p (g+1) 0 0 n
        else failLog e)) := by
  let s29 := (s28.setPState (AddWithCarry64 (addr g) (~~~3#64) true).2).advancePC
  have op28 : e.prog.evalInst (cmpImm 10 3) s28 = s29 := by
    rw [cmp28]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups, s29]
    <;> rfl
  have w28 : Fragment e s28 s29 (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 (h28.mem.symm ▸ ha.2.loaded) h28.running h28.pc
      rfl rfl op28 (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have h29 : Ready e a 29 s29 := h28.flags _
  have flag29 : (3#64).toNat ≤ (addr g).toNat ↔ ¬ g < 3 := by
    rw [natWord g (by omega),Nat.not_lt];rfl
  have jump29 : e.prog.evalInst (.bCond .CS 40) s29 = if ¬ g < 3 then
      s29.setPC (s29.pc + 40) else s29.advancePC := by
    rw [decideCS _ _ (addr g) 3#64 _ rfl]
    simp only [flag29]
  by_cases slots : g < 3
  case neg =>
    simp only [ite_eq_right slots]
    let s30 := s29.setPC (s29.pc + (40))
    have op29 : e.prog.evalInst (.bCond .CS 40) s29 = s30 := by
      rw [jump29,ite_eq_left slots]
    have w29 : Fragment e s29 s30 (quiet e 29) :=
      one (s := s29) (i := ⟨29,by decide⟩) ha.1 (h29.mem.symm ▸ ha.2.loaded) h29.running h29.pc
        rfl rfl op29 (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
    have h30 : Ready e a 39 s30 := h29.jump _ (40) (by decide)
    exact extend w28 (extend w29 (fail ha _ h30))
  simp only [ite_eq_left slots]
  let s30 := s29.advancePC
  have op29 : e.prog.evalInst (.bCond .CS 40) s29 = s30 := by
    rw [jump29,ite_eq_right (not_not_intro slots)]
  have w29 : Fragment e s29 s30 (quiet e 29) :=
    one (s := s29) (i := ⟨29,by decide⟩) ha.1 (h29.mem.symm ▸ ha.2.loaded) h29.running h29.pc
      rfl rfl op29 (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
  have h30 : Ready e a 30 s30 := h29.next
  let s31 := (put s30 10 (addr (g+1))).advancePC
  have op30 : e.prog.evalInst (immOp .ADD 10 10 1) s30 = s31 := by
    unfold s31
    rw [incStep]
    simp (config := {decide := true}) only [s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [show (1 : BitVec 64) = addr 1 from rfl,← BitVec.ofNat_add]
    <;> rfl
  have w30 : Fragment e s30 s31 (quiet e 30) :=
    one (s := s30) (i := ⟨30,by decide⟩) ha.1 (h30.mem.symm ▸ ha.2.loaded) h30.running h30.pc
      rfl rfl op30 (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  have h31 : Ready e a 31 s31 := h30.update 10 _ (by decide) (by decide)
  let s32 := (put s31 0 (addr (a.left+(i+1)))).advancePC
  have op31 : e.prog.evalInst (immOp .ADD 0 0 1) s31 = s32 := by
    unfold s32
    rw [incStep]
    simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [show (1 : BitVec 64) = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
    <;> rfl
  have w31 : Fragment e s31 s32 (quiet e 31) :=
    one (s := s31) (i := ⟨31,by decide⟩) ha.1 (h31.mem.symm ▸ ha.2.loaded) h31.running h31.pc
      rfl rfl op31 (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have h32 : Ready e a 32 s32 := h31.update 0 _ (by decide) (by decide)
  let s33 := (put s32 1 (addr n)).advancePC
  have op32 : e.prog.evalInst (immOp .SUB 1 1 1) s32 = s33 := by
    unfold s33
    rw [decStep]
    simp (config := {decide := true}) only [s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [subOne]
    <;> rfl
  have w32 : Fragment e s32 s33 (quiet e 32) :=
    one (s := s32) (i := ⟨32,by decide⟩) ha.1 (h32.mem.symm ▸ ha.2.loaded) h32.running h32.pc
      rfl rfl op32 (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have h33 : Ready e a 33 s33 := h32.update 1 _ (by decide) (by decide)
  let s3 := s33.setPC (s33.pc + (-120))
  have op33 : e.prog.evalInst (.b (-120)) s33 = s3 := rfl
  have w33 : Fragment e s33 s3 (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 (h33.mem.symm ▸ ha.2.loaded) h33.running h33.pc
      rfl rfl op33 (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  have h3 : Ready e a 3 s3 := h33.jump _ (-120) (by decide)
  let s4 := (put s3 11 (addr 0)).advancePC
  have op3 : e.prog.evalInst (movZ 11 0) s3 = s4 := by
    rfl
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc
      rfl rfl op3 (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have h4 : Ready e a 4 s4 := h3.update 11 _ (by decide) (by decide)
  let s5 := (put s4 12 (addr 0)).advancePC
  have op4 : e.prog.evalInst (movZ 12 0) s4 = s5 := by
    rfl
  have w4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc
      rfl rfl op4 (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have h5 : Ready e a 5 s5 := h4.update 12 _ (by decide) (by decide)
  have next := ih slots
  have tail := next _ h5
    (by simp (config := {decide := true}) only [s5, s4, s3, s33, s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, s3, s33, s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, s3, s33, s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, s3, s33, s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, s3, s33, s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, s3, s33, s32, s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, groups] <;> rfl)
  exact extend w28 (extend w29 (extend w30 (extend w31 (extend w32 (extend w33 (extend w3 (extend w4 (tail))))))))

private theorem parseNext {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (n i p g v d : Nat) (total : i+(n+1) = a.count) (bp : p < 2^32) (bg : g ≤ 3)
    (bv : v < 10^d) (bd : d ≤ 3)
    (ih : ∀ i p g v d, i+n = a.count → p < 2^32 → g ≤ 3 →
      v < 10^d → d ≤ 3 → Chain e m a i p g v d n)
    (s21 : State) (h21 : Ready e a 21 s21)
    (ptr : get s21 0 = addr (a.left+i)) (rem : get s21 1 = addr (n+1))
    (acc : get s21 9 = addr p) (groups : get s21 10 = addr g)
    (num : get s21 11 = addr v) (digits : get s21 12 = addr d) :
    Runs e m a s21 (if d = 0 then none else if v < 256 then (if g < 3 then scan m a (i+1) (pack p v) (g+1) 0 0 n else none) else none)
      (quiet e 21 :: (if d = 0 then failLog e else
        quiet e 22 :: quiet e 23 :: (if v < 256 then
          quiet e 24 :: quiet e 25 :: quiet e 26 :: quiet e 27 ::
        quiet e 28 :: quiet e 29 :: (if g < 3 then
            quiet e 30 :: quiet e 31 :: quiet e 32 :: quiet e 33 ::
        quiet e 3 :: quiet e 4 :: path e m a (i+1) (pack p v) (g+1) 0 0 n
          else failLog e)
        else failLog e))) := by
  have bound := countBound he
  have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
  have flag21 : get s21 12 = 0 ↔ d = 0 := by
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits]
    rw [← BitVec.toNat_inj,natWord d (by omega)];rfl
  have jump21 : e.prog.evalInst (.cbz .W64 false (r 12) 72) s21 = if d = 0 then
      s21.setPC (s21.pc + 72) else s21.advancePC := by
    rw [checkZero]
    simp only [flag21]
  by_cases empty : d = 0
  case pos =>
    simp only [ite_eq_left empty]
    let s22 := s21.setPC (s21.pc + (72))
    have op21 : e.prog.evalInst (.cbz .W64 false (r 12) 72) s21 = s22 := by
      rw [jump21,ite_eq_left empty]
    have w21 : Fragment e s21 s22 (quiet e 21) :=
      one (s := s21) (i := ⟨21,by decide⟩) ha.1 (h21.mem.symm ▸ ha.2.loaded) h21.running h21.pc
        rfl rfl op21 (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
    have h22 : Ready e a 39 s22 := h21.jump _ (72) (by decide)
    exact extend w21 (fail ha _ h22)
  simp only [ite_eq_right empty]
  let s22 := s21.advancePC
  have op21 : e.prog.evalInst (.cbz .W64 false (r 12) 72) s21 = s22 := by
    rw [jump21,ite_eq_right empty]
  have w21 : Fragment e s21 s22 (quiet e 21) :=
    one (s := s21) (i := ⟨21,by decide⟩) ha.1 (h21.mem.symm ▸ ha.2.loaded) h21.running h21.pc
      rfl rfl op21 (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have h22 : Ready e a 22 s22 := h21.next
  let s23 := (s22.setPState (AddWithCarry64 (addr v) (~~~256#64) true).2).advancePC
  have op22 : e.prog.evalInst (cmpImm 11 256) s22 = s23 := by
    rw [cmp22]
    simp (config := {decide := true}) only [s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, s23]
    <;> rfl
  have w22 : Fragment e s22 s23 (quiet e 22) :=
    one (s := s22) (i := ⟨22,by decide⟩) ha.1 (h22.mem.symm ▸ ha.2.loaded) h22.running h22.pc
      rfl rfl op22 (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have h23 : Ready e a 23 s23 := h22.flags _
  have flag23 : (256#64).toNat ≤ (addr v).toNat ↔ ¬ v < 256 := by
    rw [natWord v (by omega),Nat.not_lt];rfl
  have jump23 : e.prog.evalInst (.bCond .CS 64) s23 = if ¬ v < 256 then
      s23.setPC (s23.pc + 64) else s23.advancePC := by
    rw [decideCS _ _ (addr v) 256#64 _ rfl]
    simp only [flag23]
  by_cases ok : v < 256
  case neg =>
    simp only [ite_eq_right ok]
    let s24 := s23.setPC (s23.pc + (64))
    have op23 : e.prog.evalInst (.bCond .CS 64) s23 = s24 := by
      rw [jump23,ite_eq_left ok]
    have w23 : Fragment e s23 s24 (quiet e 23) :=
      one (s := s23) (i := ⟨23,by decide⟩) ha.1 (h23.mem.symm ▸ ha.2.loaded) h23.running h23.pc
        rfl rfl op23 (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
    have h24 : Ready e a 39 s24 := h23.jump _ (64) (by decide)
    exact extend w21 (extend w22 (extend w23 (fail ha _ h24)))
  simp only [ite_eq_left ok]
  let s24 := s23.advancePC
  have op23 : e.prog.evalInst (.bCond .CS 64) s23 = s24 := by
    rw [jump23,ite_eq_right (not_not_intro ok)]
  have w23 : Fragment e s23 s24 (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 (h23.mem.symm ▸ ha.2.loaded) h23.running h23.pc
      rfl rfl op23 (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have h24 : Ready e a 24 s24 := h23.next
  let s25 := (put s24 9 (addr p >>> (8 : Nat))).advancePC
  have op24 : e.prog.evalInst (lsr 9 9 8) s24 = s25 := by
    unfold s25
    rw [lsrStep _ _ _ _ _ (by decide)]
    simp (config := {decide := true}) only [s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w24 : Fragment e s24 s25 (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (h24.mem.symm ▸ ha.2.loaded) h24.running h24.pc
      rfl rfl op24 (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have h25 : Ready e a 25 s25 := h24.update 9 _ (by decide) (by decide)
  let s26 := (put s25 11 (addr v <<< (24 : Nat))).advancePC
  have op25 : e.prog.evalInst (lsl 11 11 24) s25 = s26 := by
    unfold s26
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w25 : Fragment e s25 s26 (quiet e 25) :=
    one (s := s25) (i := ⟨25,by decide⟩) ha.1 (h25.mem.symm ▸ ha.2.loaded) h25.running h25.pc
      rfl rfl op25 (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have h26 : Ready e a 26 s26 := h25.update 11 _ (by decide) (by decide)
  let s27 := (put s26 9 (addr (pack p v))).advancePC
  have op26 : e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 11)) s26 = s27 := by
    unfold s27
    rw [addRegStep]
    simp (config := {decide := true}) only [s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [shiftPack bp]
    <;> rfl
  have w26 : Fragment e s26 s27 (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 (h26.mem.symm ▸ ha.2.loaded) h26.running h26.pc
      rfl rfl op26 (Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,rfl,rfl⟩)
  have h27 : Ready e a 27 s27 := h26.update 9 _ (by decide) (by decide)
  have flag27 : get s27 1 = 0 ↔ False := by
    simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits]
    rw [← BitVec.toNat_inj,natWord (n+1) (by omega)]
    change (n+1 = 0 ↔ False);simp
  have jump27 : e.prog.evalInst (.cbz .W64 false (r 1) 28) s27 = if False then
      s27.setPC (s27.pc + 28) else s27.advancePC := by
    rw [checkZero]
    simp only [flag27]
  let s28 := s27.advancePC
  have op27 : e.prog.evalInst (.cbz .W64 false (r 1) 28) s27 = s28 := by
    rw [jump27,ite_eq_right (by decide : ¬False)]
  have w27 : Fragment e s27 s28 (quiet e 27) :=
    one (s := s27) (i := ⟨27,by decide⟩) ha.1 (h27.mem.symm ▸ ha.2.loaded) h27.running h27.pc
      rfl rfl op27 (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  have h28 : Ready e a 28 s28 := h27.next
  have next (slots : g < 3) := ih (i+1) (pack p v) (g+1) 0 0 (by omega) (packBound bp ok) (by omega) (by decide) (by decide)
  have tail := restart ha n i (pack p v) g bg next s28 h28
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
  exact extend w21 (extend w22 (extend w23 (extend w24 (extend w25 (extend w26 (extend w27 (tail)))))))

private theorem parseByte {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (n i p g v d : Nat) (total : i+(n+1) = a.count) (bp : p < 2^32) (bg : g ≤ 3)
    (bv : v < 10^d) (bd : d ≤ 3)
    (ih : ∀ i p g v d, i+n = a.count → p < 2^32 → g ≤ 3 →
      v < 10^d → d ≤ 3 → Chain e m a i p g v d n)
    (s9 : State) (h9 : Ready e a 9 s9)
    (ptr : get s9 0 = addr (a.left+i)) (rem : get s9 1 = addr (n+1))
    (acc : get s9 9 = addr p) (groups : get s9 10 = addr g)
    (num : get s9 11 = addr v) (digits : get s9 12 = addr d) (b : Nat) (char : get s9 13 = addr b)
    (valBound : (addr b - 48#64).toNat < 10 ↔ 48 ≤ b ∧ b ≤ 57) :
    Runs e m a s9 (if 48 ≤ b ∧ b ≤ 57 then (if d < 3 then scan m a (i+1) p g (10*v+(b-48)) (d+1) n else none) else none)
      (quiet e 9 :: quiet e 10 :: quiet e 11 :: (if 48 ≤ b ∧ b ≤ 57 then
        quiet e 12 :: quiet e 13 :: (if d < 3 then
          quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 ::
        quiet e 18 :: quiet e 19 :: quiet e 20 :: path e m a (i+1) p g (10*v+(b-48)) (d+1) n
        else failLog e)
      else failLog e)) := by
  have bound := countBound he
  let s10 := (put s9 13 (addr b - 48#64)).advancePC
  have op9 : e.prog.evalInst (immOp .SUB 13 13 48) s9 = s10 := by
    unfold s10
    rw [sub48]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w9 : Fragment e s9 s10 (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 (h9.mem.symm ▸ ha.2.loaded) h9.running h9.pc
      rfl rfl op9 (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have h10 : Ready e a 10 s10 := h9.update 13 _ (by decide) (by decide)
  let s11 := (s10.setPState (AddWithCarry64 (addr b - 48#64) (~~~10#64) true).2).advancePC
  have op10 : e.prog.evalInst (cmpImm 13 10) s10 = s11 := by
    rw [cmp10]
    simp (config := {decide := true}) only [s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, s11]
    <;> rfl
  have w10 : Fragment e s10 s11 (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 (h10.mem.symm ▸ ha.2.loaded) h10.running h10.pc
      rfl rfl op10 (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  have h11 : Ready e a 11 s11 := h10.flags _
  have flag11 : (10#64).toNat ≤ (addr b - 48#64).toNat ↔ ¬ (48 ≤ b ∧ b ≤ 57) := by
    rw [← valBound,Nat.not_lt];rfl
  have jump11 : e.prog.evalInst (.bCond .CS 112) s11 = if ¬ (48 ≤ b ∧ b ≤ 57) then
      s11.setPC (s11.pc + 112) else s11.advancePC := by
    rw [decideCS _ _ (addr b - 48#64) 10#64 _ rfl]
    simp only [flag11]
  by_cases valid : 48 ≤ b ∧ b ≤ 57
  case neg =>
    simp only [ite_eq_right valid]
    let s12 := s11.setPC (s11.pc + (112))
    have op11 : e.prog.evalInst (.bCond .CS 112) s11 = s12 := by
      rw [jump11,ite_eq_left valid]
    have w11 : Fragment e s11 s12 (quiet e 11) :=
      one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc
        rfl rfl op11 (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
    have h12 : Ready e a 39 s12 := h11.jump _ (112) (by decide)
    exact extend w9 (extend w10 (extend w11 (fail ha _ h12)))
  simp only [ite_eq_left valid]
  let s12 := s11.advancePC
  have op11 : e.prog.evalInst (.bCond .CS 112) s11 = s12 := by
    rw [jump11,ite_eq_right (not_not_intro valid)]
  have w11 : Fragment e s11 s12 (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc
      rfl rfl op11 (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have h12 : Ready e a 12 s12 := h11.next
  let s13 := (s12.setPState (AddWithCarry64 (addr d) (~~~3#64) true).2).advancePC
  have op12 : e.prog.evalInst (cmpImm 12 3) s12 = s13 := by
    rw [cmp12]
    simp (config := {decide := true}) only [s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, s13]
    <;> rfl
  have w12 : Fragment e s12 s13 (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 (h12.mem.symm ▸ ha.2.loaded) h12.running h12.pc
      rfl rfl op12 (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have h13 : Ready e a 13 s13 := h12.flags _
  have flag13 : (3#64).toNat ≤ (addr d).toNat ↔ ¬ d < 3 := by
    rw [natWord d (by omega),Nat.not_lt];rfl
  have jump13 : e.prog.evalInst (.bCond .CS 104) s13 = if ¬ d < 3 then
      s13.setPC (s13.pc + 104) else s13.advancePC := by
    rw [decideCS _ _ (addr d) 3#64 _ rfl]
    simp only [flag13]
  by_cases width : d < 3
  case neg =>
    simp only [ite_eq_right width]
    let s14 := s13.setPC (s13.pc + (104))
    have op13 : e.prog.evalInst (.bCond .CS 104) s13 = s14 := by
      rw [jump13,ite_eq_left width]
    have w13 : Fragment e s13 s14 (quiet e 13) :=
      one (s := s13) (i := ⟨13,by decide⟩) ha.1 (h13.mem.symm ▸ ha.2.loaded) h13.running h13.pc
        rfl rfl op13 (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
    have h14 : Ready e a 39 s14 := h13.jump _ (104) (by decide)
    exact extend w9 (extend w10 (extend w11 (extend w12 (extend w13 (fail ha _ h14)))))
  simp only [ite_eq_left width]
  let s14 := s13.advancePC
  have op13 : e.prog.evalInst (.bCond .CS 104) s13 = s14 := by
    rw [jump13,ite_eq_right (not_not_intro width)]
  have w13 : Fragment e s13 s14 (quiet e 13) :=
    one (s := s13) (i := ⟨13,by decide⟩) ha.1 (h13.mem.symm ▸ ha.2.loaded) h13.running h13.pc
      rfl rfl op13 (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
  have h14 : Ready e a 14 s14 := h13.next
  let s15 := (put s14 11 (addr v + (addr v <<< (2 : Nat)))).advancePC
  have op14 : e.prog.evalInst (add 11 11 11 2) s14 = s15 := by
    unfold s15
    rw [addStep _ _ _ _ _ _ (by decide)]
    simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w14 : Fragment e s14 s15 (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 (h14.mem.symm ▸ ha.2.loaded) h14.running h14.pc
      rfl rfl op14 (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have h15 : Ready e a 15 s15 := h14.update 11 _ (by decide) (by decide)
  let s16 := (put s15 11 ((addr v + (addr v <<< (2 : Nat))) <<< (1 : Nat))).advancePC
  have op15 : e.prog.evalInst (lsl 11 11 1) s15 = s16 := by
    unfold s16
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    <;> rfl
  have w15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 (h15.mem.symm ▸ ha.2.loaded) h15.running h15.pc
      rfl rfl op15 (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have h16 : Ready e a 16 s16 := h15.update 11 _ (by decide) (by decide)
  let s17 := (put s16 11 (addr (10*v+(b-48)))).advancePC
  have op16 : e.prog.evalInst (regOp .ADD (r 11) (r 11) (r 13)) s16 = s17 := by
    unfold s17
    rw [addRegStep]
    simp (config := {decide := true}) only [s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [digitStep valid.1]
    <;> rfl
  have w16 : Fragment e s16 s17 (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (h16.mem.symm ▸ ha.2.loaded) h16.running h16.pc
      rfl rfl op16 (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have h17 : Ready e a 17 s17 := h16.update 11 _ (by decide) (by decide)
  let s18 := (put s17 12 (addr (d+1))).advancePC
  have op17 : e.prog.evalInst (immOp .ADD 12 12 1) s17 = s18 := by
    unfold s18
    rw [incStep]
    simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [show (1 : BitVec 64) = addr 1 from rfl,← BitVec.ofNat_add]
    <;> rfl
  have w17 : Fragment e s17 s18 (quiet e 17) :=
    one (s := s17) (i := ⟨17,by decide⟩) ha.1 (h17.mem.symm ▸ ha.2.loaded) h17.running h17.pc
      rfl rfl op17 (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have h18 : Ready e a 18 s18 := h17.update 12 _ (by decide) (by decide)
  let s19 := (put s18 0 (addr (a.left+(i+1)))).advancePC
  have op18 : e.prog.evalInst (immOp .ADD 0 0 1) s18 = s19 := by
    unfold s19
    rw [incStep]
    simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [show (1 : BitVec 64) = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
    <;> rfl
  have w18 : Fragment e s18 s19 (quiet e 18) :=
    one (s := s18) (i := ⟨18,by decide⟩) ha.1 (h18.mem.symm ▸ ha.2.loaded) h18.running h18.pc
      rfl rfl op18 (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have h19 : Ready e a 19 s19 := h18.update 0 _ (by decide) (by decide)
  let s20 := (put s19 1 (addr n)).advancePC
  have op19 : e.prog.evalInst (immOp .SUB 1 1 1) s19 = s20 := by
    unfold s20
    rw [decStep]
    simp (config := {decide := true}) only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char, show Lantern.Proofs.ARM64.lantern_seen_size.value = get from rfl]
    rw [subOne]
    <;> rfl
  have w19 : Fragment e s19 s20 (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 (h19.mem.symm ▸ ha.2.loaded) h19.running h19.pc
      rfl rfl op19 (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have h20 : Ready e a 20 s20 := h19.update 1 _ (by decide) (by decide)
  let s5 := s20.setPC (s20.pc + (-60))
  have op20 : e.prog.evalInst (.b (-60)) s20 = s5 := rfl
  have w20 : Fragment e s20 s5 (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (h20.mem.symm ▸ ha.2.loaded) h20.running h20.pc
      rfl rfl op20 (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have h5 : Ready e a 5 s5 := h20.jump _ (-60) (by decide)
  have next := ih (i+1) p g (10*v+(b-48)) (d+1) (by omega) bp bg (by rw [Nat.pow_succ];omega) (by omega)
  have tail := next _ h5
    (by simp (config := {decide := true}) only [s5, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, char] <;> rfl)
  exact extend w9 (extend w10 (extend w11 (extend w12 (extend w13 (extend w14 (extend w15 (extend w16 (extend w17 (extend w18 (extend w19 (extend w20 (tail))))))))))))

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (n i p g v d : Nat) (total : i+n = a.count) (bp : p < 2^32) (bg : g ≤ 3)
    (bv : v < 10^d) (bd : d ≤ 3) : Chain e m a i p g v d n := by
  induction n generalizing i p g v d with
  | zero =>
    intro s5 h5 ptr rem acc groups num digits
    have bound := countBound he
    have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
    simp only [scan,path]
    have flag5 : get s5 1 = 0 ↔ True := by
      rw [rem];exact iff_true_intro rfl
    have jump5 : e.prog.evalInst (.cbz .W64 false (r 1) 64) s5 = if True then
        s5.setPC (s5.pc + 64) else s5.advancePC := by
      rw [checkZero]
      simp only [flag5]
    let s21 := s5.setPC (s5.pc + (64))
    have op5 : e.prog.evalInst (.cbz .W64 false (r 1) 64) s5 = s21 := by
      rw [jump5,ite_eq_left trivial]
    have w5 : Fragment e s5 s21 (quiet e 5) :=
      one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc
        rfl rfl op5 (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
    have h21 : Ready e a 21 s21 := h5.jump _ (64) (by decide)
    have tail := parseLast ha he i p g v d total bp bg bv bd s21 h21
      (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
      (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
      (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
      (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
      (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
      (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
    exact extend w5 (tail)

  | succ n ih =>
    intro s5 h5 ptr rem acc groups num digits
    have bound := countBound he
    have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
    simp only [scan,path]
    have flag5 : get s5 1 = 0 ↔ False := by
      rw [rem,← BitVec.toNat_inj,natWord (n+1) (by omega)]
      change (n+1 = 0 ↔ False);simp
    have jump5 : e.prog.evalInst (.cbz .W64 false (r 1) 64) s5 = if False then
        s5.setPC (s5.pc + 64) else s5.advancePC := by
      rw [checkZero]
      simp only [flag5]
    let s6 := s5.advancePC
    have op5 : e.prog.evalInst (.cbz .W64 false (r 1) 64) s5 = s6 := by
      rw [jump5,ite_eq_right (by decide : ¬False)]
    have w5 : Fragment e s5 s6 (quiet e 5) :=
      one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc
        rfl rfl op5 (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
    have h6 : Ready e a 6 s6 := h5.next
    let b := digit m a i
    rw [show digit m a i = b from rfl]
    have hb : b < 256 := byteBound m a i
    have l : get s6 0 = addr (a.left+i) := ptr
    let s7 := (put s6 13 (addr b)).advancePC
    have loc6 : get s6 0 + 0#64 = addr (a.left+i) := by rw [BitVec.add_zero,l]
    have can6 : s6.mem.canRead (get s6 0) 1 = true := by
      rw [l,h6.mem]
      exact ha.2.readPerm _ (Or.inl (byteWithin he.leftFit (by omega : i+1 ≤ a.count)))
    have read6 : e.prog.evalInst (octet 13 0) s6 = s7 := by
      unfold s7 b
      rw [loadOctet _ _ _ _ can6,l,h6.mem,ha.2.memory,castDigit]
    have w6 : Fragment e s6 s7 (byteLog e 6 (a.left+i)) :=
      one (s := s6) (i := ⟨6,by decide⟩) ha.1 (h6.mem.symm ▸ ha.2.loaded) h6.running h6.pc rfl rfl
        read6 (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc6,rfl⟩)
    have h7 : Ready e a 7 s7 := h6.update 13 _ (by decide) (by decide)
    let s8 := (s7.setPState (AddWithCarry64 (addr b) (~~~46#64) true).2).advancePC
    have op7 : e.prog.evalInst (cmpImm 13 46) s7 = s8 := by
      rw [cmp7]
      simp (config := {decide := true}) only [s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits, s8]
      <;> rfl
    have w7 : Fragment e s7 s8 (quiet e 7) :=
      one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded) h7.running h7.pc
        rfl rfl op7 (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
    have h8 : Ready e a 8 s8 := h7.flags _
    have flag8 : addr b = 46#64 ↔ b = 46 := by
      rw [← BitVec.toNat_inj,natWord b (by omega)];rfl
    have jump8 : e.prog.evalInst (.bCond .EQ 52) s8 = if b = 46 then
        s8.setPC (s8.pc + 52) else s8.advancePC := by
      rw [decideEQ _ _ (addr b) 46#64 _ rfl]
      simp only [flag8]
    by_cases dot : b = 46
    · simp only [ite_eq_left dot]
      let s21 := s8.setPC (s8.pc + (52))
      have op8 : e.prog.evalInst (.bCond .EQ 52) s8 = s21 := by
        rw [jump8,ite_eq_left dot]
      have w8 : Fragment e s8 s21 (quiet e 8) :=
        one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc
          rfl rfl op8 (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
      have h21 : Ready e a 21 s21 := h8.jump _ (52) (by decide)
      have tail := parseNext ha he n i p g v d total bp bg bv bd ih s21 h21
        (by simp (config := {decide := true}) only [s21, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
      exact extend w5 (extend w6 (extend w7 (extend w8 (tail))))
    · simp only [ite_eq_right dot]
      let s9 := s8.advancePC
      have op8 : e.prog.evalInst (.bCond .EQ 52) s8 = s9 := by
        rw [jump8,ite_eq_right dot]
      have w8 : Fragment e s8 s9 (quiet e 8) :=
        one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc
          rfl rfl op8 (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
      have h9 : Ready e a 9 s9 := h8.next
      have tail := parseByte ha he n i p g v d total bp bg bv bd ih s9 h9
        (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl)
        (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl) b (by simp (config := {decide := true}) only [s9, s8, s7, s6, getPc, getPS, getNext, getPutSame, getPutOther, ptr, rem, acc, num, groups, digits] <;> rfl) (validDigit _ _ _)
      exact extend w5 (extend w6 (extend w7 (extend w8 (tail))))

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
  let s2 := (put s1 9 (addr 0)).advancePC
  have op1 : e.prog.evalInst (movZ 9 0) s1 = s2 := by
    rfl
  have w1 : Fragment e s1 s2 (quiet e 1) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 (h1.mem.symm ▸ ha.2.loaded) h1.running h1.pc
      rfl rfl op1 (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have h2 : Ready e a 2 s2 := h1.update 9 _ (by decide) (by decide)
  let s3 := (put s2 10 (addr 0)).advancePC
  have op2 : e.prog.evalInst (movZ 10 0) s2 = s3 := by
    rfl
  have w2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 (h2.mem.symm ▸ ha.2.loaded) h2.running h2.pc
      rfl rfl op2 (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have h3 : Ready e a 3 s3 := h2.update 10 _ (by decide) (by decide)
  let s4 := (put s3 11 (addr 0)).advancePC
  have op3 : e.prog.evalInst (movZ 11 0) s3 = s4 := by
    rfl
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc
      rfl rfl op3 (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have h4 : Ready e a 4 s4 := h3.update 11 _ (by decide) (by decide)
  let s5 := (put s4 12 (addr 0)).advancePC
  have op4 : e.prog.evalInst (movZ 12 0) s4 = s5 := by
    rfl
  have w4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc
      rfl rfl op4 (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have h5 : Ready e a 5 s5 := h4.update 12 _ (by decide) (by decide)

  have next := loop ha he a.count 0 0 0 0 0 (Nat.zero_add _) (by decide) (by decide) (by decide) (by decide)
  have tail := next s5 h5
    (by simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPutSame,getPutOther,l,Nat.add_zero])
    (by simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPutSame,getPutOther])
    (by rfl) (by rfl) (by rfl) (by rfl)
  exact extend w0 (extend w1 (extend w2 (extend w3 (extend w4 (tail)))))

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
  have miss : Safe e a (failLog e) 2 := (nil.skip 40).skip 39
  have ok : Safe e a (finishLog e a) 3 :=
    ((nil.skip 38).skip 37).add 36 [⟨true,addr a.out,8⟩] (by simp)
  have aux (n i p g v d : Nat) (fit : i+n ≤ a.count) :
      Safe e a (path e m a i p g v d n) (24*n+15) := by
    induction n generalizing i p g v d with
    | zero =>
      simp only [path]
      split
      · exact ((miss.skip 21).skip 5).weaken (by omega)
      · split
        · split
          · exact ((((((((((ok.skip 35).skip 34).skip 27).skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).skip 5).weaken (by omega)
          · exact ((((((((((miss.skip 35).skip 34).skip 27).skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).skip 5).weaken (by omega)
        · exact ((((miss.skip 23).skip 22).skip 21).skip 5).weaken (by omega)
    | succ n ih =>
      simp only [path]
      split
      · split
        · exact (((((miss.skip 21).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
        · split
          · split
            · exact ((((((((((((((((((((ih (i+1) (pack p v) (g+1) 0 0 (by omega)).skip 4).skip 3).skip 33).skip 32).skip 31).skip 30).skip 29).skip 28).skip 27).skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
            · exact (((((((((((((miss.skip 29).skip 28).skip 27).skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
          · exact (((((((miss.skip 23).skip 22).skip 21).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
      · split
        · split
          · exact (((((((((((((((((ih (i+1) p g (10*v+(digit m a i-48)) (d+1) (by omega)).skip 20).skip 19).skip 18).skip 17).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
          · exact (((((((((miss.skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
        · exact (((((((miss.skip 11).skip 10).skip 9).skip 8).skip 7).add 6 [⟨false,addr (a.left + i),1⟩] (fun _ hx => Or.inr (Or.inl ⟨i,by omega,List.mem_singleton.mp hx⟩))).skip 5).weaken (by omega)
  unfold stepBound
  exact ((((((aux a.count 0 0 0 0 0 (by omega)).skip 4).skip 3).skip 2).skip 1).query 0 0 (by decide)).weaken (by omega)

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
  have aux (n i p g v d : Nat) (fit : i+n ≤ a.count) :
      path e₁ m₁ a i p g v d n = path e₂ m₂ a i p g v d n := by
    induction n generalizing i p g v d with
    | zero => simp only [path,quiet,finishLog,failLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have same (x y z w : Nat) := ih (i+1) x y z w (by omega)
      have eq := agree i (by omega)
      simp only [path,byteLog,failLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,eq,same]
  have all := aux a.count 0 0 0 0 0 (by omega)
  simp only [footprint,all,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.AppIpv4.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 164 then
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
  textBytes := 164
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 164 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 164),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 164 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 at h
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


end Lantern.ARM64.AppIpv4
