import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternReference.NodeServing
import LanternModels.ARM64.lantern_node_servingImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeServing

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeServing
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 16000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := (20+7*a.stride)*a.count+10

abbrev words := lantern_node_serving.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev cmp2 : Instr := .addSubImm .W64 .SUBS .xzr (r 11) 2 false
private abbrev indexed : Instr := .ldr .W64 .X64 false (r 11) (.RegOffset (r 14) (r 12) .UXTX 3)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)

private def publish : Instr := .str .X64 (r 9) (.Offset (r 3) 0)

def instrs : Array Instr :=
  #[movZ 9 0, field 10 2 0, .cbz .W64 false (r 10) 100,
    field 11 1 0, regOp .SUBS .xzr (r 9) (r 11), .bCond .CS 88,
    field 11 0 32, immOp .SUB 11 11 3, cmp2,
    .bCond .CS 48, field 12 0 40, field 13 0 80,
    lsr 13 13 3, immOp .ADD 14 0 88, regOp .SUBS .xzr (r 12) (r 13),
    .bCond .CS 24, indexed, regOp .SUBS .xzr (r 11) (r 10),
    .bCond .EQ 28, immOp .ADD 12 12 1, .b (-24),
    field 11 1 24, regOp .ADD (r 0) (r 0) (r 11), immOp .ADD 9 9 1,
    .b (-84), movZ 9 1, .b 8,
    movZ 9 0, publish, movZ 0 0,
    retInst]

theorem decoded (i : Fin 31) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 124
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 31} (pc : s.pc = pcAt e i.val) :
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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 9))).advancePC := by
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
  have hsize : e.prog.code.length = 124 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 124 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 31}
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
  layout : get s 1 = addr a.layout
  idPtr : get s 2 = addr a.key
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 28,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 29, quiet e 30]

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p) ∧
    f.mem = e.state.mem.write64 (addr a.out) (addr n)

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


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 28 b)
    (n : Nat) (bound : n < 2^64) (index : get b 9 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 29 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 30 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨30,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 30 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 28,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨28,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 3)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 29) :=
    one (s := c) (i := ⟨29,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_,rfl⟩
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


private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11 ∨ dst = 12 ∨ dst = 13)
    (hi : i < 31) (op : instrs[i]! = field dst base (addr off))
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.layout]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.idPtr]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst = 0 ∨ dst = 9 ∨ dst = 13 ∨ dst = 11 ∨ dst = 12 ∨ dst = 14)
    (hi : i < 31) (op : Instr) (hw : instrs[i]! = op)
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.layout]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.idPtr]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem sub3 (p : Program) (s : State) : p.evalInst (immOp .SUB 11 11 3) s =
    (put s 11 (get s 11 - 3#64)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~3#64) true).1).advancePC = _
  rw [subResult]

private theorem cmp2Step (p : Program) (s : State) : p.evalInst cmp2 s =
    (s.setPState (AddWithCarry64 (get s 11) (~~~2#64) true).2).advancePC := by rfl

private theorem baseStep (p : Program) (s : State) : p.evalInst (immOp .ADD 14 0 88) s =
    (put s 14 (get s 0 + addr 88)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem incStep (p : Program) (s : State) : p.evalInst (immOp .ADD 12 12 1) s =
    (put s 12 (get s 12 + addr 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem indexedStep (p : Program) (s : State)
    (hr : s.mem.canRead (get s 14 + (get s 12 <<< (3 : Nat))) 8 = true) :
    p.evalInst indexed s =
      (put s 11 (s.mem.read64 (get s 14 + (get s 12 <<< (3 : Nat))))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 14#5) + (s.readReg64 (.gpr 12#5) <<< (3 : Nat))) 8 = true at hr
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, extendVal,hr]
  <;> rfl

private theorem indexedAccess (s : State) :
    dataAccesses indexed s = [⟨false,get s 14 + (get s 12 <<< (3 : Nat)),8⟩] := by rfl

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

private theorem checkZero (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 10) 100) s =
      if get s 10 = 0 then s.setPC (s.pc + 100) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.layout,h.idPtr,h.out,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.layout,h.idPtr,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.layout,h.idPtr,h.out,h.saved⟩

def done (e : Env) (a : Args) (v : Nat) :=
  if v = 0 then quiet e 27 :: finishLog e a else quiet e 25 :: quiet e 26 :: finishLog e a

def probe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :
    Nat → Nat → List Event
  | _, 0 => quiet e 14 :: quiet e 15 :: tail
  | j, k+1 => quiet e 14 :: quiet e 15 :: readLog e 16 (item a i j) :: quiet e 17 :: quiet e 18 ::
    (if u64At m (item a i j) = key m a then done e a 1 else
      quiet e 19 :: quiet e 20 :: probe e m a i tail (j+1) k)

def advance (e : Env) (a : Args) (tail : List Event) :=
  readLog e 21 (a.layout+24) :: quiet e 22 :: quiet e 23 :: quiet e 24 :: tail

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 3 a.layout :: quiet e 4 :: quiet e 5 :: done e a 0
  | i, n+1 =>
    let tail := advance e a (scan e m a (i+1) n)
    readLog e 3 a.layout :: quiet e 4 :: quiet e 5 :: readLog e 6 (atIndex a i+32) ::
      quiet e 7 :: quiet e 8 :: quiet e 9 ::
      (if active m a i then
        readLog e 10 (atIndex a i+40) :: readLog e 11 (atIndex a i+80) :: quiet e 12 :: quiet e 13 ::
        probe e m a i tail (first m a i) (limit m a i - first m a i)
      else tail)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 a.key :: quiet e 2 ::
    (if key m a = 0 then done e a 0 else scan e m a 0 a.count)


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ s, Ready e a 3 s → get s 9 = addr i → get s 0 = addr (atIndex a i) →
    get s 10 = addr (key m a) → Runs e m a s (search m a i n) (scan e m a i n)

private def InnerChain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n j k : Nat) :=
  ∀ s, Ready e a 14 s → get s 9 = addr i → get s 0 = addr (atIndex a i) →
    get s 10 = addr (key m a) → get s 12 = addr j → get s 13 = addr (limit m a i) →
    get s 14 = addr (atIndex a i+88) →
    Runs e m a s (inner m a i j k (search m a (i+1) n))
      (probe e m a i (advance e a (scan e m a (i+1) n)) j k)

private theorem result0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s27 : State) (H27 : Ready e a 27 s27) :
    Runs e m a s27 0 (done e a 0) := by
  let s28 := (put s27 9 (0)).advancePC
  have eval27 : e.prog.evalInst (movZ 9 0) s27 = s28 := by
    exact movZStep _ _ 9 0
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 9 (0)
    (by decide) (by decide) (movZ 9 0) rfl eval27 (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := finish he ha s28 H28 0 (by decide)
    (by simp (config := {decide := true}) only [s28, getPc, getPS, getNext, getPutSame, getPutOther] <;> rfl)
  exact ⟨f,step27 _ _ (walk),post⟩

private theorem result1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s25 : State) (H25 : Ready e a 25 s25) :
    Runs e m a s25 1 (done e a 1) := by
  let s26 := (put s25 9 (1)).advancePC
  have eval25 : e.prog.evalInst (movZ 9 1) s25 = s26 := by
    exact movZStep _ _ 9 1
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 9 (1)
    (by decide) (by decide) (movZ 9 1) rfl eval25 (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  let s28 := s26.setPC (s26.pc + (8))
  have step26 : Fragment e s26 s28 (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 (H26.mem.symm ▸ ha.2.loaded) H26.running H26.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have H28 : Ready e a 28 s28 := H26.jump (8) (by decide)
  obtain ⟨f,walk,post⟩ := finish he ha s28 H28 1 (by decide)
    (by simp (config := {decide := true}) only [s28,s26,getPc,getNext,getPutSame] <;> rfl)
  exact ⟨f,step25 _ _ (step26 _ _ (walk)),post⟩

private theorem advanceRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (next : Chain e m a (i+1) n)
    (s21 : State) (H21 : Ready e a 21 s21) (ix : get s21 9 = addr i)
    (row : get s21 0 = addr (atIndex a i)) (id : get s21 10 = addr (key m a)) :
    Runs e m a s21 (search m a (i+1) n) (advance e a (scan e m a (i+1) n)) := by
  let s22 := (put s21 11 (addr (u64At m (a.layout+24)))).advancePC
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 11 1 24 (a.layout+24)
    (by decide) (by decide) rfl (by rw [H21.layout,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.layoutFit (by decide : 24+8 ≤ 32) hj)))
  let s23 := (put s22 0 (addr (atIndex a (i+1)))).advancePC
  have eval22 : e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 11)) s22 = s23 := by
    rw [addRegStep]
    simp (config := {decide := true}) only [s22, getPc, getPS, getNext, getPutSame, getPutOther, s23, row, he.strideEq, ← BitVec.ofNat_add, nextIndex]
    <;> rfl
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 0 (addr (atIndex a (i+1)))
    (by decide) (by decide) (regOp .ADD (r 0) (r 0) (r 11)) rfl eval22 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  let s24 := (put s23 9 (addr (i+1))).advancePC
  have eval23 : e.prog.evalInst (immOp .ADD 9 9 1) s23 = s24 := by
    rw [bump]
    simp (config := {decide := true}) only [s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, s24, ix, show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
    <;> rfl
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 9 (addr (i+1))
    (by decide) (by decide) (immOp .ADD 9 9 1) rfl eval23 (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s3 := s24.setPC (s24.pc + (-84))
  have step24 : Fragment e s24 s3 (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (H24.mem.symm ▸ ha.2.loaded) H24.running H24.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have H3 : Ready e a 3 s3 := H24.jump (-84) (by decide)
  obtain ⟨f,walk,post⟩ := next s3 H3
    (by simp (config := {decide := true}) only [s3,s24,getPc,getNext,getPutSame])
    (by simp (config := {decide := true}) only [s3,s24,s23,getPc,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [s3,s24,s23,s22,getPc,getNext,getPutOther,id])
  exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (walk)))),post⟩

private theorem compareId {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n j k : Nat)
    (lt : i < a.count) (act : active m a i) (hj : j < limit m a i)
    (next : InnerChain e m a i n (j+1) k)
    (s16 : State) (H16 : Ready e a 16 s16) (ix : get s16 9 = addr i)
    (row : get s16 0 = addr (atIndex a i)) (id : get s16 10 = addr (key m a))
    (cur : get s16 12 = addr j) (stop : get s16 13 = addr (limit m a i))
    (req : get s16 14 = addr (atIndex a i+88)) :
    Runs e m a s16 (inner m a i j (k+1) (search m a (i+1) n))
      (readLog e 16 (item a i j) :: quiet e 17 :: quiet e 18 ::
      (if u64At m (item a i j) = key m a then done e a 1 else
        quiet e 19 :: quiet e 20 :: probe e m a i (advance e a (scan e m a (i+1) n)) (j+1) k)) := by
  have scaled : addr j <<< (3 : Nat) = addr (j*8) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul ..).symm
  have loc : get s16 14 + (get s16 12 <<< (3 : Nat)) = addr (item a i j) := by
    rw [req,cur,scaled,← BitVec.ofNat_add,item,Nat.add_right_comm]
  have perm : s16.mem.canRead (get s16 14 + (get s16 12 <<< (3 : Nat))) 8 = true := by
    rw [loc,H16.mem,indexEq]
    exact canRead8_of_canRead1 _ _ (fun p hp =>
      ha.2.readPerm _ (Or.inl (addr_within_sub he.tableFit (fitItem he lt act hj) hp)))
  let s17 := (put s16 11 (addr (u64At m (item a i j)))).advancePC
  have eval16 : e.prog.evalInst indexed s16 = s17 := by
    rw [indexedStep _ _ perm,loc,H16.mem,uintRead e ha]
  have step16 : Fragment e s16 s17 (readLog e 16 (item a i j)) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
      rfl rfl eval16 (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,(indexedAccess s16).trans
        (congrArg (fun p => [DataAccess.mk false p 8]) loc),rfl⟩)
  have H17 : Ready e a 17 s17 := by
    refine ⟨advancePcAt (s := put s16 11 _) H16.pc,H16.running,H16.mem,H16.sp,H16.fp,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s17,getNext,getPutOther,H16.layout]
    · simp (config := {decide := true}) only [s17,getNext,getPutOther,H16.idPtr]
    · simp (config := {decide := true}) only [s17,getNext,getPutOther,H16.out]
    · intro l lo up
      simp only [s17,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),H16.saved l lo up]
  let s18 := (s17.setPState (AddWithCarry64 (addr (u64At m (item a i j))) (~~~(addr (key m a))) true).2).advancePC
  have cmp17 : e.prog.evalInst (regOp .SUBS .xzr (r 11) (r 10)) s17 = s18 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s17, getPc, getPS, getNext, getPutSame, getPutOther, s18, id]
    <;> rfl
  have step17 : Fragment e s17 s18 (quiet e 17) :=
    one (s := s17) (i := ⟨17,by decide⟩) ha.1 (H17.mem.symm ▸ ha.2.loaded) H17.running H17.pc
      rfl rfl cmp17 (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have H18 : Ready e a 18 s18 :=
    H17.flags _
  have step18 : Fragment e s18 (e.prog.evalInst (.bCond .EQ 28) s18) (quiet e 18) :=
    one (s := s18) (i := ⟨18,by decide⟩) ha.1 (H18.mem.symm ▸ ha.2.loaded) H18.running H18.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .EQ 28) s18 =
      if u64At m (item a i j) = key m a then s18.setPC (s18.pc+28) else s18.advancePC := by
    rw [decideEQ e.prog s18 (addr (u64At m (item a i j))) (addr (key m a)) _ rfl]
    have iff : addr (u64At m (item a i j)) = addr (key m a) ↔ u64At m (item a i j) = key m a := by
      rw [← BitVec.toNat_inj,word,key,word]
    simp only [iff]
  rw [br] at step18
  rw [innerMore]
  by_cases hit : u64At m (item a i j) = key m a
  · simp only [ite_eq_left hit] at step18 ⊢
    obtain ⟨f,walk,post⟩ := result1 he ha _ (H18.jump 28 (j := 25) (by decide))
    exact ⟨f,step16 _ _ (step17 _ _ (step18 _ _ (walk))),post⟩

  simp only [ite_eq_right hit] at step18 ⊢
  let s19 := s18.advancePC
  have H19 : Ready e a 19 s19 := H18.follow
  let s20 := (put s19 12 (addr (j+1))).advancePC
  have eval19 : e.prog.evalInst (immOp .ADD 12 12 1) s19 = s20 := by
    rw [incStep]
    simp (config := {decide := true}) only [s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s20, cur, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 12 (addr (j+1))
    (by decide) (by decide) (immOp .ADD 12 12 1) rfl eval19 (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  let s14 := s20.setPC (s20.pc + (-24))
  have step20 : Fragment e s20 s14 (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have H14 : Ready e a 14 s14 := H20.jump (-24) (by decide)
  obtain ⟨f,walk,post⟩ := next s14 H14
    (by simp (config := {decide := true}) only [s20, s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s14, s20, ix])
    (by simp (config := {decide := true}) only [s20, s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s14, s20, row])
    (by simp (config := {decide := true}) only [s20, s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s14, s20, id])
    (by simp (config := {decide := true}) only [s20, s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s14, s20, cur])
    (by simp (config := {decide := true}) only [s20, s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s14, s20, stop])
    (by simp (config := {decide := true}) only [s20, s19, s18, s17, getPc, getPS, getNext, getPutSame, getPutOther, s14, s20, req])
  exact ⟨f,step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk))))),post⟩

private theorem scanList {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat)
    (lt : i < a.count) (act : active m a i) (next : Chain e m a (i+1) n)
    (k j : Nat) (len : k = limit m a i - j) (small : j < 2^64) :
    InnerChain e m a i n j k := by
  induction k generalizing j <;> (
    intro s14 H14 ix row id cur stop req
    let s15 := (s14.setPState (AddWithCarry64 (addr j) (~~~(addr (limit m a i))) true).2).advancePC
    have cmp14 : e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 13)) s14 = s15 := by
      rw [cmpStep]
      simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s15, cur, stop]
      <;> rfl
    have step14 : Fragment e s14 s15 (quiet e 14) :=
      one (s := s14) (i := ⟨14,by decide⟩) ha.1 (H14.mem.symm ▸ ha.2.loaded) H14.running H14.pc
        rfl rfl cmp14 (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
    have H15 : Ready e a 15 s15 :=
      H14.flags _
    have step15 : Fragment e s15 (e.prog.evalInst (.bCond .CS 24) s15) (quiet e 15) :=
      one (s := s15) (i := ⟨15,by decide⟩) ha.1 (H15.mem.symm ▸ ha.2.loaded) H15.running H15.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
    have br : e.prog.evalInst (.bCond .CS 24) s15 =
        if limit m a i ≤ j then s15.setPC (s15.pc+24) else s15.advancePC := by
      rw [decideCS e.prog s15 (addr j) (addr (limit m a i)) _ rfl]

      simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (limitBound _ _ _)]
    rw [br] at step15)
  · rw [ite_eq_left (by omega : limit m a i ≤ j)] at step15
    obtain ⟨f,walk,post⟩ := advanceRow he ha i n next _ (H15.jump 24 (j := 21) (by decide)) ix row id
    exact ⟨f,step14 _ _ (step15 _ _ walk),post⟩
  · rename_i k ih
    have hj : j < limit m a i := by omega
    rw [ite_eq_right (Nat.not_le.mpr hj)] at step15
    obtain ⟨f,walk,post⟩ := compareId he ha i n j k lt act hj
      (ih (j+1) (by omega) (by have := limitBound m a i;omega)) _ H15.follow ix row id cur stop req
    exact ⟨f,step14 _ _ (step15 _ _ walk),post⟩

private theorem beginList {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat)
    (lt : i < a.count) (act : active m a i) (next : Chain e m a (i+1) n)
    (s10 : State) (H10 : Ready e a 10 s10) (ix : get s10 9 = addr i)
    (row : get s10 0 = addr (atIndex a i)) (id : get s10 10 = addr (key m a)) :
    Runs e m a s10 (inner m a i (first m a i) (limit m a i - first m a i) (search m a (i+1) n))
      (readLog e 10 (atIndex a i+40) :: readLog e 11 (atIndex a i+80) :: quiet e 12 :: quiet e 13 ::
        probe e m a i (advance e a (scan e m a (i+1) n)) (first m a i) (limit m a i - first m a i)) := by
  let s11 := (put s10 12 (addr (u64At m (atIndex a i+40)))).advancePC
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 12 0 40 (atIndex a i+40)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+40+8 ≤ a.count*a.stride by have := fitAt he lt;omega) hj))
  let s12 := (put s11 13 (addr (u64At m (atIndex a i+80)))).advancePC
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 13 0 80 (atIndex a i+80)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+80+8 ≤ a.count*a.stride by have := fitAt he lt;omega) hj))
  let s13 := (put s12 13 (addr (limit m a i))).advancePC
  have eval12 : e.prog.evalInst (lsr 13 13 3) s12 = s13 := by
    rw [lsrStep _ _ _ _ _ (by decide)]
    simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s13]
    rw [← limitShift];rfl
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 13 (addr (limit m a i))
    (by decide) (by decide) (lsr 13 13 3) rfl eval12 (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 14 (addr (atIndex a i+88))).advancePC
  have eval13 : e.prog.evalInst (immOp .ADD 14 0 88) s13 = s14 := by
    rw [baseStep]
    simp (config := {decide := true}) only [s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s14, row, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 14 (addr (atIndex a i+88))
    (by decide) (by decide) (immOp .ADD 14 0 88) rfl eval13 (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := scanList he ha i n lt act next _ (first m a i) rfl (SeenSize.u64At_lt _ _)
    s14 H14 (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, ix]) (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, row]) (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, id])
    (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther] <;> rfl) (by simp (config := {decide := true}) only [s14, s13, getPc, getPS, getNext, getPutSame, getPutOther]) (by simp (config := {decide := true}) only [s14, getPc, getPS, getNext, getPutSame, getPutOther])
  exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (walk)))),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s6 : State) (H6 : Ready e a 6 s6) (ix : get s6 9 = addr i)
    (row : get s6 0 = addr (atIndex a i)) (id : get s6 10 = addr (key m a)) :
    let tail := advance e a (scan e m a (i+1) n)
    Runs e m a s6 (search m a i (n+1))
      (readLog e 6 (atIndex a i+32) :: quiet e 7 :: quiet e 8 :: quiet e 9 ::
      (if active m a i then
        readLog e 10 (atIndex a i+40) :: readLog e 11 (atIndex a i+80) :: quiet e 12 :: quiet e 13 ::
        probe e m a i tail (first m a i) (limit m a i - first m a i)
      else tail)) := by
  intro tail
  let s7 := (put s6 11 (addr (u64At m (atIndex a i+32)))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 11 0 32 (atIndex a i+32)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+32+8 ≤ a.count*a.stride by have := fitAt he lt;omega) hj))
  let s8 := (put s7 11 (addr (state m a i) - 3#64)).advancePC
  have eval7 : e.prog.evalInst (immOp .SUB 11 11 3) s7 = s8 := by
    rw [sub3]
    simp (config := {decide := true}) only [s7, getPc, getPS, getNext, getPutSame, getPutOther, s8]
    <;> rfl
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 11 (addr (state m a i) - 3#64)
    (by decide) (by decide) (immOp .SUB 11 11 3) rfl eval7 (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (s8.setPState (AddWithCarry64 (addr (state m a i) - 3#64) (~~~(2#64)) true).2).advancePC
  have cmp8 : e.prog.evalInst (cmp2) s8 = s9 := by
    rw [cmp2Step]
    simp (config := {decide := true}) only [s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, s9]
    <;> rfl
  have step8 : Fragment e s8 s9 (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 (H8.mem.symm ▸ ha.2.loaded) H8.running H8.pc
      rfl rfl cmp8 (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 :=
    H8.flags _
  have step9 : Fragment e s9 (e.prog.evalInst (.bCond .CS 48) s9) (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 (H9.mem.symm ▸ ha.2.loaded) H9.running H9.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .CS 48) s9 =
      if ¬active m a i then s9.setPC (s9.pc+48) else s9.advancePC := by
    rw [decideCS e.prog s9 (addr (state m a i) - 3#64) (2#64) _ rfl]

    simp only [decide_eq_true_eq,← activeCmp,Nat.not_lt]
    <;> rfl
  rw [br] at step9
  have ix9 : get s9 9 = addr i := by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, ix]
  have row9 : get s9 0 = addr (atIndex a i) := by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, row]
  have id9 : get s9 10 = addr (key m a) := by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, id]
  rw [more]
  by_cases act : active m a i
  · rw [ite_eq_right (not_not_intro act)] at step9
    simp only [ite_eq_left act]
    obtain ⟨f,walk,post⟩ := beginList he ha i n lt act next s9.advancePC H9.follow
      (by rw [getNext,ix9]) (by rw [getNext,row9]) (by rw [getNext,id9])
    exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))),post⟩

  simp only [ite_eq_left act] at step9
  simp only [ite_eq_right act]
  obtain ⟨f,walk,post⟩ := advanceRow he ha i n next _ (H9.jump (j := 21) 48 (by decide)) (by rw [getPc,ix9]) (by rw [getPc,row9]) (by rw [getPc,id9])
  exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count) :
    Chain e m a i n := by
  induction n generalizing i <;> (
    intro s3 H3 ix row id
    let s4 := (put s3 11 (addr (u64At m (a.layout+0)))).advancePC
    obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 11 1 0 (a.layout+0)
      (by decide) (by decide) rfl (by rw [H3.layout,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.layoutFit (by decide : 0+8 ≤ 32) hj)))
    let s5 := (s4.setPState (AddWithCarry64 (addr i) (~~~(addr a.count)) true).2).advancePC
    have cmp4 : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 11)) s4 = s5 := by
      rw [cmpStep]
      simp (config := {decide := true}) only [s4, getPc, getPS, getNext, getPutSame, getPutOther, s5, ix, Nat.add_zero, he.countEq]
      <;> rfl
    have step4 : Fragment e s4 s5 (quiet e 4) :=
      one (s := s4) (i := ⟨4,by decide⟩) ha.1 (H4.mem.symm ▸ ha.2.loaded) H4.running H4.pc
        rfl rfl cmp4 (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
    have H5 : Ready e a 5 s5 :=
      H4.flags _
    have step5 : Fragment e s5 (e.prog.evalInst (.bCond .CS 88) s5) (quiet e 5) :=
      one (s := s5) (i := ⟨5,by decide⟩) ha.1 (H5.mem.symm ▸ ha.2.loaded) H5.running H5.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
    have br : e.prog.evalInst (.bCond .CS 88) s5 =
        if a.count ≤ i then s5.setPC (s5.pc+88) else s5.advancePC := by
      rw [decideCS e.prog s5 (addr i) (addr a.count) _ rfl]

      have bound := countBound he
      simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    rw [br] at step5
    have ix5 : get s5 9 = addr i := by simp (config := {decide := true}) only [s5, s4, getPc, getPS, getNext, getPutSame, getPutOther, ix]
    have row5 : get s5 0 = addr (atIndex a i) := by simp (config := {decide := true}) only [s5, s4, getPc, getPS, getNext, getPutSame, getPutOther, row]
    have id5 : get s5 10 = addr (key m a) := by simp (config := {decide := true}) only [s5, s4, getPc, getPS, getNext, getPutSame, getPutOther, id])
  · rw [ite_eq_left (by omega : a.count ≤ i)] at step5
    obtain ⟨f,walk,post⟩ := result0 he ha _ (H5.jump (j := 27) 88 (by decide))
    exact ⟨f,step3 _ _ (step4 _ _ (step5 _ _ walk)),post⟩
  · rename_i n ih
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at step5
    obtain ⟨f,walk,post⟩ := inspect he ha i n (by omega) (ih (i+1) (by omega)) _ H5.follow ix5 row5 id5
    exact ⟨f,step3 _ _ (step4 _ _ (step5 _ _ walk)),post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  have H0 : Ready e a 0 e.state := by
    exact ⟨by simpa [pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 1 (by simp [argsList]),ha.2.argRegs 2 (by simp [argsList]),
      ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s0 := e.state
  let s1 := (put s0 9 (0)).advancePC
  have eval0 : e.prog.evalInst (movZ 9 0) s0 = s1 := by
    exact movZStep _ _ 9 0
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 9 (0)
    (by decide) (by decide) (movZ 9 0) rfl eval0 (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  let s2 := (put s1 10 (addr (u64At m (a.key+0)))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 10 2 0 (a.key+0)
    (by decide) (by decide) rfl (by rw [H1.idPtr,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.keyFit (by decide : 0+8 ≤ 8) hj)))
  have step2 : Fragment e s2 (e.prog.evalInst (.cbz .W64 false (r 10) 100) s2) (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 (H2.mem.symm ▸ ha.2.loaded) H2.running H2.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have id : get s2 10 = addr (key m a) := by
    simp (config := {decide := true}) only [s2,getNext,getPutSame]
    <;> rfl
  have br : e.prog.evalInst (.cbz .W64 false (r 10) 100) s2 =
      if key m a = 0 then s2.setPC (s2.pc + 100) else s2.advancePC := by
    have iff : addr (key m a) = 0 ↔ key m a = 0 := by
      rw [← BitVec.toNat_inj,key,word]
      rfl
    simp only [checkZero,id,iff]
  rw [br] at step2
  rw [ref_eq,footprint]
  by_cases zero : key m a = 0
  · simp only [ite_eq_left zero] at step2 ⊢
    obtain ⟨f,walk,post⟩ := result0 he ha _ (H2.jump (j := 27) 100 (by decide))
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ walk)),post⟩
  simp only [ite_eq_right zero] at step2 ⊢
  have ix : get s2 9 = addr 0 := by
    simp (config := {decide := true}) only [s2,s1,getNext,getPutSame,getPutOther] <;> rfl
  have row : get s2 0 = addr (atIndex a 0) := by
    simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,atIndex,Nat.zero_mul,Nat.add_zero]
    exact ha.2.argRegs 0 (by simp [argsList])
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) _ H2.follow ix row id
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (walk))),post⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.layout+d),8⟩) ∨
      ∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.key+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.layout+d),8⟩) ∨
      ∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.key+d),8⟩) :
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


private theorem Safe.layout {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 32) :
    Safe e a (readLog e i (a.layout+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.key {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.key+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {i n : Nat}
    (h : Safe e a l i) (le : i ≤ n) : Safe e a l n :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 30).skip 29
  exact tail.add 28 [⟨true,addr a.out,8⟩] (by simp)


private theorem safeMiss (e : Env) (a : Args) : Safe e a (done e a 0) 4 :=
  (safeFinish e a).skip 27

private theorem safeHit (e : Env) (a : Args) : Safe e a (done e a 1) 5 :=
  ((safeFinish e a).skip 26).skip 25


private theorem safeProbe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (i : Nat) (lt : i < a.count) (act : active m a i)
    (tail : List Event) (fuel : Nat) (ht : Safe e a tail fuel) (room : 6 ≤ fuel)
    (k j : Nat) (len : k = limit m a i - j) :
    Safe e a (probe e m a i tail j k) (fuel+2+7*k) := by
  induction k generalizing j with
  | zero =>
    rw [probe]
    exact (ht.skip 15).skip 14
  | succ k ih =>
    have hj : j < limit m a i := by omega
    have fit := fitItem he lt act hj
    rw [probe,indexEq]
    split
    · have last := ((safeHit e a).skip 18).skip 17
      exact (((last.row 16 _ fit).skip 15).skip 14).raise (by omega)
    · have last := ((((ih (j+1) (by omega)).skip 20).skip 19).skip 18).skip 17
      exact (((last.row 16 _ fit).skip 15).skip 14).raise (by omega)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (n i : Nat) (total : i+n = a.count) :
    Safe e a (scan e m a i n) ((20+7*a.stride)*n+7) := by
  induction n generalizing i with
  | zero =>
    rw [scan]
    exact (((safeMiss e a).skip 5).skip 4).layout 3 0 (by decide)
  | succ n ih =>
    have lt : i < a.count := by omega
    have fit := fitAt he lt
    have tail : Safe e a (advance e a (scan e m a (i+1) n)) ((20+7*a.stride)*n+7+4) :=
      ((((ih (i+1) (by omega)).skip 24).skip 23).skip 22).layout 21 24 (by decide)
    have cons {l : List Event} {b : Nat} (h : Safe e a l b) :=
      ((((((h.skip 9).skip 8).skip 7).row 6 (i*a.stride+32) (by omega)).skip 5).skip 4).layout 3 0 (by decide)
    rw [scan,Nat.mul_succ]
    by_cases act : active m a i
    · have size := he.listFit i lt act
      have p := safeProbe e m a he i lt act _ _ tail (by omega) _ (first m a i) rfl
      have t := cons ((((p.skip 13).skip 12).row 11 (i*a.stride+80) (by omega)).row 10 (i*a.stride+40) (by omega))
      simp only [ite_eq_left act,atIndex,Nat.add_assoc] at t ⊢
      exact t.raise (by unfold limit;omega)
    · simp only [ite_eq_right act,atIndex,Nat.add_assoc]
      exact (cons tail).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  rw [footprint]
  split
  · exact ((((safeMiss e a).skip 2).key 1 0 (by decide)).skip 0).raise (by unfold stepBound;omega)
  · exact (((safe e m a he a.count 0 (Nat.zero_add _)).skip 2).key 1 0 (by decide)).skip 0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.layoutFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (addr_within_sub he.keyFit hd (List.mem_range.mp hj)))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame,_⟩ := runOK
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


theorem sameLogAt {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (baseEq : e₁.base = e₂.base) (spEq : e₁.state.sp = e₂.state.sp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have ag : Agreement m₁ m₂ a := agree he hm
  have innerEq (i : Nat) (lt : i < a.count) (act : active m₁ a i) (xs ys : List Event)
      (same : xs = ys) (k j : Nat) (len : k = limit m₁ a i - j) :
      probe e₁ m₁ a i xs j k = probe e₂ m₂ a i ys j k := by
    induction k generalizing j with
    | zero => simp only [probe,same,quiet,readLog,finishLog,done,advance,pcAt,baseEq,spEq]
    | succ k ih =>
      have hit := ag.same i lt act j (by omega)
      have next := ih (j+1) (by omega)
      simp only [probe,hit,ag.id,next,quiet,readLog,finishLog,done,advance,pcAt,baseEq,spEq]
  have aux (n i : Nat) (total : i+n = a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,quiet,readLog,finishLog,done,advance,pcAt,baseEq,spEq]
    | succ n ih =>
      have lt : i < a.count := by omega
      have tl : advance e₁ a (scan e₁ m₁ a (i+1) n) =
          advance e₂ a (scan e₂ m₂ a (i+1) n) := by
        simp only [ih (i+1) (by omega),quiet,readLog,finishLog,done,advance,pcAt,baseEq,spEq]
      by_cases act : active m₁ a i
      · have head := innerEq i lt act _ _ tl _ (first m₁ a i) rfl
        simp only [scan,ite_eq_left act,ite_eq_left ((ag.serving i lt).mp act),
          ← ag.start i lt,← ag.stop i lt,head,quiet,readLog,finishLog,done,pcAt,baseEq,spEq]
      · have no := mt (ag.serving i lt).mpr act
        simp only [scan,ite_eq_right act,ite_eq_right no,tl,quiet,readLog,finishLog,done,pcAt,baseEq,spEq]
  simp only [footprint,ag.id,aux a.count 0 (Nat.zero_add _),quiet,readLog,finishLog,done,advance,pcAt,baseEq,spEq]


theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a :=
  sameLogAt he hp.1 hp.2.2.2.2.2.1 hm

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

abbrev ControlTrace := Lantern.Reference.NodeServing.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2020000, 0x2010000, 0x2100000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 124 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.layout)).write 2 (addr sampleArgs.key)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 124
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 124 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 124),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 124 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (intro i hi; change i < 0 at hi;omega) | (intro hp;change 0 < 0 at hp;omega) | skip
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 32) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeServing
