import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeNextPeer
import LanternModels.ARM64.lantern_node_next_peerImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeNextPeer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeNextPeer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 25*a.count+11

abbrev words := lantern_node_next_peer.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev absent : Instr := .moveWide .W64 .MOVN (r 10) 0 0
private def publish : Instr := .str .X64 (r 10) (.Offset (r 2) 0)

private abbrev divide : Instr := .dataProc2 .W64 .UDIV (r 11) (r 10) (r 9)
private abbrev remIndex : Instr := .dataProc3 .W64 .MSUB (r 10) (r 11) (r 9) (r 10)
private abbrev copyCount : Instr := .logicalShift .W64 .ORR (r 11) .xzr (r 9) .LSL 0
private abbrev rowAddr : Instr := .dataProc3 .W64 .MADD (r 13) (r 10) (r 12) (r 0)
private abbrev masked : Instr := .logicalShift .W64 .AND (r 14) (r 14) (r 15) .LSL 0

def instrs : Array Instr :=
  #[field 9 1 0, .cbz .W64 false (r 9) 124, field 10 1 8,
    divide, remIndex, copyCount,
    movZ 12 240, rowAddr, field 14 13 16,
    field 15 1 16, masked, regOp .SUBS .xzr (r 14) (r 15),
    .bCond .NE 52, field 14 13 24, field 15 1 24,
    regOp .SUBS .xzr (r 14) (r 15), .bCond .NE 36, field 14 13 104,
    field 15 1 32, regOp .SUBS .xzr (r 14) (r 15), .bCond .CC 20,
    field 14 13 112, field 15 1 40, regOp .SUBS .xzr (r 14) (r 15),
    .bCond .LS 36, immOp .SUB 11 11 1, .cbz .W64 false (r 11) 24,
    immOp .ADD 10 10 1, regOp .SUBS .xzr (r 10) (r 9), .bCond .CC (-88),
    movZ 10 0, .b (-96), absent,
    publish, movZ 0 0, retInst]

theorem decoded (i : Fin 36) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 144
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 36} (pc : s.pc = pcAt e i.val) :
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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 10))).advancePC := by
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
  have hsize : e.prog.code.length = 144 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 144 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 36}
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
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 33,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 34, quiet e 35]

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
    p.evalInst (immOp .ADD 10 10 1) s = (put s 10 (get s 10 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 33 b)
    (n : Nat) (bound : n < 2^64) (index : get b 10 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 34 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 35 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨35,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 35 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 33,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨33,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 34) :=
    one (s := c) (i := ⟨34,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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
    (dst base off p : Nat) (small : dst = 9 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15)
    (hi : i < 36) (op : instrs[i]! = field dst base (addr off))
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
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst = 10 ∨ dst = 9 ∨ dst = 13 ∨ dst = 11 ∨ dst = 12 ∨ dst = 14)
    (hi : i < 36) (op : Instr) (hw : instrs[i]! = op)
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
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 32 s) :
    Runs e m a s missing (quiet e 32 :: finishLog e a) := by
  let b := (put s 10 (addr missing)).advancePC
  have op : e.prog.evalInst absent s = b := by rfl
  have first : Fragment e s b (quiet e 32) :=
    one (i := ⟨32,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl op
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 33 b := by
    refine ⟨advancePcAt (s := put s 10 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := finish he ha b B missing (by decide)
    (by simp only [b,getNext,getPutSame _ 10 _ (by decide)])
  exact ⟨f,first _ _ walk,post⟩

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

private theorem bv64_msub_udiv_eq_umod (x y : BitVec 64) (hy : y ≠ 0#64) :
    x - (x / y) * y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hy_lt : y.toNat < 2 ^ 64 := y.isLt
  have hy_pos : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h0 | hp
    · exfalso; apply hy; exact BitVec.eq_of_toNat_eq h0
    · exact hp
  have hdm : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by
    have := Nat.div_add_mod x.toNat y.toNat
    rw [Nat.mul_comm] at this
    exact this
  have hmul_le : x.toNat / y.toNat * y.toNat ≤ x.toNat := by omega
  have hmul_lt : x.toNat / y.toNat * y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le hx_lt
  have hprod : ((x / y) * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt hmul_lt]
  have hmod_lt : x.toNat % y.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hy_pos) (Nat.le_of_lt hy_lt)
  rw [BitVec.toNat_sub, hprod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
  omega


private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  change (!(ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2)) = _
  simp [condEQ]

private theorem remIndexStep (p : Program) (s : State) :
    p.evalInst remIndex s = (put s 10 (get s 10 - get s 11 * get s 9)).advancePC := by rfl
private theorem rowAddrStep (p : Program) (s : State) :
    p.evalInst rowAddr s = (put s 13 (get s 0 + get s 10 * get s 12)).advancePC := by rfl
private theorem maskedStep (p : Program) (s : State) :
    p.evalInst masked s = (put s 14 (get s 14 &&& get s 15)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,State.readReg64,State.writeReg,State.readReg]
  <;> rfl
private theorem copyCountStep (p : Program) (s : State) :
    p.evalInst copyCount s = (put s 11 (get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,State.readReg64,State.writeReg,State.readReg]
  <;> rfl
private theorem subtractStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1#64)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1#64) true).1).advancePC = _
  rw [subResult]


def scanAdvance (e : Env) (a : Args) (i n : Nat) (tail : List Event) :=
  quiet e 25 :: quiet e 26 :: (if n = 0 then quiet e 32 :: finishLog e a else
    quiet e 27 :: quiet e 28 :: quiet e 29 ::
      (if i+1 < a.count then tail else quiet e 30 :: quiet e 31 :: tail))

def scanTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 21 (atIndex a i+112) :: readLog e 22 (a.query+40) :: quiet e 23 ::
      quiet e 24 :: (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then finishLog e a else tail)

def scanTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 17 (atIndex a i+104) :: readLog e 18 (a.query+32) :: quiet e 19 ::
      quiet e 20 :: (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) then scanTest3 e m a i tail else tail)

def scanTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 13 (atIndex a i+24) :: readLog e 14 (a.query+24) :: quiet e 15 ::
      quiet e 16 :: (if u64At m (atIndex a i+24) = u64At m (a.query+24) then scanTest2 e m a i tail else tail)

def scanTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 7 :: readLog e 8 (atIndex a i+16) :: readLog e 9 (a.query+16) ::
      quiet e 10 :: quiet e 11 :: quiet e 12 ::
      (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) then scanTest1 e m a i tail else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 32 :: finishLog e a
  | i, n+1 => scanTest0 e m a i (scanAdvance e a i n (scan e m a ((i+1)%a.count) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+0) :: quiet e 1 :: (if a.count = 0 then quiet e 32 :: finishLog e a else
    readLog e 2 (a.query+8) :: quiet e 3 :: quiet e 4 ::
      quiet e 5 :: quiet e 6 :: scan e m a (start m a) a.count)


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ s, Ready e a 7 s → get s 0 = addr a.table → get s 9 = addr a.count →
    get s 10 = addr i → get s 11 = addr (n+1) → get s 12 = 240 →
    Runs e m a s (search m a i (n+1)) (scan e m a i (n+1))

private theorem divideStep (p : Program) (s : State) :
    p.evalInst divide s = (put s 11 (if get s 9 == 0#64 then 0#64 else get s 10 / get s 9)).advancePC := by
  rfl

private theorem inspect3 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count)
    (reject : ∀ t, Ready e a 25 t → get t 0 = addr a.table → get t 9 = addr a.count →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = 240 → Runs e m a t v tail)
    (s21 : State) (H21 : Ready e a 21 s21)
    (base : get s21 0 = addr a.table)
    (cnt : get s21 9 = addr a.count)
    (ix : get s21 10 = addr i)
    (left : get s21 11 = addr (n+1))
    (stride : get s21 12 = 240)
    (row : get s21 13 = addr (atIndex a i)) :
    Runs e m a s21 (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) (scanTest3 e m a i tail) := by
  let s22 := (put s21 14 (addr (u64At m (atIndex a i+112)))).advancePC
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 14 13 112 (atIndex a i+112)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*240+112+8 ≤ a.count*240 by have := fitAt lt;omega) hj))
  let s23 := (put s22 15 (addr (u64At m (a.query+40)))).advancePC
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 15 1 40 (a.query+40)
    (by decide) (by decide) rfl (by rw [H22.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 40+8 ≤ 48) hj))
  let s24 := (s23.setPState (AddWithCarry64 (addr (u64At m (atIndex a i+112))) (~~~(addr (u64At m (a.query+40)))) true).2).advancePC
  have cmp23 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s23 = s24 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, s24]
    <;> rfl
  have step23 : Fragment e s23 s24 (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 (H23.mem.symm ▸ ha.2.loaded) H23.running H23.pc
      rfl rfl cmp23 (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have H24 : Ready e a 24 s24 :=
    H23.flags _
  have step24 : Fragment e s24 (e.prog.evalInst (.bCond .LS 36) s24) (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (H24.mem.symm ▸ ha.2.loaded) H24.running H24.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have br24 : e.prog.evalInst (.bCond .LS 36) s24 =
      if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then s24.setPC (s24.pc+36) else s24.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (u64At m (atIndex a i+112))) (~~~(addr (u64At m (a.query+40)))) true).2 then s24.setPC (s24.pc+36) else s24.advancePC) = _
    rw [condLS]
    simp only [decide_eq_true_eq,word]
  rw [br24] at step24
  unfold scanTest3
  by_cases ok : u64At m (atIndex a i+112) ≤ u64At m (a.query+40)
  · rw [ite_eq_left ok] at step24
    simp only [ok,true_and, ite_true]
    let s25 := s24.setPC (s24.pc+36)
    have H25 : Ready e a 33 s25 := H24.jump 36 (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha _ H25 i (Nat.lt_trans lt (countBound he))
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ix])
    exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (walk)))),post⟩

  · rw [ite_eq_right ok] at step24
    simp only [ok,false_and, ite_false]
    let s25 := s24.advancePC
    have H25 : Ready e a 25 s25 := H24.follow
    obtain ⟨f,walk,post⟩ := reject _ H25
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
    exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (walk)))),post⟩

private theorem inspect2 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count)
    (reject : ∀ t, Ready e a 25 t → get t 0 = addr a.table → get t 9 = addr a.count →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = 240 → Runs e m a t v tail)
    (s17 : State) (H17 : Ready e a 17 s17)
    (base : get s17 0 = addr a.table)
    (cnt : get s17 9 = addr a.count)
    (ix : get s17 10 = addr i)
    (left : get s17 11 = addr (n+1))
    (stride : get s17 12 = 240)
    (row : get s17 13 = addr (atIndex a i)) :
    Runs e m a s17 (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) (scanTest2 e m a i tail) := by
  let s18 := (put s17 14 (addr (u64At m (atIndex a i+104)))).advancePC
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 14 13 104 (atIndex a i+104)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*240+104+8 ≤ a.count*240 by have := fitAt lt;omega) hj))
  let s19 := (put s18 15 (addr (u64At m (a.query+32)))).advancePC
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 15 1 32 (a.query+32)
    (by decide) (by decide) rfl (by rw [H18.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 32+8 ≤ 48) hj))
  let s20 := (s19.setPState (AddWithCarry64 (addr (u64At m (atIndex a i+104))) (~~~(addr (u64At m (a.query+32)))) true).2).advancePC
  have cmp19 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s19 = s20 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s20]
    <;> rfl
  have step19 : Fragment e s19 s20 (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 (H19.mem.symm ▸ ha.2.loaded) H19.running H19.pc
      rfl rfl cmp19 (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have H20 : Ready e a 20 s20 :=
    H19.flags _
  have step20 : Fragment e s20 (e.prog.evalInst (.bCond .CC 20) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.bCond .CC 20) s20 =
      if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) then s20.advancePC else s20.setPC (s20.pc+20) := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (u64At m (atIndex a i+104))) (~~~(addr (u64At m (a.query+32)))) true).2 then s20.setPC (s20.pc+20) else s20.advancePC) = _
    rw [condCC]
    simp only [decide_eq_true_eq, BitVec.lt_def,word,← Nat.not_le,ite_not]
  rw [br20] at step20
  unfold scanTest2
  by_cases ok : u64At m (a.query+32) ≤ u64At m (atIndex a i+104)
  · rw [ite_eq_left ok] at step20
    simp only [ok,true_and, ite_true]
    let s21 := s20.advancePC
    have H21 : Ready e a 21 s21 := H20.follow
    obtain ⟨f,walk,post⟩ := inspect3 he ha i n v tail lt reject _ H21
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
    exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))),post⟩

  · rw [ite_eq_right ok] at step20
    simp only [ok,false_and, ite_false]
    let s21 := s20.setPC (s20.pc+20)
    have H21 : Ready e a 25 s21 := H20.jump 20 (by decide)
    obtain ⟨f,walk,post⟩ := reject _ H21
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
    exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))),post⟩

private theorem inspect1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count)
    (reject : ∀ t, Ready e a 25 t → get t 0 = addr a.table → get t 9 = addr a.count →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = 240 → Runs e m a t v tail)
    (s13 : State) (H13 : Ready e a 13 s13)
    (base : get s13 0 = addr a.table)
    (cnt : get s13 9 = addr a.count)
    (ix : get s13 10 = addr i)
    (left : get s13 11 = addr (n+1))
    (stride : get s13 12 = 240)
    (row : get s13 13 = addr (atIndex a i)) :
    Runs e m a s13 (if u64At m (atIndex a i+24) = u64At m (a.query+24) ∧ u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) (scanTest1 e m a i tail) := by
  let s14 := (put s13 14 (addr (u64At m (atIndex a i+24)))).advancePC
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 14 13 24 (atIndex a i+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*240+24+8 ≤ a.count*240 by have := fitAt lt;omega) hj))
  let s15 := (put s14 15 (addr (u64At m (a.query+24)))).advancePC
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 15 1 24 (a.query+24)
    (by decide) (by decide) rfl (by rw [H14.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 24+8 ≤ 48) hj))
  let s16 := (s15.setPState (AddWithCarry64 (addr (u64At m (atIndex a i+24))) (~~~(addr (u64At m (a.query+24)))) true).2).advancePC
  have cmp15 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s15 = s16 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, s16]
    <;> rfl
  have step15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 (H15.mem.symm ▸ ha.2.loaded) H15.running H15.pc
      rfl rfl cmp15 (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have H16 : Ready e a 16 s16 :=
    H15.flags _
  have step16 : Fragment e s16 (e.prog.evalInst (.bCond .NE 36) s16) (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have br16 : e.prog.evalInst (.bCond .NE 36) s16 =
      if u64At m (atIndex a i+24) = u64At m (a.query+24) then s16.advancePC else s16.setPC (s16.pc+36) := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (u64At m (atIndex a i+24))) (~~~(addr (u64At m (a.query+24)))) true).2 then s16.setPC (s16.pc+36) else s16.advancePC) = _
    rw [condNE]
    simp only [decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj,word,ite_not]
  rw [br16] at step16
  unfold scanTest1
  by_cases ok : u64At m (atIndex a i+24) = u64At m (a.query+24)
  · rw [ite_eq_left ok] at step16
    simp only [ok,true_and, ite_true]
    let s17 := s16.advancePC
    have H17 : Ready e a 17 s17 := H16.follow
    obtain ⟨f,walk,post⟩ := inspect2 he ha i n v tail lt reject _ H17
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
    exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (walk)))),post⟩

  · rw [ite_eq_right ok] at step16
    simp only [ok,false_and, ite_false]
    let s17 := s16.setPC (s16.pc+36)
    have H17 : Ready e a 25 s17 := H16.jump 36 (by decide)
    obtain ⟨f,walk,post⟩ := reject _ H17
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
    exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (walk)))),post⟩

private theorem inspect0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count)
    (reject : ∀ t, Ready e a 25 t → get t 0 = addr a.table → get t 9 = addr a.count →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = 240 → Runs e m a t v tail)
    (s7 : State) (H7 : Ready e a 7 s7)
    (base : get s7 0 = addr a.table)
    (cnt : get s7 9 = addr a.count)
    (ix : get s7 10 = addr i)
    (left : get s7 11 = addr (n+1))
    (stride : get s7 12 = 240) :
    Runs e m a s7 (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) ∧ u64At m (atIndex a i+24) = u64At m (a.query+24) ∧ u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) (scanTest0 e m a i tail) := by
  let s8 := (put s7 13 (addr (atIndex a i))).advancePC
  have eval7 : e.prog.evalInst (rowAddr) s7 = s8 := by
    rw [rowAddrStep]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s8, base, ix, stride, atIndex, BitVec.ofNat_add, BitVec.ofNat_mul]
    <;> rfl
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 13 (addr (atIndex a i))
    (by decide) (by decide) (rowAddr) rfl eval7 (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  have row : get s8 13 = addr (atIndex a i) := by simp (config := {decide := true}) only [s8, getPc, getPS, getNext, getPutSame, getPutOther]
  let s9 := (put s8 14 (addr (u64At m (atIndex a i+16)))).advancePC
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 14 13 16 (atIndex a i+16)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*240+16+8 ≤ a.count*240 by have := fitAt lt;omega) hj))
  let s10 := (put s9 15 (addr (u64At m (a.query+16)))).advancePC
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 15 1 16 (a.query+16)
    (by decide) (by decide) rfl (by rw [H9.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 16+8 ≤ 48) hj))
  let s11 := (put s10 14 (addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16)))).advancePC
  have eval10 : e.prog.evalInst (masked) s10 = s11 := by
    rw [maskedStep]
    simp (config := {decide := true}) only [s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, s11]
    <;> rfl
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 14 (addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16)))
    (by decide) (by decide) (masked) rfl eval10 (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (s11.setPState (AddWithCarry64 (addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16))) (~~~(addr (u64At m (a.query+16)))) true).2).advancePC
  have cmp11 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s11 = s12 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, s12]
    <;> rfl
  have step11 : Fragment e s11 s12 (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 (H11.mem.symm ▸ ha.2.loaded) H11.running H11.pc
      rfl rfl cmp11 (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have H12 : Ready e a 12 s12 :=
    H11.flags _
  have step12 : Fragment e s12 (e.prog.evalInst (.bCond .NE 52) s12) (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 (H12.mem.symm ▸ ha.2.loaded) H12.running H12.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have br12 : e.prog.evalInst (.bCond .NE 52) s12 =
      if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) then s12.advancePC else s12.setPC (s12.pc+52) := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16))) (~~~(addr (u64At m (a.query+16)))) true).2 then s12.setPC (s12.pc+52) else s12.advancePC) = _
    rw [condNE]
    simp only [decide_eq_true_eq, ne_eq, mask,ite_not]
  rw [br12] at step12
  unfold scanTest0
  by_cases ok : (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)
  · rw [ite_eq_left ok] at step12
    simp only [ok,true_and, ite_true]
    let s13 := s12.advancePC
    have H13 : Ready e a 13 s13 := H12.follow
    obtain ⟨f,walk,post⟩ := inspect1 he ha i n v tail lt reject _ H13
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
    exact ⟨f,step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (walk)))))),post⟩

  · rw [ite_eq_right ok] at step12
    simp only [ok,false_and, ite_false]
    let s13 := s12.setPC (s12.pc+52)
    have H13 : Ready e a 25 s13 := H12.jump 52 (by decide)
    obtain ⟨f,walk,post⟩ := reject _ H13
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
    exact ⟨f,step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (walk)))))),post⟩

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat)
    (lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j)
    (s25 : State) (H25 : Ready e a 25 s25)
    (base : get s25 0 = addr a.table)
    (cnt : get s25 9 = addr a.count)
    (ix : get s25 10 = addr i)
    (left : get s25 11 = addr (n+1))
    (stride : get s25 12 = 240) :
    Runs e m a s25 (search m a ((i+1)%a.count) n)
      (scanAdvance e a i n (scan e m a ((i+1)%a.count) n)) := by
  have cap := countBound he
  have small : (addr n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have zero : addr n = 0#64 ↔ n = 0 := by rw [← BitVec.toNat_inj,small]; rfl
  let s26 := (put s25 11 (addr n)).advancePC
  have eval25 : e.prog.evalInst (immOp .SUB 11 11 1) s25 = s26 := by
    rw [subtractStep]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s26, left, BitVec.ofNat_add]
    <;> rw [show addr n + addr 1 - 1#64 = addr n by change addr n + 1#64 - 1#64 = addr n;bv_omega]
    <;> rfl
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 11 (addr n)
    (by decide) (by decide) (immOp .SUB 11 11 1) rfl eval25 (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  have step26 : Fragment e s26 (e.prog.evalInst (.cbz .W64 false (r 11) 24) s26) (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 (H26.mem.symm ▸ ha.2.loaded) H26.running H26.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.cbz .W64 false (r 11) 24) s26 =
      if n = 0 then s26.setPC (s26.pc+24) else s26.advancePC := by
    change (if (get s26 11 == 0#64) then _ else _) = _
    have dec : get s26 11 = addr n := by simp (config := {decide := true}) only [s26, getPc, getPS, getNext, getPutSame, getPutOther]
    simp only [dec,beq_iff_eq,zero]
  rw [branch] at step26
  unfold scanAdvance
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at step26 ⊢
    rw [hn,empty]
    obtain ⟨f,walk,post⟩ := miss he ha _ (H26.jump 24 (j := 32) (by decide))
    exact ⟨f,step25 _ _ (step26 _ _ walk),post⟩
  rw [ite_eq_right hn] at step26 ⊢
  let s27 := s26.advancePC
  have H27 : Ready e a 27 s27 := H26.follow
  have recCall : ∀ t, Ready e a 7 t → get t 0 = addr a.table → get t 9 = addr a.count →
      get t 10 = addr ((i+1)%a.count) → get t 11 = addr n → get t 12 = 240 →
      Runs e m a t (search m a ((i+1)%a.count) n) (scan e m a ((i+1)%a.count) n) := by
    cases n with
    | zero => contradiction
    | succ k => exact next k rfl
  let s28 := (put s27 10 (addr (i+1))).advancePC
  have eval27 : e.prog.evalInst (immOp .ADD 10 10 1) s27 = s28 := by
    rw [bump]
    simp (config := {decide := true}) only [s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, s28, ix, BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 10 (addr (i+1))
    (by decide) (by decide) (immOp .ADD 10 10 1) rfl eval27 (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (s28.setPState (AddWithCarry64 (addr (i+1)) (~~~(addr a.count)) true).2).advancePC
  have cmp28 : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 9)) s28 = s29 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, s29, cnt]
    <;> rfl
  have step28 : Fragment e s28 s29 (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 (H28.mem.symm ▸ ha.2.loaded) H28.running H28.pc
      rfl rfl cmp28 (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have H29 : Ready e a 29 s29 :=
    H28.flags _
  have step29 : Fragment e s29 (e.prog.evalInst (.bCond .CC (-88)) s29) (quiet e 29) :=
    one (s := s29) (i := ⟨29,by decide⟩) ha.1 (H29.mem.symm ▸ ha.2.loaded) H29.running H29.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have br29 : e.prog.evalInst (.bCond .CC (-88)) s29 =
      if i+1 < a.count then s29.setPC (s29.pc+(-88)) else s29.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (i+1)) (~~~(addr a.count)) true).2 then s29.setPC (s29.pc+(-88)) else s29.advancePC) = _
    rw [condCC]
    simp only [decide_eq_true_eq,BitVec.lt_def,show (addr (i+1)).toNat = i+1 from Nat.mod_eq_of_lt (by omega),
      show (addr a.count).toNat = a.count from Nat.mod_eq_of_lt cap]
  rw [br29] at step29
  by_cases yes : i+1 < a.count
  · rw [ite_eq_left yes] at step29 ⊢
    let s30 := s29.setPC (s29.pc+(-88))
    have H30 : Ready e a 7 s30 := H29.jump (-88) (by decide)
    obtain ⟨f,walk,post⟩ := recCall _ H30
      (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
      (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, Nat.mod_eq_of_lt yes] <;> rfl)
      (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
    exact ⟨f,step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (walk))))),post⟩

  rw [ite_eq_right yes] at step29 ⊢
  let s30 := s29.advancePC
  have H30 : Ready e a 30 s30 := H29.follow
  have wrap : (i+1)%a.count = 0 := by rw [show i+1 = a.count by omega,Nat.mod_self]
  let s31 := (put s30 10 (0)).advancePC
  have eval30 : e.prog.evalInst (movZ 10 0) s30 = s31 := by
    exact movZStep _ _ 10 0
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 10 (0)
    (by decide) (by decide) (movZ 10 0) rfl eval30 (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  let s7 := s31.setPC (s31.pc + (-96))
  have step31 : Fragment e s31 s7 (quiet e 31) :=
    one (s := s31) (i := ⟨31,by decide⟩) ha.1 (H31.mem.symm ▸ ha.2.loaded) H31.running H31.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  have H7 : Ready e a 7 s7 := H31.jump (-96) (by decide)
  obtain ⟨f,walk,post⟩ := recCall _ H7
      (by simp (config := {decide := true}) only [s7, s31, s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, base] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s31, s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s31, s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, wrap] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s31, s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s31, s30, s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, stride] <;> rfl)
  exact ⟨f,step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk))))))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (lt : i < a.count)
    (bound : n+1 ≤ a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s hs hb hc hi hl hr
    rw [more,scan]
    exact inspect0 he ha i 0 _ _ lt (advance he ha i 0 lt bound (by intro j h;omega)) s hs hb hc hi hl hr
  | succ k ih =>
    intro s hs hb hc hi hl hr
    rw [more,scan]
    refine inspect0 he ha i (k+1) _ _ lt ?_ s hs hb hc hi hl hr
    apply advance he ha i _ lt bound
    intro j hj
    cases hj
    exact ih _ (Nat.mod_lt _ (by omega)) (by omega)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 1 (by simp [argsList]),ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
  have small : (addr a.count).toNat = a.count := Nat.mod_eq_of_lt (countBound he)
  have zero : addr a.count = 0#64 ↔ a.count = 0 := by rw [← BitVec.toNat_inj,small]; rfl
  let s1 := (put s0 9 (addr (u64At m (a.query+0)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 1 0 (a.query+0)
    (by decide) (by decide) rfl (by rw [H0.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 48) hj))
  have step1 : Fragment e s1 (e.prog.evalInst (.cbz .W64 false (r 9) 124) s1) (quiet e 1) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 (H1.mem.symm ▸ ha.2.loaded) H1.running H1.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have cnt : get s1 9 = addr a.count := by simp (config := {decide := true}) only [s1, getPc, getPS, getNext, getPutSame, getPutOther, Nat.add_zero, he.countEq]
  have branch : e.prog.evalInst (.cbz .W64 false (r 9) 124) s1 =
      if a.count = 0 then s1.setPC (s1.pc+124) else s1.advancePC := by
    change (if (get s1 9 == 0#64) then _ else _) = _
    simp only [cnt,beq_iff_eq,zero]
  rw [branch] at step1
  rw [ref_eq,footprint]
  by_cases hn : a.count = 0
  · rw [ite_eq_left hn] at step1 ⊢
    rw [hn,empty]
    obtain ⟨f,walk,post⟩ := miss he ha _ (H1.jump 124 (j := 32) (by decide))
    exact ⟨f,step0 _ _ (step1 _ _ walk),post⟩
  rw [ite_eq_right hn] at step1 ⊢
  let s2 := s1.advancePC
  have H2 : Ready e a 2 s2 := H1.follow
  have nz : addr a.count ≠ 0#64 := mt zero.mp hn
  let s3 := (put s2 10 (addr (u64At m (a.query+8)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 10 1 8 (a.query+8)
    (by decide) (by decide) rfl (by rw [H2.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 48) hj))
  let s4 := (put s3 11 (addr (u64At m (a.query+8)) / addr a.count)).advancePC
  have eval3 : e.prog.evalInst (divide) s3 = s4 := by
    rw [divideStep]
    simp (config := {decide := true}) only [s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, s4, cnt, beq_iff_eq, nz, ite_false]
    <;> rfl
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 11 (addr (u64At m (a.query+8)) / addr a.count)
    (by decide) (by decide) (divide) rfl eval3 (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 10 (addr (start m a))).advancePC
  have eval4 : e.prog.evalInst (remIndex) s4 = s5 := by
    rw [remIndexStep]
    simp (config := {decide := true}) only [s4, s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, s5, cnt, bv64_msub_udiv_eq_umod _ _ nz, word, small, start]
    <;> rfl
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 10 (addr (start m a))
    (by decide) (by decide) (remIndex) rfl eval4 (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 11 (addr a.count)).advancePC
  have eval5 : e.prog.evalInst (copyCount) s5 = s6 := by
    rw [copyCountStep]
    simp (config := {decide := true}) only [s5, s4, s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, s6, cnt]
    <;> rfl
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 11 (addr a.count)
    (by decide) (by decide) (copyCount) rfl eval5 (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 12 (240)).advancePC
  have eval6 : e.prog.evalInst (movZ 12 240) s6 = s7 := by
    exact movZStep _ _ 12 240
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 12 (240)
    (by decide) (by decide) (movZ 12 240) rfl eval6 (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨j,hj⟩ : ∃ j, a.count = j+1 := ⟨a.count-1,by omega⟩
  rw [hj]
  obtain ⟨f,walk,post⟩ := loop he ha j (start m a) (Nat.mod_lt _ (by omega)) (by omega) _ H7
      (by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, base])
      (by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, ← hj] <;> rfl)
      (by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*240 ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 48 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*240 ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 48 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 48) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*240) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 35).skip 34
  exact tail.add 33 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (fit : 0 < n → i < a.count) : Safe e a (scan e m a i n) (25*n+4) := by
  have miss := (safeFinish e a).skip 32
  induction n generalizing i with
  | zero => rw [scan]; exact miss
  | succ n ih =>
    have lt := fit (by omega)
    have next := ih ((i+1)%a.count) (fun _ => Nat.mod_lt _ (by omega))
    have tail : Safe e a (scanAdvance e a i n (scan e m a ((i+1)%a.count) n)) (25*n+11) := by
      unfold scanAdvance
      split
      · exact ((miss.skip 26).skip 25).raise (by omega)
      · split
        · exact (((((next.skip 29).skip 28).skip 27).skip 26).skip 25).raise (by omega)
        · exact ((((((next.skip 31).skip 30).skip 29).skip 28).skip 27).skip 26).skip 25
    have ok3 : Safe e a (scanTest3 e m a i
        (scanAdvance e a i n (scan e m a ((i+1)%a.count) n))) (25*n+15) := by
      unfold scanTest3
      rw [show atIndex a i+112 = a.table + (i*240+112) from Nat.add_assoc ..]
      split
      · exact (((((safeFinish e a).skip 24).skip 23).query 22 40 (by decide)).row 21 (i*240+112) (by omega)).raise (by omega)
      · exact ((((tail.skip 24).skip 23).query 22 40 (by decide)).row 21 (i*240+112) (by omega)).raise (by omega)
    have ok2 : Safe e a (scanTest2 e m a i
        (scanAdvance e a i n (scan e m a ((i+1)%a.count) n))) (25*n+19) := by
      unfold scanTest2
      rw [show atIndex a i+104 = a.table + (i*240+104) from Nat.add_assoc ..]
      split
      · exact ((((ok3.skip 20).skip 19).query 18 32 (by decide)).row 17 (i*240+104) (by omega)).raise (by omega)
      · exact ((((tail.skip 20).skip 19).query 18 32 (by decide)).row 17 (i*240+104) (by omega)).raise (by omega)
    have ok1 : Safe e a (scanTest1 e m a i
        (scanAdvance e a i n (scan e m a ((i+1)%a.count) n))) (25*n+23) := by
      unfold scanTest1
      rw [show atIndex a i+24 = a.table + (i*240+24) from Nat.add_assoc ..]
      split
      · exact ((((ok2.skip 16).skip 15).query 14 24 (by decide)).row 13 (i*240+24) (by omega)).raise (by omega)
      · exact ((((tail.skip 16).skip 15).query 14 24 (by decide)).row 13 (i*240+24) (by omega)).raise (by omega)
    have ok0 : Safe e a (scanTest0 e m a i
        (scanAdvance e a i n (scan e m a ((i+1)%a.count) n))) (25*n+29) := by
      unfold scanTest0
      rw [show atIndex a i+16 = a.table + (i*240+16) from Nat.add_assoc ..]
      split
      · exact ((((((ok1.skip 12).skip 11).skip 10).query 9 16 (by decide)).row 8 (i*240+16) (by omega)).skip 7).raise (by omega)
      · exact ((((((tail.skip 12).skip 11).skip 10).query 9 16 (by decide)).row 8 (i*240+16) (by omega)).skip 7).raise (by omega)
    rw [scan]
    exact ok0.raise (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint stepBound
  split
  · exact ((((safeFinish e a).skip 32).skip 1).query 0 0 (by decide)).raise (by omega)
  · have h := safe e m a a.count (start m a) (fun lt => Nat.mod_lt _ lt)
    exact ((((((h.skip 6).skip 5).skip 4).skip 3).query 2 8 (by decide)).skip 1).query 0 0 (by decide)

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
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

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

  have hq (d : Nat) (hd : d+8 ≤ 48) :
      u64At m₁ (a.query+d) = u64At m₂ (a.query+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+d+j) = addr (a.query+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.queryFit hd hj)
  have ht (i d : Nat) (lt : i < a.count) (hd : d+8 ≤ 120) :
      u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show atIndex a i+d = a.table+(i*240+d) from Nat.add_assoc ..,
      show addr (a.table+(i*240+d)+j) = addr (a.table+(i*240+d)) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.tableFit (show i*240+d+8 ≤ a.count*240 by omega) hj)
  have startEq : start m₁ a = start m₂ a := by rw [start,start,hq 8 (by decide)]
  have aux (n i : Nat) (fit : 0 < n → i < a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp [scan,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have lt := fit (by omega)
      have same := ih ((i+1)%a.count) (fun _ => Nat.mod_lt _ (by omega))
      simp only [scan,scanTest0,scanTest1,scanTest2,scanTest3,scanAdvance,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,same,
        hq 16 (by decide),hq 24 (by decide),hq 32 (by decide),hq 40 (by decide),
        ht i 16 lt (by decide),ht i 24 lt (by decide),ht i 104 lt (by decide),ht i 112 lt (by decide)]
  have all := aux a.count (start m₁ a) (fun h => Nat.mod_lt _ h)
  rw [startEq] at all
  simp only [footprint,startEq,all,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeNextPeer.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 144 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 144
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 144 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 144),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 144 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 144 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 144))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 144 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 48) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeNextPeer
